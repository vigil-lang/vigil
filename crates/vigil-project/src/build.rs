//! this module builds the object of an analyzed project with clang and
//! checks each program against the limits of the target kernels: length,
//! stack, depth of calls and tail calls. `vigil build` reports the errors;
//! the language server also shows the measures of each program
//! ([`ProgramStats`]) above it.

use vigil_codegen_llvm::clang::Clang;
use vigil_codegen_llvm::cost::Cost;
use vigil_codegen_llvm::{Built, ProgramDesc};
use vigil_diagnostics::{Diagnostic, Diagnostics, SourceMap, codes};
use vigil_sema::Analysis;
use vigil_target::Limits;

use crate::Project;

/// what a program of a built object measures, with the limits it is
/// checked against
#[derive(Clone, Debug)]
pub struct ProgramStats {
    pub program: ProgramDesc,
    /// its length in instructions (`lddw` counts as two)
    pub insns: usize,
    /// the bytes of stack of its deepest chain of calls
    pub stack: usize,
    /// the most frames in a chain of calls, its own included
    pub depth: usize,
    /// the instructions the verifier processes, as bounds
    pub cost: Cost,
    /// its code
    pub code: Vec<u8>,
}

/// a built object and the measures of its programs, in their order
pub struct Checked {
    pub built: Built,
    pub stats: Vec<ProgramStats>,
    pub limits: Limits,
}

/// the error when clang is missing
pub fn missing_clang(err: String) -> Diagnostic {
    Diagnostic::error("clang is needed to build eBPF objects")
        .with_code(codes::TOOLCHAIN)
        .with_note(err)
        .with_help(format!(
            "install clang {} or newer with the BPF target, or point `VIGIL_CLANG` to it; \
             `--emit ir` and `--certified` do not need it",
            vigil_codegen_llvm::clang::MIN_VERSION
        ))
}

/// building the object of a package with clang, with the errors of the
/// generator or of clang in `diags`
pub fn build_object(
    analysis: &Analysis,
    sources: &SourceMap,
    options: vigil_codegen_llvm::Options,
    clang: &Clang,
    diags: &mut Diagnostics,
) -> Option<Built> {
    match vigil_codegen_llvm::build(analysis, sources, options, clang) {
        Ok(built) => Some(built),
        Err(vigil_codegen_llvm::BuildError::Diagnostics(errors)) => {
            diags.extend(errors);
            None
        }
        Err(vigil_codegen_llvm::BuildError::Clang(err)) => {
            diags.push(
                Diagnostic::error("clang could not compile the generated code")
                    .with_code(codes::TOOLCHAIN)
                    .with_note(err)
                    .with_note(format!(
                        "unless the program exceeds a limit of eBPF (its stack or its size), \
                         this is a bug in Vigil: please report it at {} with the program and this output",
                        vigil_diagnostics::ISSUES
                    )),
            );
            None
        }
        Err(vigil_codegen_llvm::BuildError::ClangTimeout(seconds)) => {
            diags.push(
                Diagnostic::error(format!("clang did not finish within {seconds} s"))
                    .with_code(codes::TOOLCHAIN)
                    .with_note(
                        "this usually comes from a very large function: a long `@unroll` loop, \
                         or large locals",
                    )
                    .with_help(
                        "make the program smaller, or give clang more time with \
                         `VIGIL_CLANG_TIMEOUT=<seconds>` (0 for no limit)",
                    ),
            );
            None
        }
    }
}

/// building the object of a project and checking its programs against the
/// limits of its kernels, with every error in `diags`. The object and the
/// measures are given even when a program exceeds a limit; `None` only
/// when nothing could be built.
///
/// The length, stack and calls are checked here, so that the error points
/// to the program and not to the verifier. The instructions the verifier
/// processes (1 million at most) are only known when loading; `cost`
/// bounds them.
pub fn build_checked(
    project: &Project,
    analysis: &Analysis,
    sources: &SourceMap,
    options: vigil_codegen_llvm::Options,
    clang: &Clang,
    diags: &mut Diagnostics,
) -> Option<Checked> {
    let built = build_object(analysis, sources, options, clang, diags)?;
    let limits = project.profile.limits();
    let mut stats = Vec::new();
    for program in &built.output.programs {
        let section = program.info.section();
        let code = vigil_codegen_llvm::program_code(&built.object, &section, &program.name)
            .unwrap_or_default();
        let insns = vigil_codegen_llvm::disasm::stats(&code).insns;
        if insns > limits.max_insns as usize {
            diags.push(
                Diagnostic::error(format!(
                    "`{}` has {} instructions; the kernel loads programs of at most {} instructions",
                    program.name, insns, limits.max_insns
                ))
                .with_code(codes::CODEGEN_LIMIT)
                .with_primary(
                    program.span,
                    format!("{} instructions, at most {}", insns, limits.max_insns),
                )
                .with_help("split the program with `stage()`, or unroll fewer loops"),
            );
        }
        let frames = vigil_codegen_llvm::frames(&built.object, &section, &program.name);
        if frames.stack > limits.stack_bytes as usize {
            diags.push(
                Diagnostic::error(format!("`{}` uses too much stack", program.name))
                    .with_code(codes::CODEGEN_LIMIT)
                    .with_primary(
                        program.span,
                        format!("{} bytes, at most {}", frames.stack, limits.stack_bytes),
                    )
                    .with_note(
                        "the stack of the program and of the loop callbacks it calls add up, \
                         each frame rounded up to 32 bytes",
                    ),
            );
        }
        if frames.depth > limits.max_call_depth as usize {
            diags.push(
                Diagnostic::error(format!("`{}` nests calls too deeply", program.name))
                    .with_code(codes::CODEGEN_LIMIT)
                    .with_primary(
                        program.span,
                        format!(
                            "{} frames in a chain of calls, at most {}",
                            frames.depth, limits.max_call_depth
                        ),
                    )
                    .with_note("each loop run by `bpf_loop` is a callback with its own frame")
                    .with_help("nest fewer long loops, or mark inner loops `@unroll`"),
            );
        }
        stats.push(ProgramStats {
            program: program.clone(),
            insns,
            stack: frames.stack,
            depth: frames.depth,
            cost: vigil_codegen_llvm::cost::estimate(&code),
            code,
        });
    }
    // the stages of a program split by `stage()` are a chain of tail calls,
    // one before each later stage. Tail calls through the user's own
    // `ProgArray` maps are chosen at run time, so we cannot count them here.
    for (program, tail_calls) in vigil_codegen_llvm::stage_chains(&built.output.programs) {
        if tail_calls > limits.max_tail_calls {
            diags.push(
                Diagnostic::error(format!(
                    "`{}` has {} stages, {tail_calls} tail calls; the kernel follows at most {}",
                    program.name,
                    tail_calls + 1,
                    limits.max_tail_calls
                ))
                .with_code(codes::CODEGEN_LIMIT)
                .with_primary(program.span, format!("{} stages", tail_calls + 1)),
            );
        }
    }
    Some(Checked {
        built,
        stats,
        limits,
    })
}
