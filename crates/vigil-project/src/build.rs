//! Builds a project with clang and checks its programs against the kernel
//! limits.

use vigil_codegen_llvm::clang::Clang;
use vigil_codegen_llvm::cost::Cost;
use vigil_codegen_llvm::{Built, ProgramDesc};
use vigil_diagnostics::{Diagnostic, Diagnostics, SourceMap, codes};
use vigil_sema::Analysis;
use vigil_target::Limits;

use crate::Project;

#[derive(Clone, Debug)]
pub struct ProgramStats {
    pub program: ProgramDesc,

    pub insns: usize,

    pub stack: usize,

    pub depth: usize,

    pub cost: Cost,

    pub code: Vec<u8>,
}

pub struct Checked {
    pub built: Built,
    pub stats: Vec<ProgramStats>,
    pub limits: Limits,
}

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
