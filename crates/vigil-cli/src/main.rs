//! The vigil command: its arguments and the commands check, build, core,
//! simulate, update, fmt, lsp and parse.

mod diff;

use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{ArgAction, CommandFactory, Parser, Subcommand, ValueEnum};
use vigil_codegen_llvm::ProgramDesc;
use vigil_codegen_llvm::clang::Clang;
use vigil_diagnostics::{Diagnostic, Diagnostics, Renderer, SourceMap, codes};
use vigil_sema::Analysis;

use vigil_project::{Project, analysis, build, project};

const VERSION: &str = concat!(
    "Vigil Programming Language Compiler - version ",
    env!("CARGO_PKG_VERSION")
);

#[derive(Parser)]
#[command(
    name = "vigil",
    about = "Compiler for the Vigil eBPF language",
    disable_version_flag = true,
    override_usage = "vigil [OPTIONS] <COMMAND>"
)]
struct Cli {
    #[arg(help = "When to color diagnostics")]
    #[arg(long, value_enum, default_value_t = ColorChoice::Auto, global = true)]
    color: ColorChoice,

    #[arg(
        help = "Optimization level of the generated code: 0 turns off the optimizations of the Vigil generator (LLVM still runs with -O2)"
    )]
    #[arg(short = 'O', long = "opt-level", default_value_t = 1, global = true,
          value_parser = clap::value_parser!(u8).range(0..=1))]
    opt_level: u8,

    #[arg(help = "Print version")]
    #[arg(short = 'V', long, action = ArgAction::SetTrue)]
    version: bool,

    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    #[command(about = "Check a project or a single `.vg` file without generating code")]
    Check {
        #[arg(help = "Project directory or `.vg` file")]
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(help = "Show the resolved kernel profile")]
        #[arg(short, long)]
        verbose: bool,
    },
    #[command(about = "Compile a project or a single `.vg` file to eBPF")]
    Build {
        #[arg(help = "Project directory or `.vg` file")]
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(help = "Path of the generated file")]
        #[arg(short, long)]
        output: Option<PathBuf>,
        #[arg(help = "What to generate")]
        #[arg(long, value_enum, default_value_t = Emit::Object)]
        emit: Emit,
        #[arg(
            help = "Compile the XDP and TC programs of Vigil Core with the certified backend (`vigil-codegen-bpf`), without LLVM nor clang"
        )]
        #[arg(long)]
        certified: bool,
    },
    #[command(about = "Print an XDP or TC program as Vigil Core")]
    Core {
        #[arg(help = "Project directory or `.vg` file")]
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(help = "The program, if there are several")]
        #[arg(long)]
        program: Option<String>,
        #[arg(help = "Print JSON instead of the readable form")]
        #[arg(long)]
        json: bool,
    },
    #[command(
        about = "Run a program of Vigil Core on a packet, in an eBPF interpreter (no kernel, no root), with the code of the certified backend"
    )]
    Simulate {
        #[arg(help = "Project directory or `.vg` file")]
        path: PathBuf,
        #[arg(help = "The packet in hexadecimal (`aabbcc...`, spaces allowed)")]
        #[arg(long)]
        packet: String,
        #[arg(help = "The program, if there are several")]
        #[arg(long)]
        program: Option<String>,
    },
    #[command(
        about = "Resolve the git dependencies again, from their branches and tags, fetch them, and write the commits to `vigil.lock`"
    )]
    Update {
        #[arg(help = "Project directory or `.vg` file")]
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    #[command(about = "Format `.vg` files in place, keeping their comments")]
    Fmt {
        #[arg(help = "Projects, directories or `.vg` files")]
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
        #[arg(help = "Only report the files that are not formatted (and fail)")]
        #[arg(long)]
        check: bool,
        #[arg(help = "Show how the files would change, without changing them")]
        #[arg(long, conflicts_with = "check")]
        diff: bool,
    },
    #[command(
        about = "Run the language server, for editors: the Language Server Protocol on stdin and stdout"
    )]
    Lsp {
        #[arg(
            help = "Accepted for clients that pass it (VS Code does); stdio is the only transport"
        )]
        #[arg(long, hide = true)]
        stdio: bool,
    },
    #[command(about = "Parse a `.vg` file and print it in canonical form (debugging aid)")]
    Parse {
        file: PathBuf,
        #[arg(help = "Print the concrete syntax tree instead")]
        #[arg(long)]
        tree: bool,
        #[arg(help = "With `--tree`, include whitespace and comments")]
        #[arg(long, requires = "tree")]
        trivia: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Emit {
    #[value(help = "An eBPF ELF object (`.o`)")]
    Object,
    #[value(help = "LLVM IR (`.ll`); does not need clang")]
    Ir,
    #[value(help = "The eBPF instructions of each program (`.s`)")]
    Asm,
}

#[derive(Clone, Copy, ValueEnum)]
enum ColorChoice {
    Auto,
    Always,
    Never,
}

impl ColorChoice {
    fn enabled(self) -> bool {
        match self {
            ColorChoice::Always => true,
            ColorChoice::Never => false,
            ColorChoice::Auto => {
                io::stderr().is_terminal() && std::env::var_os("NO_COLOR").is_none()
            }
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    if cli.version {
        println!("{VERSION}");
        return ExitCode::SUCCESS;
    }
    let Some(command) = &cli.command else {
        Cli::command()
            .error(
                clap::error::ErrorKind::MissingSubcommand,
                "a command is required (`vigil --help` lists them)",
            )
            .exit();
    };
    let color = cli.color.enabled();
    let optimize = cli.opt_level > 0;
    let mut sources = SourceMap::new();
    let mut diags = Diagnostics::new();

    match command {
        Command::Check { path, verbose } => {
            if let Some((project, _)) = analyze(path, &mut sources, &mut diags) {
                print_checked(&project, *verbose);
            }
        }
        Command::Build {
            path,
            output,
            emit,
            certified,
        } => {
            if *certified && *emit == Emit::Ir {
                diags.push(
                    Diagnostic::error("`--certified` cannot emit LLVM IR")
                        .with_code(codes::INVALID_OPTIONS)
                        .with_note("the certified backend does not use LLVM, so it has no IR")
                        .with_help("use `--emit asm` or `--emit object` with `--certified`"),
                );
            } else if let Some(compiled) = if *certified {
                compile_certified(path, &mut sources, &mut diags)
            } else {
                compile(path, *emit, optimize, &mut sources, &mut diags)
            } {
                write_output(&compiled, path, output.as_deref(), *emit, &mut diags);
            }
        }
        Command::Core {
            path,
            program,
            json,
        } => {
            if let Some((_, analysis)) = analyze(path, &mut sources, &mut diags) {
                print_core(&analysis, program.as_deref(), *json, &mut diags);
            }
        }
        Command::Simulate {
            path,
            packet,
            program,
        } => {
            if let Some(packet) = parse_packet(packet, &mut diags)
                && let Some((_, analysis)) = analyze(path, &mut sources, &mut diags)
            {
                simulate(&analysis, program.as_deref(), packet, &mut diags);
            }
        }
        Command::Update { path } => {
            if let Some(project) = project::load(path, true, &mut sources, &mut diags) {
                print_libraries(&project);
            }
        }
        Command::Fmt { paths, check, diff } => return format_files(paths, *check, *diff),
        Command::Lsp { .. } => {
            return match vigil_lsp::run() {
                Ok(()) => ExitCode::SUCCESS,
                Err(message) => {
                    eprintln!("vigil lsp: {message}");
                    ExitCode::FAILURE
                }
            };
        }
        Command::Parse { file, tree, trivia } => {
            if let Some(parse) = parse_file(file, &mut sources, &mut diags) {
                if *tree {
                    print!("{}", parse.debug_tree(*trivia));
                } else {
                    print!("{}", vigil_syntax::pretty(&parse.tree()));
                }
            }
        }
    }

    report(&sources, &diags, color)
}

fn analyze(
    path: &Path,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<(Project, Analysis)> {
    let project = project::load(path, false, sources, diags)?;
    let btf = if analysis::imports_kernel(&project, sources) {
        analysis::load_btf(&project, diags)
    } else {
        None
    };
    let analysis = analysis::analyze(&project, btf, sources, diags)?;
    if diags.has_errors() {
        return None;
    }
    Some((project, analysis))
}

struct Compiled {
    project: Project,
    programs: Vec<ProgramDesc>,

    ir: String,

    object: Vec<u8>,

    code: Vec<Vec<u8>>,
}

fn compile(
    path: &Path,
    emit: Emit,
    optimize: bool,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<Compiled> {
    let (project, analysis) = analyze(path, sources, diags)?;
    let options = vigil_driver::codegen_options(&project.profile, optimize);
    if emit == Emit::Ir {
        if let Ok(clang) = Clang::discover() {
            let built = build::build_object(&analysis, sources, options, &clang, diags)?;
            return Some(Compiled {
                project,
                programs: built.output.programs,
                ir: built.output.ir,
                object: Vec::new(),
                code: Vec::new(),
            });
        }
        return match vigil_codegen_llvm::generate_with(&analysis, sources, options) {
            Ok(output) => Some(Compiled {
                project,
                programs: output.programs,
                ir: output.ir,
                object: Vec::new(),
                code: Vec::new(),
            }),
            Err(errors) => {
                diags.extend(errors);
                None
            }
        };
    }
    let clang = match Clang::discover() {
        Ok(clang) => clang,
        Err(err) => {
            diags.push(build::missing_clang(err));
            return None;
        }
    };
    let checked = build::build_checked(&project, &analysis, sources, options, &clang, diags)?;
    if diags.has_errors() {
        return None;
    }
    let code = checked.stats.into_iter().map(|s| s.code).collect();
    Some(Compiled {
        project,
        programs: checked.built.output.programs,
        ir: checked.built.output.ir,
        object: checked.built.object,
        code,
    })
}

fn compile_certified(
    path: &Path,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<Compiled> {
    let (project, analysis) = analyze(path, sources, diags)?;
    let mut programs = Vec::new();
    for result in vigil_driver::certify(&analysis) {
        match result {
            Ok(program) => programs.push(program),
            Err(diag) => {
                let diag = diag.with_help("build without `--certified` (LLVM)");
                if !diags.iter().any(|d| *d == diag) {
                    diags.push(diag);
                }
            }
        }
    }
    if programs.is_empty() && !diags.has_errors() {
        diags.push(
            Diagnostic::error("this project has no programs")
                .with_code(codes::CODEGEN_LIMIT)
                .with_help("`--certified` builds XDP and TC programs of Vigil Core"),
        );
    }
    if diags.has_errors() {
        return None;
    }
    Some(Compiled {
        project,
        object: vigil_driver::certified_object(&programs),
        code: programs.iter().map(|p| p.code.clone()).collect(),
        programs: programs.into_iter().map(|p| p.desc).collect(),
        ir: String::new(),
    })
}

fn print_checked(project: &Project, verbose: bool) {
    let files = project.files.len();
    let plural = if files == 1 { "" } else { "s" };
    println!(
        "checked `{}` ({files} file{plural}) for {}",
        project.name, project.profile
    );
    if verbose {
        let profile = &project.profile;
        let limits = profile.limits();
        let features: Vec<_> = profile.features().map(|f| f.name()).collect();
        println!("  baseline:   {}", profile.baseline());
        println!("  arch:       {}", profile.arch());
        println!("  features:   {}", features.join(", "));
        println!("  insns:      {}", limits.max_insns);
        println!("  stack:      {} bytes", limits.stack_bytes);
        println!("  call depth: {}", limits.max_call_depth);
        println!("  tail calls: {}", limits.max_tail_calls);
        if project.libraries.std.is_none() {
            println!("  std:        built in");
        }
        for library in &project.libraries.resolved {
            println!("  {:<11} {}", format!("{}:", library.name), library.origin);
        }
    }
}

fn print_libraries(project: &Project) {
    if project.libraries.resolved.is_empty() {
        println!("`{}` has no dependencies", project.name);
    }
    for library in &project.libraries.resolved {
        println!("{:<12} {}", library.name, library.origin);
    }
}

fn write_output(
    compiled: &Compiled,
    path: &Path,
    output: Option<&Path>,
    emit: Emit,
    diags: &mut Diagnostics,
) {
    let extension = match emit {
        Emit::Object => "o",
        Emit::Ir => "ll",
        Emit::Asm => "s",
    };
    let output = match output {
        Some(output) => output.to_path_buf(),
        None => match &compiled.project.root {
            Some(root) => root
                .join("target")
                .join("vigil")
                .join(format!("{}.{extension}", compiled.project.name)),
            None => PathBuf::from(format!("{}.{extension}", compiled.project.name)),
        },
    };
    let listing;
    let contents: &[u8] = match emit {
        Emit::Object => &compiled.object,

        Emit::Ir => compiled.ir.as_bytes(),
        Emit::Asm => {
            listing = compiled
                .programs
                .iter()
                .zip(&compiled.code)
                .map(|(p, code)| {
                    format!("{}:\n{}", p.name, vigil_codegen_llvm::disasm::listing(code))
                })
                .collect::<Vec<_>>()
                .join("\n");
            listing.as_bytes()
        }
    };
    let written = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map_or(Ok(()), std::fs::create_dir_all)
        .and_then(|_| std::fs::write(&output, contents));
    if let Err(err) = written {
        diags.push(
            Diagnostic::error(format!("could not write `{}`", output.display()))
                .with_code(codes::IO_ERROR)
                .with_note(err.to_string()),
        );
        return;
    }
    let programs: Vec<_> = compiled
        .programs
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let name = format!("`{}` ({})", p.name, p.info.section());
            match compiled.code.get(i) {
                Some(code) => {
                    let stats = vigil_codegen_llvm::disasm::stats(code);
                    let stack = vigil_codegen_llvm::stack_depth(
                        &compiled.object,
                        &p.info.section(),
                        &p.name,
                    );
                    format!("{name}, {} insns, {stack} B of stack", stats.insns)
                }
                None => name,
            }
        })
        .collect();

    let built = match &compiled.project.root {
        Some(_) => compiled.project.name.clone(),
        None => path.display().to_string(),
    };
    println!(
        "built `{built}` → {} ({})",
        output.display(),
        programs.join(", ")
    );
}

fn choose<'a, T>(
    items: &'a [T],
    name: Option<&str>,
    name_of: impl Fn(&T) -> &str,
    diags: &mut Diagnostics,
) -> Option<&'a T> {
    let matching: Vec<_> = items
        .iter()
        .filter(|p| name.is_none_or(|n| name_of(p) == n))
        .collect();
    let names = |items: &mut dyn Iterator<Item = &T>| {
        items
            .map(|p| format!("`{}`", name_of(p)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match (matching.as_slice(), name) {
        ([one], _) => Some(one),

        (_, _) if items.is_empty() => {
            diags.push(
                Diagnostic::error("this project has no programs")
                    .with_code(codes::CODEGEN_LIMIT)
                    .with_help("these commands take an XDP or TC program of Vigil Core"),
            );
            None
        }
        ([], Some(n)) => {
            diags.push(
                Diagnostic::error(format!("there is no program `{n}`"))
                    .with_code(codes::INVALID_OPTIONS)
                    .with_note(format!("the programs are {}", names(&mut items.iter()))),
            );
            None
        }
        _ => {
            diags.push(
                Diagnostic::error(format!(
                    "this project has several programs: {}",
                    names(&mut matching.iter().copied())
                ))
                .with_code(codes::INVALID_OPTIONS)
                .with_help("choose one with `--program <NAME>`"),
            );
            None
        }
    }
}

fn print_core(analysis: &Analysis, name: Option<&str>, json: bool, diags: &mut Diagnostics) {
    let programs = vigil_driver::programs(analysis);
    let Some(program) = choose(&programs, name, |p| &p.name, diags) else {
        return;
    };
    let Some(f) = analysis
        .programs
        .iter()
        .map(|(f, _)| f)
        .find(|f| analysis.package.fns[*f].name.text == program.name)
    else {
        return;
    };

    if let Some((_, map)) = analysis.package.maps.iter().next() {
        diags.push(
            Diagnostic::error("Vigil Core has no maps")
                .with_code(codes::CODEGEN_LIMIT)
                .with_primary(map.name.span, "a map keeps every program out of Vigil Core")
                .with_note(vigil_driver::CORE_SUBSET),
        );
        return;
    }
    match vigil_core::export::export(analysis, f) {
        Ok(core) if json => println!("{}", serde_json::to_string(&core).expect("Core serializes")),
        Ok(core) => print!("{}", vigil_core::print::print(&core)),
        Err(unsupported) => diags.push(
            Diagnostic::error(format!("`{}` is not in Vigil Core", program.name))
                .with_code(codes::CODEGEN_LIMIT)
                .with_primary(unsupported.span, unsupported.message)
                .with_note(vigil_driver::CORE_SUBSET),
        ),
    }
}

fn simulate(analysis: &Analysis, name: Option<&str>, mut packet: Vec<u8>, diags: &mut Diagnostics) {
    let programs = vigil_driver::programs(analysis);
    let Some(program) = choose(&programs, name, |p| &p.name, diags) else {
        return;
    };
    let certified = vigil_driver::certify(analysis)
        .into_iter()
        .zip(&programs)
        .find(|(_, p)| p.name == program.name)
        .map(|(c, _)| c);
    let certified = match certified {
        Some(Ok(c)) => c,
        Some(Err(diag)) => {
            diags.push(diag);
            return;
        }
        None => return,
    };

    match vigil_driver::interp::run(&certified.model_code, &mut packet) {
        Ok(outcome) => {
            let (value, verdict) = vigil_driver::interp::verdict(program.info.kind, outcome.value);
            println!(
                "`{}` returned {value} ({verdict}) after {} instructions",
                program.name, outcome.steps
            )
        }
        Err(fault) => diags.push(
            Diagnostic::error(format!(
                "`{}` faulted in the eBPF interpreter",
                program.name
            ))
            .with_code(codes::SIMULATION_FAULT)
            .with_primary(program.span, "this program")
            .with_note(fault)
            .with_note(format!(
                "the certified backend should never produce a faulting program: \
                 unless the program ran out of steps, this is a bug in Vigil, \
                 please report it at {} with the program and the packet",
                vigil_diagnostics::ISSUES
            )),
        ),
    }
}

fn parse_packet(text: &str, diags: &mut Diagnostics) -> Option<Vec<u8>> {
    match vigil_driver::interp::parse_hex(text) {
        Ok(packet) => Some(packet),
        Err(err) => {
            diags.push(
                Diagnostic::error(format!("invalid `--packet`: {err}"))
                    .with_code(codes::INVALID_PACKET)
                    .with_help(vigil_driver::interp::HEX_FORMAT),
            );
            None
        }
    }
}

fn parse_file(
    path: &Path,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<vigil_syntax::Parse> {
    let file = match sources.load(path) {
        Ok(file) => file,
        Err(err) => {
            diags.push(
                Diagnostic::error(format!("could not read `{}`", path.display()))
                    .with_code(codes::IO_ERROR)
                    .with_note(err.to_string()),
            );
            return None;
        }
    };
    let parse = vigil_syntax::parse(sources.get(file).text());
    for error in parse.errors() {
        diags.push(error.to_diagnostic(file));
    }
    Some(parse)
}

fn format_files(paths: &[PathBuf], check: bool, diff: bool) -> ExitCode {
    let mut files = Vec::new();
    for path in paths {
        if path.join(vigil_target::MANIFEST_NAME).is_file() {
            files.extend(
                project::watched_files(path)
                    .into_iter()
                    .filter(|f| f.extension().is_some_and(|e| e == "vg")),
            );
        } else if path.is_dir() {
            let mut dirs = vec![path.clone()];
            while let Some(dir) = dirs.pop() {
                let Ok(entries) = std::fs::read_dir(&dir) else {
                    continue;
                };
                for entry in entries.flatten() {
                    let file = entry.path();
                    if file.is_dir() && !file.ends_with("target") {
                        dirs.push(file);
                    } else if file.extension().is_some_and(|e| e == "vg") {
                        files.push(file);
                    }
                }
            }
        } else {
            files.push(path.clone());
        }
    }
    files.sort();
    let mut status = ExitCode::SUCCESS;
    for file in files {
        let text = match std::fs::read_to_string(&file) {
            Ok(text) => text,
            Err(err) => {
                eprintln!("error: could not read `{}`: {err}", file.display());
                status = ExitCode::FAILURE;
                continue;
            }
        };
        let formatted = match vigil_syntax::fmt::format(&text) {
            Ok(formatted) => formatted,
            Err(vigil_syntax::fmt::Error::Syntax) => {
                eprintln!(
                    "error: `{}` has syntax errors (see `vigil check`)",
                    file.display()
                );
                status = ExitCode::FAILURE;
                continue;
            }
            Err(vigil_syntax::fmt::Error::Changed) => {
                eprintln!(
                    "error: formatting `{}` would change its meaning, so it is left as is; \
                     this is a bug in `vigil fmt`, please report it at {} with the file",
                    file.display(),
                    vigil_diagnostics::ISSUES
                );
                status = ExitCode::FAILURE;
                continue;
            }
        };
        if formatted == text {
            continue;
        }
        if check {
            println!("{} is not formatted", file.display());
            status = ExitCode::FAILURE;
        } else if diff {
            print!(
                "{}",
                diff::unified(&text, &formatted, &file.display().to_string())
            );
            status = ExitCode::FAILURE;
        } else if let Err(err) = std::fs::write(&file, formatted) {
            eprintln!("error: could not write `{}`: {err}", file.display());
            status = ExitCode::FAILURE;
        } else {
            println!("formatted {}", file.display());
        }
    }
    status
}

fn report(sources: &SourceMap, diags: &Diagnostics, color: bool) -> ExitCode {
    let mut stderr = io::stderr().lock();
    let _ = Renderer::new(sources, color).render_all(diags, &mut stderr);
    let errors = diags.error_count();
    if errors > 0 {
        let plural = if errors == 1 { "" } else { "s" };
        let _ = writeln!(stderr, "aborting due to {errors} error{plural}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
