//! Builds a project with clang for the measures of each program, the kernel
//! limits and the LLVM IR.

use vigil_codegen_llvm::clang::Clang;
use vigil_diagnostics::Diagnostics;
use vigil_project::build::{ProgramStats, build_checked};
use vigil_target::Limits;

use crate::world::Snapshot;

pub struct Build {
    pub stats: Vec<ProgramStats>,
    pub limits: Limits,
    pub ir: String,

    pub diags: Diagnostics,
}

pub fn build(snapshot: &Snapshot, clang: &Clang) -> Option<Build> {
    let project = snapshot.project.as_ref()?;
    let analysis = snapshot.analysis.as_ref()?;
    if snapshot.diags.has_errors() {
        return None;
    }
    let options = vigil_driver::codegen_options(&project.profile, true);
    let mut diags = Diagnostics::new();
    match build_checked(
        project,
        analysis,
        &snapshot.sources,
        options,
        clang,
        &mut diags,
    ) {
        Some(checked) => Some(Build {
            stats: checked.stats,
            limits: checked.limits,
            ir: checked.built.output.ir,
            diags,
        }),
        None => Some(Build {
            stats: Vec::new(),
            limits: project.profile.limits(),
            ir: String::new(),
            diags,
        }),
    }
}

pub fn ir_without_clang(snapshot: &Snapshot) -> Option<String> {
    let project = snapshot.project.as_ref()?;
    let analysis = snapshot.analysis.as_ref()?;
    let options = vigil_driver::codegen_options(&project.profile, true);
    vigil_codegen_llvm::generate_with(analysis, &snapshot.sources, options)
        .ok()
        .map(|output| output.ir)
}

pub fn title(stats: &ProgramStats, limits: &Limits) -> String {
    let cost = match stats.cost.upper {
        Some(upper) if upper == stats.cost.lower => format!("{upper}"),
        Some(upper) => format!("{} to {upper}", stats.cost.lower),
        None => format!("at least {}", stats.cost.lower),
    };
    let kind = stats.program.info.kind.name();
    let mut title = format!(
        "@{kind}: {} instructions, {} of {} B of stack, the verifier walks {cost}",
        stats.insns, stats.stack, limits.stack_bytes,
    );
    if stats.depth > 1 {
        title.push_str(&format!(", {} frames", stats.depth));
    }
    title
}
