//! this module analyzes a loaded project: its files, its libraries and the
//! standard library, with the BTF of the kernel when the code imports from
//! `kernel`. The `vigil` command and the language server call the same
//! functions, so they report the same diagnostics.

use std::path::PathBuf;
use std::sync::Arc;

use vigil_btf::Btf;
use vigil_diagnostics::{Diagnostic, Diagnostics, SourceMap, codes};
use vigil_sema::Analysis;

use crate::Project;

/// does the code of the project mention `kernel`, so that it may import
/// kernel types? A mention in a comment reads the BTF for nothing, but no
/// import is missed
pub fn imports_kernel(project: &Project, sources: &SourceMap) -> bool {
    project
        .files
        .iter()
        .any(|(file, _)| sources.get(*file).text().contains("kernel"))
}

/// the path of the BTF of a project: the one of the manifest, or else the
/// one of the running kernel
pub fn btf_path(project: &Project) -> PathBuf {
    project
        .btf
        .clone()
        .unwrap_or_else(|| PathBuf::from(vigil_btf::VMLINUX))
}

/// loading the BTF of the manifest, or else of the running kernel. Only
/// the first must exist, the running one may be missing (in a container,
/// on another OS).
pub fn load_btf(project: &Project, diags: &mut Diagnostics) -> Option<Arc<Btf>> {
    let path = btf_path(project);
    // here we read the file ourselves because the note gives only the reason,
    // the message already names the file
    let btf = std::fs::read(&path)
        .map_err(|e| e.to_string())
        .and_then(|bytes| Btf::parse(&bytes).map_err(|e| e.to_string()));
    match btf {
        Ok(btf) => Some(Arc::new(btf)),
        Err(reason) if project.btf.is_some() => {
            diags.push(
                Diagnostic::error(format!("could not read the BTF `{}`", path.display()))
                    .with_code(codes::IO_ERROR)
                    .with_note(reason),
            );
            None
        }
        // without BTF an import from `kernel` fails at the import, which is
        // a better error than a missing file
        Err(_) => None,
    }
}

/// analyzing a loaded project with its libraries and the standard library.
/// `None` on a syntax error; with type errors the analysis is still given,
/// and every error is in `diags`
pub fn analyze(
    project: &Project,
    btf: Option<Arc<Btf>>,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<Analysis> {
    // the standard library goes after the project files, so their
    // diagnostics come first
    let std = match &project.libraries.std {
        Some(std) => std.clone(),
        None => vigil_driver::embedded_std(sources),
    };
    let modules: Vec<_> = project
        .files
        .iter()
        .chain(&project.libraries.modules)
        .cloned()
        .collect();
    vigil_driver::analyze(&modules, &std, &project.profile, btf, sources, diags)
}
