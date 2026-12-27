//! The analysis of a loaded project, with the standard library and the kernel
//! BTF.

use std::path::PathBuf;
use std::sync::Arc;

use vigil_btf::Btf;
use vigil_diagnostics::{Diagnostic, Diagnostics, SourceMap, codes};
use vigil_sema::Analysis;

use crate::Project;

pub fn imports_kernel(project: &Project, sources: &SourceMap) -> bool {
    project
        .files
        .iter()
        .any(|(file, _)| sources.get(*file).text().contains("kernel"))
}

pub fn btf_path(project: &Project) -> PathBuf {
    project
        .btf
        .clone()
        .unwrap_or_else(|| PathBuf::from(vigil_btf::VMLINUX))
}

pub fn load_btf(project: &Project, diags: &mut Diagnostics) -> Option<Arc<Btf>> {
    let path = btf_path(project);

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

        Err(_) => None,
    }
}

pub fn analyze(
    project: &Project,
    btf: Option<Arc<Btf>>,
    sources: &mut SourceMap,
    diags: &mut Diagnostics,
) -> Option<Analysis> {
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
