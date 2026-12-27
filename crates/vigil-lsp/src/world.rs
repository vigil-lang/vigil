//! What the language server knows: the open documents and the analysis of each
//! project.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use vigil_btf::Btf;
use vigil_diagnostics::{Diagnostics, FileId, SourceMap};
use vigil_project::Project;
use vigil_project::analysis;
use vigil_project::deps::Libraries;
use vigil_sema::Analysis;
use vigil_target::{KernelVersion, Profile};

pub struct Document {
    pub uri: String,
    pub text: String,
    pub version: i32,

    pub on_disk: bool,
}

pub struct Snapshot {
    pub project: Option<Project>,
    pub sources: SourceMap,

    pub analysis: Option<Analysis>,
    pub diags: Diagnostics,

    pub files: HashMap<PathBuf, FileId>,

    pub memory: HashMap<FileId, PathBuf>,
}

impl Snapshot {
    pub fn file(&self, path: &Path) -> Option<FileId> {
        self.files.get(path).copied()
    }

    pub fn text(&self, file: FileId) -> &str {
        self.sources.get(file).text()
    }
}

#[derive(Default)]
pub struct World {
    pub docs: HashMap<PathBuf, Document>,

    pub snapshots: HashMap<PathBuf, Rc<Snapshot>>,

    pub last_good: HashMap<PathBuf, Rc<Snapshot>>,

    pub keys: HashMap<PathBuf, PathBuf>,

    btf: HashMap<PathBuf, Arc<Btf>>,

    pub kernel: Option<KernelVersion>,
}

impl World {
    pub fn analyze(&mut self, path: &Path, replace: Option<&str>) -> (PathBuf, Snapshot) {
        let doc = self.docs.get(path);
        let on_disk = doc.is_none_or(|d| d.on_disk);
        let mut overlays: HashMap<PathBuf, String> = self
            .docs
            .iter()
            .filter(|(_, d)| d.on_disk)
            .map(|(p, d)| (p.clone(), d.text.clone()))
            .collect();
        if let Some(text) = replace {
            overlays.insert(path.to_path_buf(), text.to_string());
        }
        let text = replace
            .map(str::to_string)
            .or_else(|| doc.map(|d| d.text.clone()))
            .unwrap_or_default();
        let mut sources = SourceMap::with_overlays(overlays);
        let mut diags = Diagnostics::new();
        let mut memory = HashMap::new();

        let mut project = if on_disk && path.exists() {
            vigil_project::load(path, false, &mut sources, &mut diags)
        } else {
            None
        };
        let outside = project.as_ref().is_some_and(|p| {
            p.root.is_some()
                && !p
                    .files
                    .iter()
                    .any(|(f, _)| sources.get(*f).path() == Some(path))
        });
        if outside {
            sources = SourceMap::new();
            diags = Diagnostics::new();
            project = None;
        }
        let project = if project.is_some() || (on_disk && path.exists() && !outside) {
            project
        } else {
            let name = path
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_else(|| "main".into());
            let file = sources.add(path.to_string_lossy(), text);
            memory.insert(file, path.to_path_buf());
            Some(Project {
                name: name.clone(),
                profile: Profile::default_profile(),
                root: None,
                btf: None,
                files: vec![(file, vec![name])],
                libraries: Libraries::default(),
            })
        };

        let Some(project) = project else {
            let key = path.to_path_buf();
            return (
                key,
                Snapshot {
                    project: None,
                    sources,
                    analysis: None,
                    diags,
                    files: HashMap::new(),
                    memory,
                },
            );
        };
        let mut project = project;
        if let Some(kernel) = self.kernel
            && let Some(profile) = Profile::new(vec![kernel], project.profile.privileged())
        {
            project.profile = profile.with_arch(project.profile.arch());
        }
        let key = project.root.clone().unwrap_or_else(|| path.to_path_buf());
        let btf = if analysis::imports_kernel(&project, &sources) {
            self.btf(&project, &mut diags)
        } else {
            None
        };
        let analysis = analysis::analyze(&project, btf, &mut sources, &mut diags);
        let mut files = HashMap::new();
        for (file, _) in &project.files {
            let source = sources.get(*file);
            match source.path() {
                Some(p) => files.insert(p.to_path_buf(), *file),
                None => files.insert(path.to_path_buf(), *file),
            };
        }
        (
            key,
            Snapshot {
                project: Some(project),
                sources,
                analysis,
                diags,
                files,
                memory,
            },
        )
    }

    pub fn refresh(&mut self, path: &Path) -> PathBuf {
        let (key, snapshot) = self.analyze(path, None);
        let snapshot = Rc::new(snapshot);
        for doc in self.docs.keys() {
            if snapshot.files.contains_key(doc) {
                self.keys.insert(doc.clone(), key.clone());
            }
        }
        self.keys.insert(path.to_path_buf(), key.clone());
        if snapshot.analysis.is_some() {
            self.last_good.insert(key.clone(), snapshot.clone());
        }
        self.snapshots.insert(key.clone(), snapshot);
        key
    }

    pub fn snapshot(&self, path: &Path) -> Option<Rc<Snapshot>> {
        self.snapshots.get(self.keys.get(path)?).cloned()
    }

    pub fn last_good(&self, path: &Path) -> Option<Rc<Snapshot>> {
        self.last_good.get(self.keys.get(path)?).cloned()
    }

    fn btf(&mut self, project: &Project, diags: &mut Diagnostics) -> Option<Arc<Btf>> {
        let path = analysis::btf_path(project);
        if let Some(btf) = self.btf.get(&path) {
            return Some(btf.clone());
        }
        let btf = analysis::load_btf(project, diags)?;
        self.btf.insert(path, btf.clone());
        Some(btf)
    }
}
