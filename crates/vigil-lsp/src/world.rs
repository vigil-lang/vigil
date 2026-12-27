//! this module keeps what the server knows: the open documents and, for
//! each project, the result of its last analysis (a [`Snapshot`]).
//!
//! A project is analyzed whole, like `vigil check`, with the texts of the
//! open documents in place of the files on disk. An analysis takes a few
//! milliseconds, so we redo it after every batch of edits instead of
//! keeping incremental state.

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

/// an open document
pub struct Document {
    /// the URI the client gave, used to answer about this document
    pub uri: String,
    pub text: String,
    pub version: i32,
    /// false for a document that is not a file (`untitled:`), analyzed
    /// alone and in memory
    pub on_disk: bool,
}

/// the result of analyzing a project once
pub struct Snapshot {
    /// the project as loaded, with the profile it was analyzed for
    pub project: Option<Project>,
    pub sources: SourceMap,
    /// `None` after a syntax error, or when the project could not be loaded
    pub analysis: Option<Analysis>,
    pub diags: Diagnostics,
    /// the source files of the project, by path
    pub files: HashMap<PathBuf, FileId>,
    /// the key of the documents that are in memory only
    pub memory: HashMap<FileId, PathBuf>,
}

impl Snapshot {
    /// the file of a document of this project
    pub fn file(&self, path: &Path) -> Option<FileId> {
        self.files.get(path).copied()
    }

    /// the text of a file of the snapshot
    pub fn text(&self, file: FileId) -> &str {
        self.sources.get(file).text()
    }
}

/// what the server knows
#[derive(Default)]
pub struct World {
    /// the open documents, by path (a made-up path for the ones in memory)
    pub docs: HashMap<PathBuf, Document>,
    /// the last snapshot of each project, by project key: the directory of
    /// its `vigil.toml`, or the path of a lone file
    pub snapshots: HashMap<PathBuf, Rc<Snapshot>>,
    /// the last snapshot of each project that had an analysis, for the
    /// requests made while the text has a syntax error
    pub last_good: HashMap<PathBuf, Rc<Snapshot>>,
    /// the project key of each open document
    pub keys: HashMap<PathBuf, PathBuf>,
    /// the BTF files read so far, by path
    btf: HashMap<PathBuf, Arc<Btf>>,
    /// the kernel to check for instead of the ones of the manifest, from
    /// the setting `vigil.kernel`
    pub kernel: Option<KernelVersion>,
}

impl World {
    /// analyzing the project of the document at `path`, with `replace` as
    /// its text if given (to probe an edit without making it). Returns the
    /// project key and the snapshot.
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

        // a document that is not a file on disk is a lone module, as
        // `vigil check` does with a file outside a project; so is a file
        // in a project directory but not among its sources (outside `src/`)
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

    /// analyzing the project of `path` and keeping the snapshot. Returns
    /// the project key.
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

    /// the current snapshot of the project of an open document
    pub fn snapshot(&self, path: &Path) -> Option<Rc<Snapshot>> {
        self.snapshots.get(self.keys.get(path)?).cloned()
    }

    /// the last snapshot with an analysis of the project of a document
    pub fn last_good(&self, path: &Path) -> Option<Rc<Snapshot>> {
        self.last_good.get(self.keys.get(path)?).cloned()
    }

    /// the BTF of a project, read once. A file that cannot be read is tried
    /// again next time, so its diagnostic stays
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
