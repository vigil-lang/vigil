//! this module is the loop of the server: it answers the requests and
//! handles the notifications of one client, over a [`Connection`].
//!
//! Edits only record the new text and mark the document as changed. The
//! analysis runs when no message is waiting, so a burst of keystrokes is
//! analyzed once, and before any request, so every answer is about the
//! current text. Saving a document also builds its project with clang
//! ([`crate::measure`]), for the measures shown above each program and the
//! errors of the kernel limits.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::str::FromStr;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::notification::{
    DidChangeConfiguration, DidChangeTextDocument, DidChangeWatchedFiles, DidCloseTextDocument,
    DidOpenTextDocument, DidSaveTextDocument, Notification as _, PublishDiagnostics, ShowMessage,
};
use lsp_types::request::{
    CodeLensRequest, Completion, DocumentHighlightRequest, DocumentSymbolRequest, ExecuteCommand,
    Formatting, GotoDefinition, HoverRequest, InlayHintRequest, PrepareRenameRequest, References,
    Rename, Request as _, SemanticTokensFullRequest, SignatureHelpRequest,
};
use lsp_types::{
    CodeLensOptions, CompletionOptions, DiagnosticRelatedInformation, DiagnosticSeverity,
    ExecuteCommandOptions, InitializeParams, Location, MessageType, NumberOrString, OneOf,
    PublishDiagnosticsParams, RenameOptions, SemanticTokensFullOptions, SemanticTokensLegend,
    SemanticTokensOptions, ServerCapabilities, ServerInfo, ShowMessageParams, SignatureHelpOptions,
    TextDocumentSyncCapability, TextDocumentSyncKind, Uri,
};
use serde_json::Value;
use vigil_codegen_llvm::clang::Clang;
use vigil_diagnostics::{Diagnostic, Severity, Span};

use crate::features;
use crate::measure::{self, Build};
use crate::position::{Encoding, LineIndex};
use crate::uri;
use crate::world::{Document, Snapshot, World};

pub struct Server {
    conn: Connection,
    pub(crate) world: World,
    pub(crate) encoding: Encoding,
    /// documents edited since the last analysis
    dirty: HashSet<PathBuf>,
    /// the files we published diagnostics for, by project key, to clear
    /// the ones that no longer have any
    published: HashMap<PathBuf, HashSet<PathBuf>>,
    /// the cache of the server: the built-in standard library, for "go to
    /// definition" into it (`std-<version>/`), and the LLVM IR shown
    /// (`ir/`)
    pub(crate) cache: Option<PathBuf>,
    /// the last build of each project, by project key, while its texts have
    /// not changed
    pub(crate) builds: HashMap<PathBuf, Build>,
    /// the documents whose project is built at the next analysis
    build_next: HashSet<PathBuf>,
    /// clang, found at the first build
    clang: Option<Result<Clang, String>>,
    /// what the client accepts: `workspace/codeLens/refresh` and
    /// `window/showDocument`
    lens_refresh: bool,
    pub(crate) show_document: bool,
    /// the id of the next request to the client
    next_request: i32,
}

/// the commands the server runs (`workspace/executeCommand`), each with the
/// URI of a document as argument: build its project and measure its
/// programs, or open the LLVM IR of its project
pub const COMMANDS: &[&str] = &["vigil.build", "vigil.showIr"];

/// what the server can do, given the negotiated encoding
fn capabilities(encoding: Encoding) -> ServerCapabilities {
    ServerCapabilities {
        position_encoding: Some(encoding.kind()),
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        hover_provider: Some(lsp_types::HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        references_provider: Some(OneOf::Left(true)),
        document_highlight_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        document_formatting_provider: Some(OneOf::Left(true)),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: Default::default(),
        })),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".into(), "@".into()]),
            ..Default::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".into(), ",".into()]),
            retrigger_characters: None,
            work_done_progress_options: Default::default(),
        }),
        semantic_tokens_provider: Some(
            SemanticTokensOptions {
                legend: SemanticTokensLegend {
                    token_types: features::TOKEN_TYPES.to_vec(),
                    token_modifiers: features::TOKEN_MODIFIERS.to_vec(),
                },
                full: Some(SemanticTokensFullOptions::Bool(true)),
                range: None,
                work_done_progress_options: Default::default(),
            }
            .into(),
        ),
        inlay_hint_provider: Some(OneOf::Left(true)),
        code_lens_provider: Some(CodeLensOptions {
            resolve_provider: Some(false),
        }),
        execute_command_provider: Some(ExecuteCommandOptions {
            commands: COMMANDS.iter().map(|c| c.to_string()).collect(),
            work_done_progress_options: Default::default(),
        }),
        ..Default::default()
    }
}

/// what a server can be given besides its connection
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// the cache of the server, where it writes the built-in standard
    /// library for "go to definition" (`std-<version>/`) and the LLVM IR it
    /// shows (`ir/`); `None` for the user's cache (`~/.cache/vigil`)
    pub cache: Option<PathBuf>,
}

/// serving one client until it asks to exit. The connection is already
/// open; `run` gives it stdio.
pub fn serve(conn: Connection) -> Result<(), String> {
    serve_with(conn, Options::default())
}

/// [`serve`] with options
pub fn serve_with(conn: Connection, options: Options) -> Result<(), String> {
    let (id, params) = conn.initialize_start().map_err(|e| e.to_string())?;
    let params: InitializeParams = serde_json::from_value(params).map_err(|e| e.to_string())?;
    let offered = params
        .capabilities
        .general
        .as_ref()
        .and_then(|g| g.position_encodings.as_deref());
    let encoding = Encoding::negotiate(offered);
    let lens_refresh = params
        .capabilities
        .workspace
        .as_ref()
        .and_then(|w| w.code_lens.as_ref())
        .and_then(|c| c.refresh_support)
        .unwrap_or(false);
    let show_document = params
        .capabilities
        .window
        .as_ref()
        .and_then(|w| w.show_document.as_ref())
        .is_some_and(|s| s.support);
    let kernel = params
        .initialization_options
        .as_ref()
        .and_then(kernel_setting);
    let result = serde_json::json!({
        "capabilities": capabilities(encoding),
        "serverInfo": ServerInfo {
            name: "vigil".into(),
            version: Some(env!("CARGO_PKG_VERSION").into()),
        },
    });
    conn.initialize_finish(id, result)
        .map_err(|e| e.to_string())?;
    let mut server = Server {
        conn,
        world: World::default(),
        encoding,
        dirty: HashSet::new(),
        published: HashMap::new(),
        cache: options.cache.or_else(crate::stdfiles::cache),
        builds: HashMap::new(),
        build_next: HashSet::new(),
        clang: None,
        lens_refresh,
        show_document,
        next_request: 0,
    };
    server.world.kernel = kernel.flatten();
    server.run()
}

impl Server {
    fn run(&mut self) -> Result<(), String> {
        loop {
            // analyze once the burst of messages is over
            if !self.dirty.is_empty() && self.conn.receiver.is_empty() {
                self.flush();
            }
            let Ok(message) = self.conn.receiver.recv() else {
                return Ok(());
            };
            match message {
                Message::Request(request) => {
                    if self
                        .conn
                        .handle_shutdown(&request)
                        .map_err(|e| e.to_string())?
                    {
                        return Ok(());
                    }
                    self.flush();
                    let response = self.request(request);
                    self.send(Message::Response(response));
                }
                Message::Notification(notification) => {
                    if notification.method == "exit" {
                        return Ok(());
                    }
                    self.notification(notification);
                }
                Message::Response(_) => {}
            }
        }
    }

    fn send(&self, message: Message) {
        let _ = self.conn.sender.send(message);
    }

    // -----------------------------------------------------------------------
    // notifications

    fn notification(&mut self, n: Notification) {
        match n.method.as_str() {
            DidOpenTextDocument::METHOD => {
                let Ok(p) =
                    n.extract::<lsp_types::DidOpenTextDocumentParams>(DidOpenTextDocument::METHOD)
                else {
                    return;
                };
                let doc = p.text_document;
                let (path, on_disk) = document_path(doc.uri.as_str());
                self.world.docs.insert(
                    path.clone(),
                    Document {
                        uri: doc.uri.as_str().to_string(),
                        text: doc.text,
                        version: doc.version,
                        on_disk,
                    },
                );
                self.dirty.insert(path);
            }
            DidChangeTextDocument::METHOD => {
                let Ok(p) = n.extract::<lsp_types::DidChangeTextDocumentParams>(
                    DidChangeTextDocument::METHOD,
                ) else {
                    return;
                };
                let (path, _) = document_path(p.text_document.uri.as_str());
                if let Some(doc) = self.world.docs.get_mut(&path) {
                    // full synchronization: the last change is the whole text
                    if let Some(change) = p.content_changes.into_iter().last() {
                        doc.text = change.text;
                    }
                    doc.version = p.text_document.version;
                    self.dirty.insert(path);
                }
            }
            DidSaveTextDocument::METHOD => {
                // a file changed on disk: every project may see it; the
                // project of the saved document is also built
                if let Ok(p) =
                    n.extract::<lsp_types::DidSaveTextDocumentParams>(DidSaveTextDocument::METHOD)
                {
                    let (path, _) = document_path(p.text_document.uri.as_str());
                    self.build_next.insert(path);
                }
                let paths: Vec<PathBuf> = self.world.docs.keys().cloned().collect();
                self.dirty.extend(paths);
            }
            DidChangeWatchedFiles::METHOD => {
                let paths: Vec<PathBuf> = self.world.docs.keys().cloned().collect();
                self.dirty.extend(paths);
            }
            DidChangeConfiguration::METHOD => {
                let Ok(p) = n.extract::<lsp_types::DidChangeConfigurationParams>(
                    DidChangeConfiguration::METHOD,
                ) else {
                    return;
                };
                if let Some(kernel) = kernel_setting(&p.settings)
                    && kernel != self.world.kernel
                {
                    // another kernel: every project is checked again
                    self.world.kernel = kernel;
                    self.builds.clear();
                    let paths: Vec<PathBuf> = self.world.docs.keys().cloned().collect();
                    self.dirty.extend(paths);
                }
            }
            DidCloseTextDocument::METHOD => {
                let Ok(p) = n
                    .extract::<lsp_types::DidCloseTextDocumentParams>(DidCloseTextDocument::METHOD)
                else {
                    return;
                };
                let (path, on_disk) = document_path(p.text_document.uri.as_str());
                self.world.docs.remove(&path);
                self.dirty.remove(&path);
                // the file is read from disk again, which may change the
                // diagnostics of its project; a document in memory is gone
                if on_disk {
                    let others: Vec<PathBuf> = self.world.docs.keys().cloned().collect();
                    self.dirty.extend(others);
                } else if let Some(key) = self.world.keys.remove(&path) {
                    self.world.snapshots.remove(&key);
                    self.world.last_good.remove(&key);
                    self.publish_for(&key, None, HashMap::new());
                }
            }
            _ => {}
        }
    }

    /// analyzing the projects of the changed documents and publishing their
    /// diagnostics
    fn flush(&mut self) {
        let dirty: Vec<PathBuf> = self.dirty.drain().collect();
        let mut done = HashSet::new();
        for path in dirty {
            if !self.world.docs.contains_key(&path) {
                continue;
            }
            // one analysis per project, even when several of its documents
            // changed
            if let Some(key) = self.world.keys.get(&path)
                && done.contains(key)
            {
                continue;
            }
            let key = self.world.refresh(&path);
            done.insert(key.clone());
            // the texts changed, so the measures of the last build are stale
            self.builds.remove(&key);
            let build = self
                .world
                .docs
                .keys()
                .any(|d| self.build_next.contains(d) && self.world.keys.get(d) == Some(&key));
            if build {
                self.build(&key);
            }
            self.publish(&key, &path);
        }
        self.build_next.clear();
    }

    /// clang, found once; the error says why it is missing
    fn clang(&mut self) -> Result<&Clang, String> {
        self.clang
            .get_or_insert_with(Clang::discover)
            .as_ref()
            .map_err(|e| e.clone())
    }

    /// building the project `key` with clang and keeping the result; asking
    /// the client to show the new measures
    pub(crate) fn build(&mut self, key: &Path) {
        let Some(snapshot) = self.world.snapshots.get(key).cloned() else {
            return;
        };
        let clang = match self.clang() {
            Ok(clang) => clang.clone(),
            Err(_) => return,
        };
        if let Some(build) = measure::build(&snapshot, &clang) {
            self.builds.insert(key.to_path_buf(), build);
            if self.lens_refresh {
                self.request_client("workspace/codeLens/refresh", Value::Null);
            }
        }
    }

    /// sending a request to the client; its answer is ignored
    pub(crate) fn request_client(&mut self, method: &str, params: impl serde::Serialize) {
        self.next_request += 1;
        let id = lsp_server::RequestId::from(format!("vigil-{}", self.next_request));
        self.send(Message::Request(Request::new(id, method.into(), params)));
    }

    /// a message for the user, in the editor
    pub(crate) fn show_message(&self, typ: MessageType, message: String) {
        self.send(Message::Notification(Notification::new(
            ShowMessage::METHOD.into(),
            ShowMessageParams { typ, message },
        )));
    }

    /// why clang cannot build, if it cannot
    pub(crate) fn clang_missing(&mut self) -> Option<String> {
        self.clang().err()
    }

    // -----------------------------------------------------------------------
    // diagnostics

    /// publishing the diagnostics of the project `key`, analyzed because of
    /// the document at `trigger`
    pub(crate) fn publish(&mut self, key: &Path, trigger: &Path) {
        let Some(snapshot) = self.world.snapshots.get(key).cloned() else {
            return;
        };
        let mut by_file: HashMap<PathBuf, Vec<lsp_types::Diagnostic>> = HashMap::new();
        // the errors of the last build (kernel limits, clang) come after the
        // ones of the analysis
        let built: Vec<Diagnostic> = self
            .builds
            .get(key)
            .map(|b| b.diags.iter().cloned().collect())
            .unwrap_or_default();
        for diag in snapshot.diags.iter().chain(built.iter()) {
            let (path, range) = match diag.anchor() {
                Some(span) => match self.file_path(&snapshot, span) {
                    Some(path) => (path, self.range(&snapshot, span)),
                    // a diagnostic in the standard library: not the user's
                    None => continue,
                },
                // a diagnostic of the whole project: on the document
                None => (trigger.to_path_buf(), lsp_types::Range::default()),
            };
            let mut message = diag.message.clone();
            for label in &diag.labels {
                if label.primary && !label.message.is_empty() && label.message != diag.message {
                    message.push_str(&format!("\n{}", label.message));
                }
            }
            for note in &diag.notes {
                message.push_str(&format!("\nnote: {note}"));
            }
            for help in &diag.help {
                message.push_str(&format!("\nhelp: {help}"));
            }
            let related: Vec<DiagnosticRelatedInformation> = diag
                .labels
                .iter()
                .filter(|l| !l.primary && !l.message.is_empty())
                .filter_map(|l| {
                    Some(DiagnosticRelatedInformation {
                        location: self.location(&snapshot, l.span)?,
                        message: l.message.clone(),
                    })
                })
                .collect();
            by_file
                .entry(path)
                .or_default()
                .push(lsp_types::Diagnostic {
                    range,
                    severity: Some(match diag.severity {
                        Severity::Error => DiagnosticSeverity::ERROR,
                        Severity::Warning => DiagnosticSeverity::WARNING,
                        Severity::Note => DiagnosticSeverity::INFORMATION,
                    }),
                    code: diag.code.map(|c| NumberOrString::String(c.to_string())),
                    source: Some("vigil".into()),
                    message,
                    related_information: (!related.is_empty()).then_some(related),
                    ..Default::default()
                });
        }
        self.publish_for(key, Some(&snapshot), by_file);
    }

    /// sending the diagnostics of each file, and empty lists for the files
    /// of the project that had some and no longer do
    fn publish_for(
        &mut self,
        key: &Path,
        _snapshot: Option<&Snapshot>,
        by_file: HashMap<PathBuf, Vec<lsp_types::Diagnostic>>,
    ) {
        let before = self.published.remove(key).unwrap_or_default();
        let now: HashSet<PathBuf> = by_file.keys().cloned().collect();
        for path in before.difference(&now) {
            self.send_diagnostics(path, Vec::new());
        }
        for (path, diagnostics) in by_file {
            self.send_diagnostics(&path, diagnostics);
        }
        self.published.insert(key.to_path_buf(), now);
    }

    fn send_diagnostics(&self, path: &Path, diagnostics: Vec<lsp_types::Diagnostic>) {
        let doc = self.world.docs.get(path);
        let uri = doc.map_or_else(|| uri::from_path(path), |d| d.uri.clone());
        let Ok(uri) = Uri::from_str(&uri) else {
            return;
        };
        let params = PublishDiagnosticsParams {
            uri,
            diagnostics,
            version: doc.map(|d| d.version),
        };
        self.send(Message::Notification(Notification::new(
            PublishDiagnostics::METHOD.into(),
            params,
        )));
    }

    // -----------------------------------------------------------------------
    // spans

    /// the path of the file of a span: a file on disk, an open document in
    /// memory, or a file of the built-in standard library (written to the
    /// cache). `None` for the standard library when we cannot write it.
    pub(crate) fn file_path(&self, snapshot: &Snapshot, span: Span) -> Option<PathBuf> {
        let source = snapshot.sources.get(span.file);
        if let Some(path) = snapshot.memory.get(&span.file) {
            return Some(path.clone());
        }
        if let Some(path) = source.path() {
            return Some(path.to_path_buf());
        }
        None
    }

    /// the location of a span, for "go to definition" and references. The
    /// built-in standard library is shown from its copy in the cache.
    pub(crate) fn location(&self, snapshot: &Snapshot, span: Span) -> Option<Location> {
        let source = snapshot.sources.get(span.file);
        let uri = match self.file_path(snapshot, span) {
            Some(path) => self
                .world
                .docs
                .get(&path)
                .map_or_else(|| uri::from_path(&path), |d| d.uri.clone()),
            None => {
                let dir = crate::stdfiles::std_dir(self.cache.as_deref()?);
                let path = crate::stdfiles::path(&dir, source.name())?;
                uri::from_path(&path)
            }
        };
        Some(Location {
            uri: Uri::from_str(&uri).ok()?,
            range: self.range(snapshot, span),
        })
    }

    pub(crate) fn range(&self, snapshot: &Snapshot, span: Span) -> lsp_types::Range {
        LineIndex::new(snapshot.text(span.file), self.encoding).range(span.range())
    }

    // -----------------------------------------------------------------------
    // requests

    fn request(&mut self, request: Request) -> Response {
        let id = request.id.clone();
        let result = match request.method.as_str() {
            HoverRequest::METHOD => self.with(request, features::hover),
            GotoDefinition::METHOD => self.with(request, features::definition),
            References::METHOD => self.with(request, features::references),
            DocumentHighlightRequest::METHOD => self.with(request, features::highlight),
            DocumentSymbolRequest::METHOD => self.with(request, features::symbols),
            SemanticTokensFullRequest::METHOD => self.with(request, features::semantic_tokens),
            InlayHintRequest::METHOD => self.with(request, features::inlay_hints),
            Formatting::METHOD => self.with(request, features::formatting),
            Completion::METHOD => self.with(request, features::completion),
            SignatureHelpRequest::METHOD => self.with(request, features::signature_help),
            CodeLensRequest::METHOD => self.with(request, features::code_lens),
            ExecuteCommand::METHOD => self.with(request, features::execute_command),
            PrepareRenameRequest::METHOD => self.with(request, features::prepare_rename),
            Rename::METHOD => self.with(request, features::rename),
            _ => {
                return Response::new_err(
                    id,
                    ErrorCode::MethodNotFound as i32,
                    format!("unknown request `{}`", request.method),
                );
            }
        };
        match result {
            Ok(value) => Response::new_ok(id, value),
            Err(message) => Response::new_err(id, ErrorCode::InvalidParams as i32, message),
        }
    }

    /// decoding the parameters of a request and calling its handler
    fn with<P, R>(
        &mut self,
        request: Request,
        handler: fn(&mut Server, P) -> Option<R>,
    ) -> Result<Value, String>
    where
        P: serde::de::DeserializeOwned,
        R: serde::Serialize,
    {
        let params: P = serde_json::from_value(request.params).map_err(|e| e.to_string())?;
        let result = handler(self, params);
        serde_json::to_value(result).map_err(|e| e.to_string())
    }
}

/// the key of a document: its path for a `file:` URI, else a made-up path
/// from the URI, with whether it is on disk
pub(crate) fn document_path(uri: &str) -> (PathBuf, bool) {
    match uri::to_path(uri) {
        Some(path) => (path.canonicalize().unwrap_or(path), true),
        None => (PathBuf::from(uri), false),
    }
}

/// the setting `vigil.kernel` in the initialization options or a
/// configuration change, as `{"vigil": {"kernel": "linux-5.15"}}` or
/// `{"kernel": "5.15"}`: `Some(None)` for no kernel (the manifest's), `None`
/// when the setting is not there
fn kernel_setting(settings: &Value) -> Option<Option<vigil_target::KernelVersion>> {
    let value = settings
        .get("vigil")
        .and_then(|v| v.get("kernel"))
        .or_else(|| settings.get("kernel"))?;
    Some(match value.as_str() {
        Some(text) if !text.trim().is_empty() => text.trim().parse().ok(),
        _ => None,
    })
}
