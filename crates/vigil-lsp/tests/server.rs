//! the language server through the protocol: a test client talks to the
//! server over an in-memory connection, as an editor would over stdio.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::JoinHandle;

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use lsp_types::notification::{
    DidChangeTextDocument, DidOpenTextDocument, Exit, Initialized, Notification as _,
    PublishDiagnostics,
};
use lsp_types::request::{
    Completion, DocumentSymbolRequest, Formatting, GotoDefinition, HoverRequest, Initialize,
    InlayHintRequest, PrepareRenameRequest, Rename, SemanticTokensFullRequest, Shutdown,
    SignatureHelpRequest,
};
use lsp_types::*;

/// a client of the server, running in a thread
struct Client {
    conn: Connection,
    /// the cache of the server, where it writes the standard library and the
    /// LLVM IR
    cache: PathBuf,
    /// the standard library in it
    std_dir: PathBuf,
    server: Option<JoinHandle<Result<(), String>>>,
    next_id: i32,
    /// the last diagnostics published for each URI
    diagnostics: HashMap<String, Vec<Diagnostic>>,
    versions: HashMap<String, i32>,
}

impl Client {
    fn start() -> Client {
        let (server_side, client_side) = Connection::memory();
        let cache = scratch("cache");
        let std_dir = cache.join(format!("std-{}", env!("CARGO_PKG_VERSION")));
        let options = vigil_lsp::Options {
            cache: Some(cache.clone()),
        };
        let server = std::thread::spawn(move || vigil_lsp::serve_with(server_side, options));
        let mut client = Client {
            conn: client_side,
            cache,
            std_dir,
            server: Some(server),
            next_id: 0,
            diagnostics: HashMap::new(),
            versions: HashMap::new(),
        };
        let result: InitializeResult = client.request::<Initialize>(InitializeParams::default());
        assert_eq!(
            result.capabilities.position_encoding,
            Some(PositionEncodingKind::UTF16)
        );
        client.notify::<Initialized>(InitializedParams {});
        client
    }

    fn request<R: lsp_types::request::Request>(&mut self, params: R::Params) -> R::Result {
        self.next_id += 1;
        let id = RequestId::from(self.next_id);
        self.conn
            .sender
            .send(Message::Request(Request::new(
                id.clone(),
                R::METHOD.into(),
                params,
            )))
            .unwrap();
        loop {
            match self.conn.receiver.recv().expect("the server stopped") {
                Message::Response(response) if response.id == id => {
                    let value = match response.response_result {
                        Ok(value) => value,
                        Err(error) => panic!("{} failed: {}", R::METHOD, error.message),
                    };
                    return serde_json::from_value(value).unwrap();
                }
                Message::Notification(n) => self.record(n),
                _ => {}
            }
        }
    }

    fn record(&mut self, n: Notification) {
        if n.method == PublishDiagnostics::METHOD {
            let params: PublishDiagnosticsParams = serde_json::from_value(n.params).unwrap();
            self.diagnostics
                .insert(params.uri.as_str().to_string(), params.diagnostics);
        }
    }

    fn notify<N: lsp_types::notification::Notification>(&mut self, params: N::Params) {
        self.conn
            .sender
            .send(Message::Notification(Notification::new(
                N::METHOD.into(),
                params,
            )))
            .unwrap();
    }

    fn open(&mut self, path: &Path, text: &str) -> Uri {
        let uri = uri_of(path);
        self.versions.insert(uri.as_str().to_string(), 1);
        self.notify::<DidOpenTextDocument>(DidOpenTextDocumentParams {
            text_document: TextDocumentItem {
                uri: uri.clone(),
                language_id: "vigil".into(),
                version: 1,
                text: text.into(),
            },
        });
        uri
    }

    fn change(&mut self, uri: &Uri, text: &str) {
        let version = self.versions.entry(uri.as_str().to_string()).or_default();
        *version += 1;
        let version = *version;
        self.notify::<DidChangeTextDocument>(DidChangeTextDocumentParams {
            text_document: VersionedTextDocumentIdentifier {
                uri: uri.clone(),
                version,
            },
            content_changes: vec![TextDocumentContentChangeEvent {
                range: None,
                range_length: None,
                text: text.into(),
            }],
        });
    }

    /// the diagnostics of a document after the analysis of its last text:
    /// any request makes the server analyze and publish first
    fn diagnostics(&mut self, uri: &Uri) -> Vec<Diagnostic> {
        self.symbols(uri);
        self.diagnostics
            .get(uri.as_str())
            .cloned()
            .unwrap_or_default()
    }

    fn symbols(&mut self, uri: &Uri) -> Vec<DocumentSymbol> {
        let result = self.request::<DocumentSymbolRequest>(DocumentSymbolParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        });
        match result {
            Some(DocumentSymbolResponse::Nested(symbols)) => symbols,
            _ => Vec::new(),
        }
    }

    fn hover(&mut self, uri: &Uri, at: Position) -> Option<String> {
        let hover = self.request::<HoverRequest>(HoverParams {
            text_document_position_params: position(uri, at),
            work_done_progress_params: Default::default(),
        })?;
        match hover.contents {
            HoverContents::Markup(m) => Some(m.value),
            _ => None,
        }
    }

    fn completion(&mut self, uri: &Uri, at: Position) -> Vec<String> {
        let result = self.request::<Completion>(CompletionParams {
            text_document_position: position(uri, at),
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
            context: None,
        });
        match result {
            Some(CompletionResponse::Array(items)) => items.into_iter().map(|i| i.label).collect(),
            _ => Vec::new(),
        }
    }

    fn signature(&mut self, uri: &Uri, at: Position) -> Option<(String, u32)> {
        let help = self.request::<SignatureHelpRequest>(SignatureHelpParams {
            text_document_position_params: position(uri, at),
            work_done_progress_params: Default::default(),
            context: None,
        })?;
        let sig = help.signatures.into_iter().next()?;
        Some((sig.label, help.active_parameter?))
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        if std::thread::panicking() {
            return;
        }
        self.request::<Shutdown>(());
        self.notify::<Exit>(());
        let result = self.server.take().unwrap().join().unwrap();
        assert_eq!(result, Ok(()));
    }
}

fn uri_of(path: &Path) -> Uri {
    Uri::from_str(&format!("file://{}", path.display()).replace(' ', "%20")).unwrap()
}

fn position(uri: &Uri, at: Position) -> TextDocumentPositionParams {
    TextDocumentPositionParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        position: at,
    }
}

/// the position of the `n`th (0-based) occurrence of `needle` in `text`,
/// plus `delta` columns
fn find(text: &str, needle: &str, n: usize, delta: u32) -> Position {
    let offset = text.match_indices(needle).nth(n).expect(needle).0;
    let line = text[..offset].matches('\n').count() as u32;
    let column = (offset - text[..offset].rfind('\n').map_or(0, |i| i + 1)) as u32;
    Position::new(line, column + delta)
}

/// a new empty directory for a test
fn scratch(name: &str) -> PathBuf {
    static N: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "vigil-lsp-{}-{}-{name}",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir.canonicalize().unwrap()
}

const PROGRAM: &str = "\
from std.net import XdpContext, XdpAction

struct Point:
    x: u32
    y: u32

def add(a: u32, b: u32) -> u32:
    return a + b

@xdp
def prog(ctx: XdpContext) -> XdpAction:
    p = Point(1, 2)
    total = add(p.x, p.y)
    if total > 3:
        return XdpAction.DROP
    return XdpAction.PASS
";

/// a lone file on disk, opened with `text`
fn lone(client: &mut Client, name: &str, text: &str) -> (PathBuf, Uri) {
    let dir = scratch(name);
    let path = dir.join("main.vg");
    std::fs::write(&path, text).unwrap();
    let uri = client.open(&path, text);
    (path, uri)
}

#[test]
fn diagnostics_follow_the_edits() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "diags", PROGRAM);
    assert_eq!(client.diagnostics(&uri), Vec::new());

    // a type error, with its code and position
    let bad = PROGRAM.replace("return a + b", "return a + True");
    client.change(&uri, &bad);
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].severity, Some(DiagnosticSeverity::ERROR));
    assert!(matches!(&diags[0].code, Some(NumberOrString::String(c)) if c.starts_with('E')));
    assert_eq!(diags[0].range.start.line, 7);

    // a syntax error
    client.change(&uri, &PROGRAM.replace("def add(a", "def add a"));
    assert!(!client.diagnostics(&uri).is_empty());

    // fixed: the diagnostics are cleared
    client.change(&uri, PROGRAM);
    assert_eq!(client.diagnostics(&uri), Vec::new());
}

#[test]
fn hover_definition_and_symbols() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "nav", PROGRAM);
    let hover = client.hover(&uri, find(PROGRAM, "total", 0, 1)).unwrap();
    assert!(hover.contains("total: u32"), "{hover}");
    let hover = client.hover(&uri, find(PROGRAM, "add(p", 0, 1)).unwrap();
    assert!(hover.contains("def add(a: u32, b: u32) -> u32"), "{hover}");

    let definition = client.request::<GotoDefinition>(GotoDefinitionParams {
        text_document_position_params: position(&uri, find(PROGRAM, "add(p", 0, 0)),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let Some(GotoDefinitionResponse::Scalar(location)) = definition else {
        panic!("no definition: {definition:?}");
    };
    assert_eq!(location.uri, uri);
    assert_eq!(location.range.start, find(PROGRAM, "add(a", 0, 0));

    let names: Vec<String> = client.symbols(&uri).into_iter().map(|s| s.name).collect();
    assert_eq!(names, ["Point", "add", "prog"]);
}

#[test]
fn definition_in_the_standard_library() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "std", PROGRAM);
    let definition = client.request::<GotoDefinition>(GotoDefinitionParams {
        text_document_position_params: position(&uri, find(PROGRAM, "DROP", 0, 1)),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let Some(GotoDefinitionResponse::Scalar(location)) = definition else {
        panic!("no definition: {definition:?}");
    };
    // the copy of `std/net.vg` in the cache, which holds the enum
    let path = location
        .uri
        .as_str()
        .strip_prefix("file://")
        .unwrap()
        .to_string();
    assert!(path.ends_with("/net.vg"), "{path}");
    // in the directory of the options, not in the user's cache
    assert!(Path::new(&path).starts_with(&client.std_dir), "{path}");
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains("enum XdpAction"));
}

#[test]
fn completion_while_typing() {
    let mut client = Client::start();
    // `p.` is a syntax error: the server completes on a copy with a name
    // after the dot
    let text = PROGRAM.replace("total = add(p.x, p.y)", "total = p.");
    let (_, uri) = lone(&mut client, "complete", &text);
    let members = client.completion(&uri, find(&text, "p.", 0, 2));
    assert_eq!(members, ["x", "y"]);

    // names in scope and keywords
    let text = PROGRAM.replace("    if total > 3:", "    if to");
    client.change(&uri, &text);
    let names = client.completion(&uri, find(&text, "if to", 0, 5));
    for name in ["total", "p", "add", "Point", "return", "while"] {
        assert!(names.contains(&name.to_string()), "{name} not in {names:?}");
    }

    // decorators after `@`
    let text = PROGRAM.replace("@xdp", "@x");
    client.change(&uri, &text);
    let decorators = client.completion(&uri, find(&text, "@x", 0, 2));
    assert!(decorators.contains(&"xdp".to_string()));
    assert!(decorators.contains(&"kprobe".to_string()));

    // nothing in a comment
    let text = PROGRAM.replace("    p = Point(1, 2)", "    p = Point(1, 2)  # Poi");
    client.change(&uri, &text);
    assert_eq!(
        client.completion(&uri, find(&text, "# Poi", 0, 5)),
        Vec::<String>::new()
    );
}

#[test]
fn signature_help_in_an_open_call() {
    let mut client = Client::start();
    let text = PROGRAM.replace("total = add(p.x, p.y)", "total = add(p.x, ");
    let (_, uri) = lone(&mut client, "signature", &text);
    let (label, active) = client.signature(&uri, find(&text, "p.x, ", 0, 5)).unwrap();
    assert_eq!(label, "add(a: u32, b: u32) -> u32");
    assert_eq!(active, 1);
}

#[test]
fn formatting_tokens_hints_and_rename() {
    let mut client = Client::start();
    let messy = PROGRAM.replace("Point(1, 2)", "Point( 1,2 )");
    let (_, uri) = lone(&mut client, "edit", &messy);

    let edits = client
        .request::<Formatting>(DocumentFormattingParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            options: Default::default(),
            work_done_progress_params: Default::default(),
        })
        .unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0].new_text, PROGRAM);

    let tokens = client.request::<SemanticTokensFullRequest>(SemanticTokensParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let Some(SemanticTokensResult::Tokens(tokens)) = tokens else {
        panic!("no tokens");
    };
    assert!(tokens.data.len() > 10, "{}", tokens.data.len());

    // the inferred types of `p` and `total`, not of the parameters
    let hints = client
        .request::<InlayHintRequest>(InlayHintParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            range: Range::new(Position::new(0, 0), Position::new(99, 0)),
            work_done_progress_params: Default::default(),
        })
        .unwrap();
    let labels: Vec<String> = hints
        .iter()
        .map(|h| match &h.label {
            InlayHintLabel::String(s) => s.clone(),
            _ => String::new(),
        })
        .collect();
    assert_eq!(labels, [": Point", ": u32"]);
    assert_eq!(hints[1].position, find(&messy, "total", 0, 5));

    // renaming a local
    let at = position(&uri, find(&messy, "total", 1, 0));
    let range = client.request::<PrepareRenameRequest>(at.clone());
    assert!(range.is_some());
    let edit = client
        .request::<Rename>(RenameParams {
            text_document_position: at,
            new_name: "sum".into(),
            work_done_progress_params: Default::default(),
        })
        .unwrap();
    let edits = &edit.changes.unwrap()[&uri];
    assert_eq!(edits.len(), 2);
    assert!(edits.iter().all(|e| e.new_text == "sum"));
}

#[test]
fn projects_use_the_unsaved_texts() {
    let mut client = Client::start();
    let dir = scratch("project");
    std::fs::write(dir.join("vigil.toml"), "[package]\nname = \"demo\"\n").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let util = "def double(x: u32) -> u32:\n    return x * 2\n";
    let main = "\
from std.net import XdpContext, XdpAction
from util import double

@xdp
def prog(ctx: XdpContext) -> XdpAction:
    if double(ctx.len()) > 100:
        return XdpAction.DROP
    return XdpAction.PASS
";
    std::fs::write(dir.join("src/util.vg"), util).unwrap();
    std::fs::write(dir.join("src/main.vg"), main).unwrap();
    let main_uri = client.open(&dir.join("src/main.vg"), main);
    assert_eq!(client.diagnostics(&main_uri), Vec::new());

    // an unsaved edit of `util.vg` that breaks `main.vg`: the error is
    // reported in `main.vg`, though `util.vg` on disk did not change
    let util_uri = client.open(&dir.join("src/util.vg"), util);
    client.change(&util_uri, "def double(x: u64) -> u64:\n    return x * 2\n");
    let diags = client.diagnostics(&main_uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].range.start.line, 5);
    assert_eq!(client.diagnostics(&util_uri), Vec::new());

    // and going to the definition of `double` opens `util.vg`
    let definition = client.request::<GotoDefinition>(GotoDefinitionParams {
        text_document_position_params: position(&main_uri, find(main, "double(ctx", 0, 0)),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let Some(GotoDefinitionResponse::Scalar(location)) = definition else {
        panic!("no definition: {definition:?}");
    };
    assert_eq!(location.uri, util_uri);
}

#[test]
fn typing_a_program_never_breaks_the_server() {
    // every prefix of a program, as typed, with the requests an editor
    // sends while typing; the server must answer each one
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "typing", "");
    let chars: Vec<(usize, char)> = PROGRAM.char_indices().collect();
    for (i, (offset, c)) in chars.iter().enumerate() {
        let text = &PROGRAM[..offset + c.len_utf8()];
        client.change(&uri, text);
        // the requests at a few points only, to keep the test quick
        if i % 7 == 0 || *c == '.' || *c == '(' {
            let end = find(text, &text[text.len() - c.len_utf8()..], 0, 0);
            let end = Position::new(
                text.matches('\n').count() as u32,
                (text.len() - text.rfind('\n').map_or(0, |n| n + 1)) as u32,
            )
            .max(end);
            client.completion(&uri, end);
            client.signature(&uri, end);
            client.hover(&uri, end);
            client.diagnostics(&uri);
        }
    }
    assert_eq!(client.diagnostics(&uri), Vec::new());
}

#[test]
fn a_file_outside_the_sources_of_a_project() {
    // `tests/extra.vg` is in the directory of a project but not among its
    // sources: it is analyzed alone, as `vigil check tests/extra.vg` would
    let mut client = Client::start();
    let dir = scratch("outside");
    std::fs::write(dir.join("vigil.toml"), "[package]\nname = \"demo\"\n").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("tests")).unwrap();
    std::fs::write(dir.join("src/main.vg"), "def one() -> u32:\n    return 1\n").unwrap();
    let extra = "def two() -> u32:\n    return True\n";
    std::fs::write(dir.join("tests/extra.vg"), extra).unwrap();
    let uri = client.open(&dir.join("tests/extra.vg"), extra);
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].range.start.line, 1);
    let hover = client.hover(&uri, Position::new(1, 12));
    assert!(hover.is_some());
}

/// the target of go to definition at `at`: the file name and line
fn definition_at(client: &mut Client, uri: &Uri, at: Position) -> Option<(String, u32)> {
    let definition = client.request::<GotoDefinition>(GotoDefinitionParams {
        text_document_position_params: position(uri, at),
        work_done_progress_params: Default::default(),
        partial_result_params: Default::default(),
    });
    let Some(GotoDefinitionResponse::Scalar(location)) = definition else {
        return None;
    };
    let name = location
        .uri
        .as_str()
        .rsplit('/')
        .next()
        .unwrap()
        .to_string();
    Some((name, location.range.start.line))
}

#[test]
fn definition_of_types_and_imports() {
    let mut client = Client::start();
    let text = "\
from std.net import XdpContext, XdpAction

struct Point:
    x: u32
    y: u32

def norm(p: Point) -> u32:
    return p.x + p.y

@xdp
def prog(ctx: XdpContext) -> XdpAction:
    origin: Point = Point(0, 0)
    if norm(origin) > 0:
        return XdpAction.DROP
    return XdpAction.PASS
";
    let (_, uri) = lone(&mut client, "types", text);
    // the server writes the standard library when it first points into it
    definition_at(&mut client, &uri, find(text, "XdpAction.DROP", 0, 2));
    let net = std::fs::read_to_string(client.std_dir.join("net.vg")).unwrap();
    let line_of = |needle: &str| -> u32 {
        net[..net.find(needle).expect(needle)].matches('\n').count() as u32
    };

    // the enum before `.DROP`
    let target = definition_at(&mut client, &uri, find(text, "XdpAction.DROP", 0, 2)).unwrap();
    assert_eq!(target.0, "net.vg");
    assert_eq!(target.1, line_of("enum XdpAction"));
    // types in annotations: of the standard library and of this file
    let target = definition_at(&mut client, &uri, find(text, "XdpContext)", 0, 2)).unwrap();
    assert_eq!(target, ("net.vg".into(), line_of("struct XdpContext")));
    let target = definition_at(&mut client, &uri, find(text, "Point)", 0, 1)).unwrap();
    assert_eq!(target, ("main.vg".into(), 2));
    let target = definition_at(&mut client, &uri, find(text, "Point =", 0, 1)).unwrap();
    assert_eq!(target, ("main.vg".into(), 2));
    // the names and the module path of an import
    let target = definition_at(&mut client, &uri, find(text, "XdpContext,", 0, 1)).unwrap();
    assert_eq!(target, ("net.vg".into(), line_of("struct XdpContext")));
    let target = definition_at(&mut client, &uri, find(text, "net import", 0, 1)).unwrap();
    assert_eq!(target, ("net.vg".into(), 0));
}

fn code_lenses(client: &mut Client, uri: &Uri) -> Vec<String> {
    let lenses = client
        .request::<lsp_types::request::CodeLensRequest>(CodeLensParams {
            text_document: TextDocumentIdentifier { uri: uri.clone() },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        })
        .unwrap_or_default();
    lenses
        .into_iter()
        .map(|l| l.command.map(|c| c.title).unwrap_or_default())
        .collect()
}

fn command(client: &mut Client, name: &str, uri: &Uri) -> Option<serde_json::Value> {
    client.request::<lsp_types::request::ExecuteCommand>(ExecuteCommandParams {
        command: name.into(),
        arguments: vec![serde_json::Value::String(uri.as_str().into())],
        work_done_progress_params: Default::default(),
    })
}

fn has_clang() -> bool {
    std::process::Command::new(std::env::var("VIGIL_CLANG").unwrap_or_else(|_| "clang".into()))
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

const WITH_MAP: &str = "\
from std.net import XdpContext, XdpAction

map counts: Hash[u32, u64](max_entries=64)
event seen: RingBuf[u32](size=4096)

@xdp
def prog(ctx: XdpContext) -> XdpAction:
    match counts.get(1):
        case Some(n):
            n += 1
        case None:
            pass
    seen.emit(ctx.len())
    return XdpAction.PASS
";

#[test]
fn maps_on_hover() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "maphover", WITH_MAP);
    let hover = client
        .hover(&uri, find(WITH_MAP, "counts.get", 0, 2))
        .unwrap();
    assert!(
        hover.contains("map counts: Hash[u32, u64](max_entries=64)"),
        "{hover}"
    );
    let hover = client
        .hover(&uri, find(WITH_MAP, "seen.emit", 0, 2))
        .unwrap();
    assert!(
        hover.contains("event seen: RingBuf[u32](size=4096)"),
        "{hover}"
    );
}

#[test]
fn measures_of_programs_and_the_ir() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "measure", WITH_MAP);
    let clang = has_clang();
    // before a build: a lens to measure, and one to see the IR
    let lenses = code_lenses(&mut client, &uri);
    assert_eq!(lenses.len(), 2, "{lenses:?}");
    assert!(lenses[0].starts_with("@xdp: "), "{lenses:?}");
    assert_eq!(lenses[1], "LLVM IR");

    // the IR, without or with clang, written to the cache of the server
    let result = command(&mut client, "vigil.showIr", &uri).unwrap();
    let target = result["uri"]
        .as_str()
        .unwrap()
        .strip_prefix("file://")
        .unwrap()
        .to_string();
    assert!(Path::new(&target).starts_with(&client.cache), "{target}");
    let ir = std::fs::read_to_string(&target).unwrap();
    assert!(ir.contains("define") && ir.contains("prog"), "{ir}");
    if !clang {
        eprintln!("no clang: the build is not tested");
        return;
    }

    // `vigil.build` builds with clang: the lens has the measures
    command(&mut client, "vigil.build", &uri);
    let lenses = code_lenses(&mut client, &uri);
    eprintln!("lens: {}", lenses[0]);
    assert!(
        lenses[0].starts_with("@xdp: ")
            && lenses[0].contains(" instructions, ")
            && lenses[0].contains(" of 512 B of stack")
            && lenses[0].contains("the verifier walks"),
        "{lenses:?}"
    );

    // an edit makes the measures stale; saving builds again
    let edited = WITH_MAP.replace("n += 1", "n += 2");
    client.change(&uri, &edited);
    assert!(code_lenses(&mut client, &uri)[0].contains("measure"));
    client.notify::<lsp_types::notification::DidSaveTextDocument>(DidSaveTextDocumentParams {
        text_document: TextDocumentIdentifier { uri: uri.clone() },
        text: None,
    });
    assert!(code_lenses(&mut client, &uri)[0].contains(" instructions, "));
}

#[test]
fn the_kernel_setting() {
    let mut client = Client::start();
    let (_, uri) = lone(&mut client, "kernel", WITH_MAP);
    assert_eq!(client.diagnostics(&uri), Vec::new());
    // ring buffers need 5.8: on 5.4 the event is an error
    client.notify::<lsp_types::notification::DidChangeConfiguration>(
        DidChangeConfigurationParams {
            settings: serde_json::json!({ "vigil": { "kernel": "linux-5.4" } }),
        },
    );
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(
        diags[0].message.contains("linux-5.8"),
        "{}",
        diags[0].message
    );
    // back to the default
    client.notify::<lsp_types::notification::DidChangeConfiguration>(
        DidChangeConfigurationParams {
            settings: serde_json::json!({ "vigil": { "kernel": "" } }),
        },
    );
    assert_eq!(client.diagnostics(&uri), Vec::new());
}

#[test]
fn the_errors_of_a_build() {
    if !has_clang() {
        return;
    }
    // an unrolled loop that needs more stack than the kernel allows: only the
    // build finds it, and it is reported on the program
    let mut client = Client::start();
    let text = "\
from std.net import XdpContext, XdpAction, Byte

@xdp
def p(ctx: XdpContext) -> XdpAction:
    total: u32 = 0
    @unroll
    for i in range(300):
        total += u32(ctx.parse[Byte](u32(i))?.value)
    if total > 1:
        return XdpAction.DROP
    return XdpAction.PASS
";
    let (_, uri) = lone(&mut client, "limits", text);
    assert_eq!(client.diagnostics(&uri), Vec::new());
    command(&mut client, "vigil.build", &uri);
    let diags = client.diagnostics(&uri);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(
        diags[0].message.contains("uses too much stack"),
        "{}",
        diags[0].message
    );
    assert_eq!(diags[0].range.start.line, 3);
    // clang could not build it: the lens says so
    let lenses = code_lenses(&mut client, &uri);
    assert_eq!(
        lenses[0], "@xdp: the build failed (see the errors)",
        "{lenses:?}"
    );
    // an edit drops the errors of the build with its measures
    client.change(&uri, &text.replace("range(300)", "range(3)"));
    assert_eq!(client.diagnostics(&uri), Vec::new());
}
