//! this module answers the requests of the editor, each with a query of
//! `vigil_sema::ide` on the current analysis.
//!
//! While the text has a syntax error there is no current analysis. Most
//! requests then answer nothing. Completion and signature help, which are
//! asked exactly while the text is incomplete (`x.` or `f(`), analyze a copy
//! of the text with a made-up name at the cursor (`x.__vigil_complete`) and,
//! if that does not parse either, use the last analysis that worked.

use std::collections::HashMap;
use std::path::PathBuf;
use std::rc::Rc;
use std::str::FromStr;

use lsp_types::{
    CodeLens, CodeLensParams, Command, CompletionItem, CompletionItemKind, CompletionParams,
    CompletionResponse, DocumentFormattingParams, DocumentHighlight, DocumentHighlightParams,
    DocumentSymbol, DocumentSymbolParams, DocumentSymbolResponse, ExecuteCommandParams,
    GotoDefinitionParams, GotoDefinitionResponse, Hover, HoverContents, HoverParams, InlayHint,
    InlayHintKind, InlayHintLabel, InlayHintParams, Location, MarkupContent, MarkupKind,
    MessageType, ParameterInformation, ParameterLabel, PrepareRenameResponse, ReferenceParams,
    RenameParams, SemanticToken, SemanticTokenModifier, SemanticTokenType, SemanticTokens,
    SemanticTokensParams, SemanticTokensResult, SignatureHelp, SignatureHelpParams,
    SignatureInformation, SymbolKind, TextDocumentPositionParams, TextEdit, Uri, WorkspaceEdit,
};
use vigil_diagnostics::{FileId, Span};
use vigil_sema::ide::{self, Kind, MemberKind, TokenKind};

use crate::position::LineIndex;
use crate::server::{Server, document_path};
use crate::world::Snapshot;

/// the name put at the cursor to analyze an incomplete text
const PLACEHOLDER: &str = "__vigil_complete";

/// the token types of the semantic tokens, in the order of their indices
pub const TOKEN_TYPES: &[SemanticTokenType] = &[
    SemanticTokenType::NAMESPACE,
    SemanticTokenType::TYPE,
    SemanticTokenType::STRUCT,
    SemanticTokenType::ENUM,
    SemanticTokenType::PARAMETER,
    SemanticTokenType::VARIABLE,
    SemanticTokenType::PROPERTY,
    SemanticTokenType::ENUM_MEMBER,
    SemanticTokenType::FUNCTION,
    SemanticTokenType::METHOD,
    SemanticTokenType::DECORATOR,
];

/// the token modifiers, as bits: a constant is `readonly`, a map `static`
/// (a variable of the object file, shared by every run)
pub const TOKEN_MODIFIERS: &[SemanticTokenModifier] = &[
    SemanticTokenModifier::READONLY,
    SemanticTokenModifier::STATIC,
];

fn token_type(kind: TokenKind) -> (u32, u32) {
    match kind {
        TokenKind::Namespace => (0, 0),
        TokenKind::Type => (1, 0),
        TokenKind::Struct => (2, 0),
        TokenKind::Enum => (3, 0),
        TokenKind::Parameter => (4, 0),
        TokenKind::Variable => (5, 0),
        TokenKind::Property => (6, 0),
        TokenKind::EnumMember => (7, 0),
        TokenKind::Function => (8, 0),
        TokenKind::Method => (9, 0),
        TokenKind::Decorator => (10, 0),
        TokenKind::Constant => (5, 0b01),
        TokenKind::Map => (5, 0b10),
    }
}

/// an open document with the current analysis of its project
struct At {
    snapshot: Rc<Snapshot>,
    file: FileId,
    /// the byte offset of the position of the request
    offset: usize,
}

impl Server {
    /// the current analysis of a document, with the offset of `position`.
    /// `None` while the text has a syntax error.
    fn at(&self, uri: &Uri, position: lsp_types::Position) -> Option<At> {
        let (path, _) = document_path(uri.as_str());
        let snapshot = self.world.snapshot(&path)?;
        snapshot.analysis.as_ref()?;
        let file = snapshot.file(&path)?;
        let offset = LineIndex::new(snapshot.text(file), self.encoding).offset(position);
        Some(At {
            snapshot,
            file,
            offset,
        })
    }

    /// the text of an open document
    fn text(&self, uri: &Uri) -> Option<(PathBuf, String)> {
        let (path, _) = document_path(uri.as_str());
        let text = self.world.docs.get(&path)?.text.clone();
        Some((path, text))
    }

    /// an analysis of the document at `path`, with the cursor at `cursor`
    /// of its current text, to ask about `query` (at or before the cursor):
    /// the current analysis, else the one of a copy with an insertion at the
    /// cursor that parses, else the last one that worked. The offset of the
    /// result is `query` in the text of that analysis.
    fn analysis_near(
        &mut self,
        path: &std::path::Path,
        text: &str,
        cursor: usize,
        query: usize,
    ) -> Option<At> {
        if let Some(snapshot) = self.world.snapshot(path)
            && snapshot.analysis.is_some()
            && let Some(file) = snapshot.file(path)
            && snapshot.text(file) == text
        {
            return Some(At {
                snapshot,
                file,
                offset: query,
            });
        }
        for insert in [
            PLACEHOLDER.to_string(),
            format!("{PLACEHOLDER})"),
            format!("{PLACEHOLDER}):"),
            format!("{PLACEHOLDER}:"),
        ] {
            let probe = format!("{}{insert}{}", &text[..cursor], &text[cursor..]);
            let (_, snapshot) = self.world.analyze(path, Some(&probe));
            if snapshot.analysis.is_some()
                && let Some(file) = snapshot.file(path)
            {
                return Some(At {
                    snapshot: Rc::new(snapshot),
                    file,
                    offset: query,
                });
            }
        }
        let snapshot = self.world.last_good(path)?;
        let file = snapshot.file(path)?;
        let offset = moved_offset(snapshot.text(file), text, query);
        Some(At {
            snapshot,
            file,
            offset,
        })
    }

    fn locations(&self, snapshot: &Snapshot, spans: Vec<Span>) -> Vec<Location> {
        spans
            .into_iter()
            .filter_map(|span| self.location(snapshot, span))
            .collect()
    }
}

/// where `offset` of the text `new` is in the text `old`, which differs by
/// one edited region: the same offset before it, the same distance from the
/// end after it, and the start of the region inside it
fn moved_offset(old: &str, new: &str, offset: usize) -> usize {
    let prefix = old
        .bytes()
        .zip(new.bytes())
        .take_while(|(a, b)| a == b)
        .count();
    let suffix = old
        .bytes()
        .rev()
        .zip(new.bytes().rev())
        .take_while(|(a, b)| a == b)
        .count()
        .min(old.len().min(new.len()) - prefix);
    let mut moved = if offset <= prefix {
        offset
    } else if offset >= new.len() - suffix {
        old.len() - (new.len() - offset)
    } else {
        prefix
    };
    while !old.is_char_boundary(moved) {
        moved -= 1;
    }
    moved
}

fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// the identifier around `offset`, as a byte range
fn word_at(text: &str, offset: usize) -> Option<std::ops::Range<usize>> {
    let bytes = text.as_bytes();
    let mut start = offset.min(bytes.len());
    while start > 0 && is_ident(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = offset.min(bytes.len());
    while end < bytes.len() && is_ident(bytes[end]) {
        end += 1;
    }
    (start < end).then_some(start..end)
}

// ---------------------------------------------------------------------------
// navigation

pub fn hover(server: &mut Server, p: HoverParams) -> Option<Hover> {
    let q = p.text_document_position_params;
    let at = server.at(&q.text_document.uri, q.position)?;
    let analysis = at.snapshot.analysis.as_ref()?;
    let (span, text) = ide::hover(analysis, at.file, at.offset)?;
    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: format!("```vigil\n{text}\n```"),
        }),
        range: Some(server.range(&at.snapshot, span)),
    })
}

pub fn definition(server: &mut Server, p: GotoDefinitionParams) -> Option<GotoDefinitionResponse> {
    let q = p.text_document_position_params;
    let at = server.at(&q.text_document.uri, q.position)?;
    let span = ide::definition(at.snapshot.analysis.as_ref()?, at.file, at.offset)?;
    Some(GotoDefinitionResponse::Scalar(
        server.location(&at.snapshot, span)?,
    ))
}

pub fn references(server: &mut Server, p: ReferenceParams) -> Option<Vec<Location>> {
    let q = p.text_document_position;
    let at = server.at(&q.text_document.uri, q.position)?;
    let spans = ide::references(at.snapshot.analysis.as_ref()?, at.file, at.offset);
    Some(server.locations(&at.snapshot, spans))
}

pub fn highlight(
    server: &mut Server,
    p: DocumentHighlightParams,
) -> Option<Vec<DocumentHighlight>> {
    let q = p.text_document_position_params;
    let at = server.at(&q.text_document.uri, q.position)?;
    let analysis = at.snapshot.analysis.as_ref()?;
    let spans = ide::local_references(analysis, at.file, at.offset)
        .unwrap_or_else(|| ide::references(analysis, at.file, at.offset));
    Some(
        spans
            .into_iter()
            .filter(|s| s.file == at.file)
            .map(|s| DocumentHighlight {
                range: server.range(&at.snapshot, s),
                kind: None,
            })
            .collect(),
    )
}

fn symbol_kind(kind: MemberKind) -> SymbolKind {
    match kind {
        MemberKind::Field => SymbolKind::FIELD,
        MemberKind::Method => SymbolKind::METHOD,
        MemberKind::Variant => SymbolKind::ENUM_MEMBER,
        MemberKind::Function => SymbolKind::FUNCTION,
        MemberKind::Struct => SymbolKind::STRUCT,
        MemberKind::Enum => SymbolKind::ENUM,
        MemberKind::Constant => SymbolKind::CONSTANT,
        MemberKind::Map => SymbolKind::VARIABLE,
        MemberKind::Module => SymbolKind::MODULE,
    }
}

pub fn symbols(server: &mut Server, p: DocumentSymbolParams) -> Option<DocumentSymbolResponse> {
    let (path, _) = document_path(p.text_document.uri.as_str());
    // the outline may come from the last analysis that worked: a stale
    // outline is better than none while typing
    let snapshot = server
        .world
        .snapshot(&path)
        .filter(|s| s.analysis.is_some())
        .or_else(|| server.world.last_good(&path))?;
    let file = snapshot.file(&path)?;
    let analysis = snapshot.analysis.as_ref()?;
    #[allow(deprecated)]
    fn convert(server: &Server, snapshot: &Snapshot, symbol: ide::Symbol) -> DocumentSymbol {
        let range = server.range(snapshot, symbol.span);
        DocumentSymbol {
            name: symbol.name,
            detail: (!symbol.detail.is_empty()).then_some(symbol.detail),
            kind: symbol_kind(symbol.kind),
            tags: None,
            deprecated: None,
            range,
            selection_range: range,
            children: Some(
                symbol
                    .children
                    .into_iter()
                    .map(|c| convert(server, snapshot, c))
                    .collect(),
            ),
        }
    }
    Some(DocumentSymbolResponse::Nested(
        ide::symbols(analysis, file)
            .into_iter()
            .map(|s| convert(server, &snapshot, s))
            .collect(),
    ))
}

pub fn semantic_tokens(
    server: &mut Server,
    p: SemanticTokensParams,
) -> Option<SemanticTokensResult> {
    let (path, _) = document_path(p.text_document.uri.as_str());
    let snapshot = server.world.snapshot(&path)?;
    let file = snapshot.file(&path)?;
    let analysis = snapshot.analysis.as_ref()?;
    let index = LineIndex::new(snapshot.text(file), server.encoding);
    let mut data = Vec::new();
    let (mut line, mut column) = (0, 0);
    for (span, kind) in ide::tokens(analysis, file) {
        let start = index.position(span.range().start);
        let end = index.position(span.range().end);
        // a token is on one line
        if start.line != end.line || end.character <= start.character {
            continue;
        }
        let (token_type, modifiers) = token_type(kind);
        let delta_line = start.line - line;
        let delta_start = if delta_line == 0 {
            start.character - column
        } else {
            start.character
        };
        data.push(SemanticToken {
            delta_line,
            delta_start,
            length: end.character - start.character,
            token_type,
            token_modifiers_bitset: modifiers,
        });
        (line, column) = (start.line, start.character);
    }
    Some(SemanticTokensResult::Tokens(SemanticTokens {
        result_id: None,
        data,
    }))
}

pub fn inlay_hints(server: &mut Server, p: InlayHintParams) -> Option<Vec<InlayHint>> {
    let (path, _) = document_path(p.text_document.uri.as_str());
    let snapshot = server.world.snapshot(&path)?;
    let file = snapshot.file(&path)?;
    let analysis = snapshot.analysis.as_ref()?;
    let text = snapshot.text(file);
    let index = LineIndex::new(text, server.encoding);
    let (from, to) = (index.offset(p.range.start), index.offset(p.range.end));
    let mut hints = Vec::new();
    for (span, ty) in ide::type_hints(analysis, file) {
        let range = span.range();
        if range.end < from || range.start > to {
            continue;
        }
        // only a name written in the text, and not one with a written type
        let written = text.get(range.clone()).unwrap_or("");
        if written.is_empty() || !written.bytes().all(is_ident) {
            continue;
        }
        let after = text[range.end..].trim_start_matches([' ', '\t']);
        if after.starts_with(':') {
            continue;
        }
        hints.push(InlayHint {
            position: index.position(range.end),
            label: InlayHintLabel::String(format!(": {ty}")),
            kind: Some(InlayHintKind::TYPE),
            text_edits: None,
            tooltip: None,
            padding_left: None,
            padding_right: None,
            data: None,
        });
    }
    Some(hints)
}

// ---------------------------------------------------------------------------
// editing

pub fn formatting(server: &mut Server, p: DocumentFormattingParams) -> Option<Vec<TextEdit>> {
    let (_, text) = server.text(&p.text_document.uri)?;
    let formatted = vigil_syntax::fmt::format(&text).ok()?;
    if formatted == text {
        return Some(Vec::new());
    }
    let index = LineIndex::new(&text, server.encoding);
    Some(vec![TextEdit {
        range: index.range(0..text.len()),
        new_text: formatted,
    }])
}

fn completion_kind(kind: &Kind) -> CompletionItemKind {
    match kind {
        Kind::Local => CompletionItemKind::VARIABLE,
        Kind::Function => CompletionItemKind::FUNCTION,
        Kind::Struct => CompletionItemKind::STRUCT,
        Kind::Enum => CompletionItemKind::ENUM,
        Kind::Constant => CompletionItemKind::CONSTANT,
        Kind::Map => CompletionItemKind::VARIABLE,
        Kind::Module => CompletionItemKind::MODULE,
        Kind::Other => CompletionItemKind::TEXT,
    }
}

fn member_kind(kind: MemberKind) -> CompletionItemKind {
    match kind {
        MemberKind::Field => CompletionItemKind::FIELD,
        MemberKind::Method => CompletionItemKind::METHOD,
        MemberKind::Variant => CompletionItemKind::ENUM_MEMBER,
        MemberKind::Function => CompletionItemKind::FUNCTION,
        MemberKind::Struct => CompletionItemKind::STRUCT,
        MemberKind::Enum => CompletionItemKind::ENUM,
        MemberKind::Constant => CompletionItemKind::CONSTANT,
        MemberKind::Map => CompletionItemKind::VARIABLE,
        MemberKind::Module => CompletionItemKind::MODULE,
    }
}

/// is `offset` inside a comment of its line? A `#` inside a string does not
/// count
fn in_comment(text: &str, offset: usize) -> bool {
    let line_start = text[..offset].rfind('\n').map_or(0, |i| i + 1);
    let mut quote: Option<char> = None;
    let mut escaped = false;
    for c in text[line_start..offset].chars() {
        match quote {
            Some(q) => {
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == q {
                    quote = None;
                }
            }
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '#' => return true,
            None => {}
        }
    }
    false
}

pub fn completion(server: &mut Server, p: CompletionParams) -> Option<CompletionResponse> {
    let q = p.text_document_position;
    let (path, text) = server.text(&q.text_document.uri)?;
    let offset = LineIndex::new(&text, server.encoding).offset(q.position);
    if in_comment(&text, offset) {
        return None;
    }
    let bytes = text.as_bytes();
    let mut start = offset;
    while start > 0 && is_ident(bytes[start - 1]) {
        start -= 1;
    }
    let before = start.checked_sub(1).map(|i| bytes[i]);

    let items: Vec<CompletionItem> = match before {
        Some(b'@') => vigil_sema::program::USER_DECORATORS
            .iter()
            .flat_map(|(what, names)| {
                names.iter().map(move |n| CompletionItem {
                    label: (*n).to_string(),
                    kind: Some(CompletionItemKind::KEYWORD),
                    detail: Some(format!("decorator ({what})")),
                    ..Default::default()
                })
            })
            .collect(),
        Some(b'.') => {
            let at = server.analysis_near(&path, &text, offset, start - 1)?;
            ide::members_at(at.snapshot.analysis.as_ref()?, at.file, at.offset)
                .into_iter()
                .filter(|m| m.name != PLACEHOLDER)
                .map(|m| CompletionItem {
                    label: m.name,
                    kind: Some(member_kind(m.kind)),
                    detail: (!m.detail.is_empty()).then_some(m.detail),
                    ..Default::default()
                })
                .collect()
        }
        _ => {
            let mut items: Vec<CompletionItem> = Vec::new();
            if let Some(at) = server.analysis_near(&path, &text, offset, start) {
                let analysis = at.snapshot.analysis.as_ref()?;
                items.extend(
                    ide::names_at(analysis, at.file, at.offset)
                        .into_iter()
                        .filter(|(name, _)| name != PLACEHOLDER)
                        .map(|(name, kind)| CompletionItem {
                            kind: Some(completion_kind(&kind)),
                            label: name,
                            ..Default::default()
                        }),
                );
            }
            items.extend(
                vigil_syntax::SyntaxKind::keywords().map(|k| CompletionItem {
                    label: k.to_string(),
                    kind: Some(CompletionItemKind::KEYWORD),
                    ..Default::default()
                }),
            );
            items
        }
    };
    Some(CompletionResponse::Array(items))
}

/// the `(` of the call around `offset`, and the number of commas between
/// it and `offset` at its depth (the index of the current argument)
fn open_call(text: &str, offset: usize) -> Option<(usize, u32)> {
    let mut depth = 0u32;
    let mut commas = 0;
    for (i, b) in text.as_bytes()[..offset].iter().enumerate().rev() {
        match b {
            b')' | b']' => depth += 1,
            b'[' if depth > 0 => depth -= 1,
            b'(' if depth > 0 => depth -= 1,
            b'(' => return Some((i, commas)),
            b'[' => return None,
            b',' if depth == 0 => commas += 1,
            // a call does not cross a `:` that ends a line (a block)
            b'\n' if depth == 0 && text[..i].trim_end().ends_with(':') => return None,
            _ => {}
        }
    }
    None
}

pub fn signature_help(server: &mut Server, p: SignatureHelpParams) -> Option<SignatureHelp> {
    let q = p.text_document_position_params;
    let (path, text) = server.text(&q.text_document.uri)?;
    let offset = LineIndex::new(&text, server.encoding).offset(q.position);
    let (paren, active) = open_call(&text, offset)?;
    let at = server.analysis_near(&path, &text, offset, paren)?;
    let (label, params) = ide::call_signature(at.snapshot.analysis.as_ref()?, at.file, at.offset)?;
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label,
            documentation: None,
            parameters: Some(
                params
                    .into_iter()
                    .map(|p| ParameterInformation {
                        label: ParameterLabel::Simple(p),
                        documentation: None,
                    })
                    .collect(),
            ),
            active_parameter: Some(active),
        }],
        active_signature: Some(0),
        active_parameter: Some(active),
    })
}

pub fn prepare_rename(
    server: &mut Server,
    p: TextDocumentPositionParams,
) -> Option<PrepareRenameResponse> {
    let at = server.at(&p.text_document.uri, p.position)?;
    ide::local_references(at.snapshot.analysis.as_ref()?, at.file, at.offset)?;
    let word = word_at(at.snapshot.text(at.file), at.offset)?;
    let span = Span::new(at.file, word);
    Some(PrepareRenameResponse::Range(
        server.range(&at.snapshot, span),
    ))
}

pub fn rename(server: &mut Server, p: RenameParams) -> Option<WorkspaceEdit> {
    let q = p.text_document_position;
    let name = p.new_name;
    let valid = name
        .bytes()
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && name.bytes().all(is_ident)
        && !vigil_syntax::SyntaxKind::keywords().any(|k| k == name);
    if !valid {
        return None;
    }
    let at = server.at(&q.text_document.uri, q.position)?;
    let spans = ide::local_references(at.snapshot.analysis.as_ref()?, at.file, at.offset)?;
    let edits = spans
        .into_iter()
        .map(|span| TextEdit {
            range: server.range(&at.snapshot, span),
            new_text: name.clone(),
        })
        .collect();
    let uri = Uri::from_str(q.text_document.uri.as_str()).ok()?;
    Some(WorkspaceEdit {
        changes: Some(HashMap::from([(uri, edits)])),
        ..Default::default()
    })
}

// ---------------------------------------------------------------------------
// measures of programs and the LLVM IR

/// two lenses above each program of a document: its measures after a build
/// (or a command to build), and a command to open the LLVM IR
pub fn code_lens(server: &mut Server, p: CodeLensParams) -> Option<Vec<CodeLens>> {
    let uri = p.text_document.uri;
    let (path, _) = document_path(uri.as_str());
    let snapshot = server.world.snapshot(&path)?;
    let file = snapshot.file(&path)?;
    let analysis = snapshot.analysis.as_ref()?;
    let key = server.world.keys.get(&path)?.clone();
    let argument = serde_json::Value::String(uri.as_str().to_string());
    let lens = |server: &Server, span: Span, title: String, command: &str| CodeLens {
        range: server.range(&snapshot, span),
        command: Some(Command {
            title,
            command: command.into(),
            arguments: Some(vec![argument.clone()]),
        }),
        data: None,
    };
    let mut lenses = Vec::new();
    let build = server.builds.get(&key);
    if let Some(build) = build
        && !build.stats.is_empty()
    {
        for stats in build.stats.iter().filter(|s| s.program.span.file == file) {
            let title = crate::measure::title(stats, &build.limits);
            lenses.push(lens(server, stats.program.span, title, "vigil.showIr"));
            lenses.push(lens(
                server,
                stats.program.span,
                "LLVM IR".into(),
                "vigil.showIr",
            ));
        }
        return Some(lenses);
    }
    // not built yet, or the build failed (its errors are diagnostics)
    let failed = build.is_some();
    let missing = server.clang_missing();
    for (function, info) in analysis.programs.iter() {
        let name = &analysis.package.fns[function].name;
        if name.span.file != file {
            continue;
        }
        let title = match &missing {
            None if failed => format!("@{}: the build failed (see the errors)", info.kind.name()),
            None => format!("@{}: measure (builds with clang)", info.kind.name()),
            Some(_) => format!("@{}: install clang 15+ to measure", info.kind.name()),
        };
        lenses.push(lens(server, name.span, title, "vigil.build"));
        lenses.push(lens(server, name.span, "LLVM IR".into(), "vigil.showIr"));
    }
    Some(lenses)
}

/// the commands of the server: `vigil.build` and `vigil.showIr`, with the
/// URI of a document
pub fn execute_command(server: &mut Server, p: ExecuteCommandParams) -> Option<serde_json::Value> {
    let uri = p.arguments.first()?.as_str()?.to_string();
    let (path, _) = document_path(&uri);
    let key = server.world.keys.get(&path)?.clone();
    match p.command.as_str() {
        "vigil.build" => {
            if let Some(reason) = server.clang_missing() {
                server.show_message(
                    MessageType::WARNING,
                    format!(
                        "Vigil needs clang 15 or newer to build and measure programs: {reason}"
                    ),
                );
                return None;
            }
            server.build(&key);
            server.publish(&key, &path);
            None
        }
        "vigil.showIr" => {
            let snapshot = server.world.snapshots.get(&key)?.clone();
            let ir = match server.builds.get(&key) {
                Some(build) if !build.ir.is_empty() => build.ir.clone(),
                _ => crate::measure::ir_without_clang(&snapshot)?,
            };
            let name = snapshot
                .project
                .as_ref()
                .map_or_else(|| "main".to_string(), |p| p.name.clone());
            let dir = server.cache.as_ref()?.join("ir");
            std::fs::create_dir_all(&dir).ok()?;
            let file = dir.join(format!("{name}.ll"));
            std::fs::write(&file, ir).ok()?;
            let target = crate::uri::from_path(&file);
            if server.show_document {
                server.request_client(
                    "window/showDocument",
                    serde_json::json!({ "uri": target, "takeFocus": true }),
                );
            }
            Some(serde_json::json!({ "uri": target }))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offsets_move_across_an_edit() {
        let old = "abc\ndef\nghi";
        let new = "abc\ndXXef\nghi";
        // before the edit, inside it, after it
        assert_eq!(moved_offset(old, new, 2), 2);
        assert_eq!(moved_offset(old, new, 6), 5);
        assert_eq!(moved_offset(old, new, new.len()), old.len());
        assert_eq!(
            moved_offset(old, new, new.find("ghi").unwrap()),
            old.find("ghi").unwrap()
        );
    }

    #[test]
    fn calls_and_comments() {
        let text = "x = f(a, g(b, c), d";
        assert_eq!(open_call(text, text.len()), Some((5, 2)));
        assert_eq!(open_call("y = 1", 5), None);
        assert!(in_comment("x = 1  # a comment", 15));
        assert!(!in_comment("s = \"# not\"", 9));
        assert_eq!(word_at("let abc = 1", 5), Some(4..7));
    }
}
