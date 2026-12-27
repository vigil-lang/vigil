//! The lexer, the parser and the syntax trees of Vigil.

pub mod ast;
pub mod fmt;
mod lexer;
mod parser;
mod pretty;
mod syntax_kind;

use std::fmt::Write;

use rowan::{GreenNode, NodeOrToken, TextRange};
use vigil_diagnostics::{Diagnostic, FileId, Span};

pub use ast::AstNode;
pub use pretty::pretty;
pub use syntax_kind::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken, VigilLanguage};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxError {
    pub code: &'static str,

    pub message: String,

    pub label: String,

    pub range: TextRange,

    pub secondary: Option<(TextRange, String)>,

    pub help: Option<String>,
}

impl SyntaxError {
    pub(crate) fn new(
        code: &'static str,
        message: impl Into<String>,
        label: impl Into<String>,
        range: TextRange,
    ) -> Self {
        SyntaxError {
            code,
            message: message.into(),
            label: label.into(),
            range,
            secondary: None,
            help: None,
        }
    }

    pub(crate) fn with_help(mut self, help: impl Into<String>) -> Self {
        self.help = Some(help.into());
        self
    }

    pub fn to_diagnostic(&self, file: FileId) -> Diagnostic {
        let span = |range: TextRange| {
            Span::new(file, usize::from(range.start())..usize::from(range.end()))
        };
        let mut diag = Diagnostic::error(&self.message)
            .with_code(self.code)
            .with_primary(span(self.range), &self.label);
        if let Some((range, label)) = &self.secondary {
            diag = diag.with_secondary(span(*range), label);
        }
        if let Some(help) = &self.help {
            diag = diag.with_help(help);
        }
        diag
    }
}

#[derive(Clone, Debug)]
pub struct Parse {
    green: GreenNode,
    errors: Vec<SyntaxError>,
}

pub fn parse(text: &str) -> Parse {
    parse_with(text, parser::parse)
}

pub fn parse_expr(text: &str) -> Parse {
    let mut parse = parse_with(text, parser::parse_expression);

    for error in &mut parse.errors {
        error.secondary = None;
    }
    parse
}

fn parse_with(
    text: &str,
    run: fn(&str, &[lexer::Token]) -> (GreenNode, Vec<SyntaxError>),
) -> Parse {
    let (tokens, mut errors) = lexer::tokenize(text);
    let (green, parse_errors) = run(text, &tokens);

    let lexed: Vec<_> = errors.iter().map(|e| e.range).collect();
    errors.extend(parse_errors.into_iter().filter(|e| {
        let at = e.range.start();
        !lexed.iter().any(|l| l.start() <= at && at <= l.end())
    }));

    errors.sort_by_key(|e| e.range.start());
    Parse { green, errors }
}

impl Parse {
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    pub fn tree(&self) -> ast::SourceFile {
        ast::SourceFile::cast(self.syntax()).expect("the root is a source file")
    }

    pub fn expr(&self) -> Option<ast::Expr> {
        self.syntax().children().find_map(ast::Expr::cast)
    }

    pub fn errors(&self) -> &[SyntaxError] {
        &self.errors
    }

    pub fn debug_tree(&self, trivia: bool) -> String {
        let mut out = String::new();
        let mut depth = 0;
        for event in self.syntax().preorder_with_tokens() {
            match event {
                rowan::WalkEvent::Enter(element) => {
                    match &element {
                        NodeOrToken::Node(node) => {
                            let _ = writeln!(
                                out,
                                "{:indent$}{:?}@{:?}",
                                "",
                                node.kind(),
                                node.text_range(),
                                indent = depth * 2
                            );
                        }
                        NodeOrToken::Token(token) if trivia || !token.kind().is_trivia() => {
                            let _ = writeln!(
                                out,
                                "{:indent$}{:?}@{:?} {:?}",
                                "",
                                token.kind(),
                                token.text_range(),
                                token.text(),
                                indent = depth * 2
                            );
                        }
                        NodeOrToken::Token(_) => {}
                    }
                    depth += 1;
                }
                rowan::WalkEvent::Leave(_) => depth -= 1,
            }
        }
        out
    }
}
