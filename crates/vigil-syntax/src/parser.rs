//! An event-based recursive-descent parser.

mod grammar;

use std::cell::Cell;

use rowan::{GreenNode, GreenNodeBuilder, TextRange, TextSize};
use vigil_diagnostics::codes;

use crate::SyntaxError;
use crate::lexer::Token;
use crate::syntax_kind::SyntaxKind::{self, *};

pub(crate) fn parse(text: &str, tokens: &[Token]) -> (GreenNode, Vec<SyntaxError>) {
    run(text, tokens, grammar::source_file)
}

pub(crate) fn parse_expression(text: &str, tokens: &[Token]) -> (GreenNode, Vec<SyntaxError>) {
    run(text, tokens, grammar::expression_root)
}

fn run(text: &str, tokens: &[Token], root: fn(&mut Parser)) -> (GreenNode, Vec<SyntaxError>) {
    let mut parser = Parser::new(text, tokens);
    root(&mut parser);
    let green = build_tree(text, tokens, parser.events);
    (green, parser.errors)
}

enum Event {
    Open { kind: SyntaxKind },

    Close,

    Advance { remap: Option<SyntaxKind> },
}

pub(crate) struct MarkOpened {
    index: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct MarkClosed {
    index: usize,
}

pub(crate) struct Parser<'t> {
    text: &'t str,
    tokens: &'t [Token],

    significant: Vec<usize>,

    pos: usize,

    fuel: Cell<u32>,
    events: Vec<Event>,
    errors: Vec<SyntaxError>,
}

const FUEL: u32 = 256;

impl<'t> Parser<'t> {
    fn new(text: &'t str, tokens: &'t [Token]) -> Self {
        let significant = tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| !t.kind.is_trivia())
            .map(|(i, _)| i)
            .collect();
        Parser {
            text,
            tokens,
            significant,
            pos: 0,
            fuel: Cell::new(FUEL),
            events: Vec::new(),
            errors: Vec::new(),
        }
    }

    pub(crate) fn open(&mut self) -> MarkOpened {
        let mark = MarkOpened {
            index: self.events.len(),
        };
        self.events.push(Event::Open { kind: ERROR });
        mark
    }

    pub(crate) fn open_before(&mut self, m: MarkClosed) -> MarkOpened {
        self.events.insert(m.index, Event::Open { kind: ERROR });
        MarkOpened { index: m.index }
    }

    pub(crate) fn close(&mut self, m: MarkOpened, kind: SyntaxKind) -> MarkClosed {
        self.events[m.index] = Event::Open { kind };
        self.events.push(Event::Close);
        MarkClosed { index: m.index }
    }

    pub(crate) fn advance(&mut self) {
        self.advance_as(None);
    }

    pub(crate) fn advance_remap(&mut self, kind: SyntaxKind) {
        self.advance_as(Some(kind));
    }

    fn advance_as(&mut self, remap: Option<SyntaxKind>) {
        assert!(!self.eof(), "advance past the end of the input");
        self.fuel.set(FUEL);
        self.events.push(Event::Advance { remap });
        self.pos += 1;
    }

    pub(crate) fn eof(&self) -> bool {
        self.pos == self.significant.len()
    }

    pub(crate) fn nth(&self, n: usize) -> SyntaxKind {
        let fuel = self.fuel.get();
        assert!(fuel > 0, "parser is stuck at token {}", self.pos);
        self.fuel.set(fuel - 1);
        self.significant
            .get(self.pos + n)
            .map_or(EOF, |&i| self.tokens[i].kind)
    }

    pub(crate) fn peek(&self, n: usize) -> SyntaxKind {
        self.significant
            .get(self.pos + n)
            .map_or(EOF, |&i| self.tokens[i].kind)
    }

    pub(crate) fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    pub(crate) fn at(&self, kind: SyntaxKind) -> bool {
        self.nth(0) == kind
    }

    pub(crate) fn at_contextual(&self, word: &str) -> bool {
        self.at(IDENT) && self.nth_text(0) == word
    }

    pub(crate) fn nth_text(&self, n: usize) -> &'t str {
        self.significant
            .get(self.pos + n)
            .map_or("", |&i| &self.text[self.tokens[i].range])
    }

    pub(crate) fn eat(&mut self, kind: SyntaxKind) -> bool {
        if self.at(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    pub(crate) fn expect(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            return true;
        }
        self.error_expected(&kind.describe());
        false
    }

    pub(crate) fn error_expected(&mut self, what: &str) -> bool {
        self.error_expected_labeled(what, format!("expected {what}"))
    }

    pub(crate) fn error_expected_labeled(&mut self, what: &str, label: impl Into<String>) -> bool {
        let found = self.describe_current();
        self.error_labeled(format!("expected {what}, found {found}"), label.into())
    }

    pub(crate) fn error(&mut self, message: impl Into<String>) -> bool {
        let message = message.into();
        self.error_labeled(message.clone(), message)
    }

    fn error_labeled(&mut self, message: String, label: String) -> bool {
        let range = self.current_range();
        self.error_at(range, message, label)
    }

    pub(crate) fn error_at(&mut self, range: TextRange, message: String, label: String) -> bool {
        if self
            .errors
            .last()
            .is_some_and(|e| e.range.start() == range.start())
        {
            return false;
        }
        self.errors
            .push(SyntaxError::new(codes::SYNTAX_ERROR, message, label, range));
        true
    }

    pub(crate) fn help(&mut self, help: impl Into<String>) {
        if let Some(error) = self.errors.last_mut() {
            error.help = Some(help.into());
        }
    }

    pub(crate) fn secondary(&mut self, range: TextRange, label: impl Into<String>) {
        if let Some(error) = self.errors.last_mut() {
            error.secondary = Some((range, label.into()));
        }
    }

    pub(crate) fn advance_with_error(&mut self, message: impl Into<String>) {
        let m = self.open();
        self.error(message);
        self.advance();
        self.close(m, ERROR);
    }

    pub(crate) fn error_count(&self) -> usize {
        self.errors.len()
    }

    pub(crate) fn newline_since(&self, from: TextSize) -> bool {
        let to = self.current_range().start().max(from);
        self.text[TextRange::new(from, to)].contains('\n')
    }

    pub(crate) fn line_break_before(&self, n: usize) -> bool {
        let range = |n: usize| {
            self.significant
                .get(self.pos + n)
                .map(|&i| self.tokens[i].range)
        };
        match (n.checked_sub(1).and_then(range), range(n)) {
            (Some(prev), Some(next)) if prev.end() <= next.start() => {
                self.text[TextRange::new(prev.end(), next.start())].contains('\n')
            }
            _ => false,
        }
    }

    pub(crate) fn indentation_range(&self) -> TextRange {
        let at = match self.significant.get(self.pos) {
            Some(&i) => self.tokens[i].range.start(),
            None => TextSize::of(self.text),
        };
        let line_start = self.text[..usize::from(at)]
            .rfind('\n')
            .map_or(0, |n| n + 1);
        TextRange::new(TextSize::try_from(line_start).unwrap_or(at), at)
    }

    pub(crate) fn prev_range(&self) -> TextRange {
        self.pos
            .checked_sub(1)
            .and_then(|p| self.significant.get(p))
            .map_or(TextRange::empty(TextSize::from(0)), |&i| {
                self.tokens[i].range
            })
    }

    pub(crate) fn current_range(&self) -> TextRange {
        match self.significant.get(self.pos) {
            Some(&i) if !self.tokens[i].range.is_empty() => self.tokens[i].range,
            _ => {
                let end = self
                    .pos
                    .checked_sub(1)
                    .and_then(|p| self.significant.get(p))
                    .map_or(TextSize::from(0), |&i| self.tokens[i].range.end());
                TextRange::empty(end)
            }
        }
    }

    fn describe_current(&self) -> String {
        match self.current() {
            kind @ (NEWLINE | INDENT | DEDENT | EOF) => {
                if kind == NEWLINE && self.nth_text(0).is_empty() {
                    EOF.describe()
                } else {
                    kind.describe()
                }
            }
            IDENT => format!("`{}`", self.nth_text(0)),
            kind if kind.is_keyword() || kind.text().is_some() => kind.describe(),
            _ => format!("`{}`", self.nth_text(0).escape_debug()),
        }
    }
}

fn build_tree(text: &str, tokens: &[Token], events: Vec<Event>) -> GreenNode {
    let mut builder = GreenNodeBuilder::new();
    let mut next = 0;
    let mut depth = 0usize;
    let token = |builder: &mut GreenNodeBuilder, kind: SyntaxKind, t: &Token| {
        builder.token(kind.into(), &text[t.range]);
    };
    let flush_trivia = |builder: &mut GreenNodeBuilder, next: &mut usize| {
        while let Some(t) = tokens.get(*next).filter(|t| t.kind.is_trivia()) {
            token(builder, t.kind, t);
            *next += 1;
        }
    };

    for event in events {
        match event {
            Event::Open { kind } => {
                if depth > 0 {
                    flush_trivia(&mut builder, &mut next);
                }
                builder.start_node(kind.into());
                depth += 1;
            }
            Event::Close => {
                if depth == 1 {
                    for t in &tokens[next..] {
                        token(&mut builder, t.kind, t);
                    }
                    next = tokens.len();
                }
                builder.finish_node();
                depth -= 1;
            }
            Event::Advance { remap } => {
                flush_trivia(&mut builder, &mut next);
                let t = &tokens[next];
                token(&mut builder, remap.unwrap_or(t.kind), t);
                next += 1;
            }
        }
    }
    assert_eq!(depth, 0, "unbalanced parser events");
    builder.finish()
}
