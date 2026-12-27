//! Source files, spans and diagnostics, shared by every phase of the compiler.

pub mod codes;
mod diagnostic;
mod render;
mod source;

pub use diagnostic::{Diagnostic, Diagnostics, Label, Severity};
pub use render::Renderer;

pub const ISSUES: &str = "https://github.com/vigil-lang/vigil/issues";

pub use source::{FileId, SourceFile, SourceMap, Span};

pub fn plural<N: std::fmt::Display + PartialEq + From<u8>>(n: N, noun: &str) -> String {
    if n == N::from(1) {
        format!("{n} {noun}")
    } else {
        format!("{n} {noun}s")
    }
}

#[cfg(test)]
mod tests {
    use super::plural;

    #[test]
    fn plural_agrees_with_the_number() {
        assert_eq!(plural(1usize, "value"), "1 value");
        assert_eq!(plural(0u32, "value"), "0 values");
        assert_eq!(plural(2u64, "target"), "2 targets");
    }
}
