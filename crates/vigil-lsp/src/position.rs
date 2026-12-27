//! this module converts between the byte offsets of the compiler and the
//! positions of the protocol: a line and a column counted in the units of
//! the negotiated encoding (UTF-16 by default, as the protocol requires;
//! UTF-8 or UTF-32 when the client offers them).

use lsp_types::{Position, PositionEncodingKind, Range};

/// how columns are counted
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Utf8,
    Utf16,
    Utf32,
}

impl Encoding {
    /// the encoding to use, from the ones the client offers: UTF-8 if
    /// offered (no conversion), else UTF-16, which every client supports
    pub fn negotiate(offered: Option<&[PositionEncodingKind]>) -> Encoding {
        let offered = offered.unwrap_or_default();
        if offered.contains(&PositionEncodingKind::UTF8) {
            Encoding::Utf8
        } else if offered.contains(&PositionEncodingKind::UTF32) {
            Encoding::Utf32
        } else {
            Encoding::Utf16
        }
    }

    pub fn kind(self) -> PositionEncodingKind {
        match self {
            Encoding::Utf8 => PositionEncodingKind::UTF8,
            Encoding::Utf16 => PositionEncodingKind::UTF16,
            Encoding::Utf32 => PositionEncodingKind::UTF32,
        }
    }

    fn units(self, c: char) -> usize {
        match self {
            Encoding::Utf8 => c.len_utf8(),
            Encoding::Utf16 => c.len_utf16(),
            Encoding::Utf32 => 1,
        }
    }
}

/// the starts of the lines of a text, to convert offsets and positions
pub struct LineIndex<'a> {
    text: &'a str,
    /// the byte offset where each line starts; the first is 0
    starts: Vec<usize>,
    encoding: Encoding,
}

impl<'a> LineIndex<'a> {
    pub fn new(text: &'a str, encoding: Encoding) -> Self {
        let mut starts = vec![0];
        starts.extend(text.match_indices('\n').map(|(i, _)| i + 1));
        LineIndex {
            text,
            starts,
            encoding,
        }
    }

    /// the position of a byte offset. An offset past the end is the end, and
    /// one inside a character is the start of that character
    pub fn position(&self, offset: usize) -> Position {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = self.starts.partition_point(|&s| s <= offset) - 1;
        let start = self.starts[line];
        let column: usize = self.text[start..offset]
            .chars()
            .map(|c| self.encoding.units(c))
            .sum();
        Position::new(line as u32, column as u32)
    }

    /// the byte offset of a position. A line past the end is the end of the
    /// text, and a column past the end of its line is the end of the line
    /// (before its `\r\n` or `\n`)
    pub fn offset(&self, position: Position) -> usize {
        let line = position.line as usize;
        if line >= self.starts.len() {
            return self.text.len();
        }
        let start = self.starts[line];
        let end = self
            .starts
            .get(line + 1)
            .map_or(self.text.len(), |&next| next - 1);
        let line_text = self.text[start..end].trim_end_matches('\r');
        let mut units = 0;
        for (i, c) in line_text.char_indices() {
            if units >= position.character as usize {
                return start + i;
            }
            units += self.encoding.units(c);
        }
        start + line_text.len()
    }

    pub fn range(&self, range: std::ops::Range<usize>) -> Range {
        Range::new(self.position(range.start), self.position(range.end))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ascii_round_trip() {
        let text = "def f():\n    return 1\n";
        let index = LineIndex::new(text, Encoding::Utf16);
        assert_eq!(index.position(0), Position::new(0, 0));
        assert_eq!(index.position(9), Position::new(1, 0));
        assert_eq!(index.position(13), Position::new(1, 4));
        for offset in 0..=text.len() {
            assert_eq!(index.offset(index.position(offset)), offset);
        }
    }

    #[test]
    fn columns_by_encoding() {
        // `é` is 2 bytes and 1 UTF-16 unit; `🦀` is 4 bytes, 2 UTF-16
        // units and 1 character
        let text = "x = \"é🦀\" # ok\n";
        let after_crab = text.find("\" #").unwrap();
        let utf16 = LineIndex::new(text, Encoding::Utf16);
        let utf8 = LineIndex::new(text, Encoding::Utf8);
        let utf32 = LineIndex::new(text, Encoding::Utf32);
        assert_eq!(utf16.position(after_crab), Position::new(0, 8));
        assert_eq!(utf8.position(after_crab), Position::new(0, 11));
        assert_eq!(utf32.position(after_crab), Position::new(0, 7));
        for index in [&utf16, &utf8, &utf32] {
            assert_eq!(index.offset(index.position(after_crab)), after_crab);
        }
    }

    #[test]
    fn clamps_out_of_range() {
        let text = "ab\r\ncd";
        let index = LineIndex::new(text, Encoding::Utf16);
        // a column past the end of the line stops before `\r\n`
        assert_eq!(index.offset(Position::new(0, 99)), 2);
        assert_eq!(index.offset(Position::new(1, 1)), 5);
        assert_eq!(index.offset(Position::new(7, 0)), text.len());
        assert_eq!(index.position(999), Position::new(1, 2));
        // inside a character: the start of the character
        let text = "é";
        let index = LineIndex::new(text, Encoding::Utf16);
        assert_eq!(index.position(1), Position::new(0, 0));
    }

    #[test]
    fn negotiation() {
        use PositionEncodingKind as K;
        assert_eq!(Encoding::negotiate(None), Encoding::Utf16);
        assert_eq!(
            Encoding::negotiate(Some(&[K::UTF16, K::UTF8])),
            Encoding::Utf8
        );
        assert_eq!(Encoding::negotiate(Some(&[K::UTF32])), Encoding::Utf32);
    }
}
