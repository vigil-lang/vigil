//! this module converts between `file:` URIs and paths. The protocol names
//! documents by URI; the compiler reads files by path.

use std::path::{Path, PathBuf};

/// the path of a `file:` URI, `None` for another scheme (`untitled:`) or a
/// malformed URI
pub fn to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    // `file:///home/x` has an empty authority; `file://localhost/home/x`
    // names this machine
    let rest = rest.strip_prefix("localhost").unwrap_or(rest);
    if !rest.starts_with('/') {
        return None;
    }
    let decoded = decode(rest)?;
    if cfg!(windows) {
        // `/C:/x` is `C:/x`
        let trimmed = decoded.strip_prefix('/').unwrap_or(&decoded);
        Some(PathBuf::from(trimmed.replace('/', "\\")))
    } else {
        Some(PathBuf::from(decoded))
    }
}

/// the `file:` URI of an absolute path
pub fn from_path(path: &Path) -> String {
    let text = path.to_string_lossy().replace('\\', "/");
    let mut uri = String::from("file://");
    if !text.starts_with('/') {
        uri.push('/');
    }
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte) {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}

fn decode(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hex = text.get(i + 1..i + 3)?;
            out.push(u8::from_str_radix(hex, 16).ok()?);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

#[cfg(all(test, not(windows)))]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        for path in ["/home/a/b.vg", "/tmp/com espaço/ação #1.vg", "/x/100%.vg"] {
            let uri = from_path(Path::new(path));
            assert_eq!(to_path(&uri).as_deref(), Some(Path::new(path)), "{uri}");
        }
        assert_eq!(from_path(Path::new("/tmp/a b.vg")), "file:///tmp/a%20b.vg");
    }

    #[test]
    fn other_forms() {
        assert_eq!(
            to_path("file://localhost/etc/x.vg").as_deref(),
            Some(Path::new("/etc/x.vg"))
        );
        // VS Code encodes `:` and others that need no encoding
        assert_eq!(
            to_path("file:///tmp/a%3Ab.vg").as_deref(),
            Some(Path::new("/tmp/a:b.vg"))
        );
        assert_eq!(to_path("untitled:Untitled-1"), None);
        assert_eq!(to_path("file:///bad%zz"), None);
    }
}
