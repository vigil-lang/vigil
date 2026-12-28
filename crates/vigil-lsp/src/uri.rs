//! Conversion between file URIs and paths.

use std::path::{Path, PathBuf};

pub fn to_path(uri: &str) -> Option<PathBuf> {
    to_path_text(uri, cfg!(windows)).map(PathBuf::from)
}

pub fn from_path(path: &Path) -> String {
    from_path_text(&path.to_string_lossy(), cfg!(windows))
}

pub fn plain(path: &Path) -> PathBuf {
    if !cfg!(windows) {
        return path.to_path_buf();
    }
    PathBuf::from(plain_text(&path.to_string_lossy()))
}

fn plain_text(path: &str) -> String {
    if let Some(rest) = path.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{rest}")
    } else if let Some(rest) = path.strip_prefix(r"\\?\") {
        rest.to_string()
    } else {
        path.to_string()
    }
}

fn to_path_text(uri: &str, windows: bool) -> Option<String> {
    let rest = uri.strip_prefix("file://")?;
    let rest = rest.strip_prefix("localhost").unwrap_or(rest);
    if !rest.starts_with('/') {
        if !windows || rest.is_empty() {
            return None;
        }
        let decoded = decode(rest)?;
        return Some(format!(r"\\{}", decoded.replace('/', "\\")));
    }
    let decoded = decode(rest)?;
    if windows {
        let trimmed = decoded.strip_prefix('/').unwrap_or(&decoded);
        Some(trimmed.replace('/', "\\"))
    } else {
        Some(decoded)
    }
}

fn from_path_text(path: &str, windows: bool) -> String {
    let (path, separator) = if windows {
        (plain_text(path), '\\')
    } else {
        (path.to_string(), '/')
    };
    let text = path.replace(separator, "/");
    let mut uri = String::from("file:");
    if windows && let Some(unc) = text.strip_prefix("//") {
        uri.push_str("//");
        encode(&mut uri, unc);
        return uri;
    }
    uri.push_str("//");
    if !text.starts_with('/') {
        uri.push('/');
    }
    encode(&mut uri, &text);
    uri
}

fn encode(uri: &mut String, text: &str) {
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte) {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        for path in ["/home/a/b.vg", "/tmp/com espaço/ação #1.vg", "/x/100%.vg"] {
            let uri = from_path_text(path, false);
            assert_eq!(to_path_text(&uri, false).as_deref(), Some(path), "{uri}");
        }
        assert_eq!(from_path_text("/tmp/a b.vg", false), "file:///tmp/a%20b.vg");
    }

    #[test]
    fn other_forms() {
        assert_eq!(
            to_path_text("file://localhost/etc/x.vg", false).as_deref(),
            Some("/etc/x.vg")
        );
        assert_eq!(
            to_path_text("file:///tmp/a%3Ab.vg", false).as_deref(),
            Some("/tmp/a:b.vg")
        );
        assert_eq!(to_path_text("untitled:Untitled-1", false), None);
        assert_eq!(to_path_text("file:///bad%zz", false), None);
        assert_eq!(to_path_text("file://server/share/a.vg", false), None);
    }

    #[test]
    fn windows_paths() {
        let uri = from_path_text(r"C:\Users\a b\x.vg", true);
        assert_eq!(uri, "file:///C%3A/Users/a%20b/x.vg");
        assert_eq!(
            to_path_text(&uri, true).as_deref(),
            Some(r"C:\Users\a b\x.vg")
        );
        assert_eq!(
            to_path_text("file:///c:/Users/x.vg", true).as_deref(),
            Some(r"c:\Users\x.vg")
        );
    }

    #[test]
    fn windows_verbatim_and_unc_paths() {
        assert_eq!(
            from_path_text(r"\\?\C:\Users\x.vg", true),
            "file:///C%3A/Users/x.vg"
        );
        let uri = from_path_text(r"\\?\UNC\server\share\x.vg", true);
        assert_eq!(uri, "file://server/share/x.vg");
        assert_eq!(
            to_path_text(&uri, true).as_deref(),
            Some(r"\\server\share\x.vg")
        );
        assert_eq!(plain_text(r"\\?\D:\a"), r"D:\a");
        assert_eq!(plain_text(r"D:\a"), r"D:\a");
    }
}
