//! Writes the built-in standard library to the cache, for go to definition.

use std::path::{Path, PathBuf};

pub fn cache() -> Option<PathBuf> {
    let cache = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("LOCALAPPDATA").map(PathBuf::from))
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
    Some(cache.join("vigil"))
}

pub fn std_dir(cache: &Path) -> PathBuf {
    cache.join(format!("std-{}", env!("CARGO_PKG_VERSION")))
}

pub fn path(dir: &Path, name: &str) -> Option<PathBuf> {
    let relative = name.strip_prefix("<std>/")?;
    let (_, _, text) = vigil_sema::stdlib::MODULES
        .iter()
        .find(|(_, n, _)| *n == name)?;
    let path = dir.join(relative);
    if std::fs::read_to_string(&path).ok().as_deref() != Some(*text) {
        std::fs::create_dir_all(path.parent()?).ok()?;
        std::fs::write(&path, text).ok()?;
    }
    Some(path)
}
