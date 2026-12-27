//! this module writes the built-in standard library to a cache directory,
//! so that "go to definition" can open its files: in the compiler they are
//! texts without a path (`<std>/net.vg`).

use std::path::{Path, PathBuf};

/// the cache of the server, `vigil` under the user's cache
/// (`$XDG_CACHE_HOME`, `~/.cache`, or `%LOCALAPPDATA%`). `None` if there is
/// no such directory.
pub fn cache() -> Option<PathBuf> {
    let cache = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("LOCALAPPDATA").map(PathBuf::from))
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
    Some(cache.join("vigil"))
}

/// the directory for the standard library of this version of the compiler,
/// in the cache of the server
pub fn std_dir(cache: &Path) -> PathBuf {
    cache.join(format!("std-{}", env!("CARGO_PKG_VERSION")))
}

/// the path of the file of the standard library named `name` (`<std>/net.vg`)
/// in `dir`, written there if it is missing or different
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
