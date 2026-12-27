//! this crate finds and loads a Vigil project, for the `vigil` command and
//! the language server (`vigil lsp`), so the two see the same files:
//!
//! - [`project::load`]: a directory with a `vigil.toml`, or a `.vg` file,
//!   to a [`project::Project`] with its manifest, sources and libraries
//! - [`deps`]: the libraries of `[dependencies]`, on disk or in git, and
//!   `vigil.lock`
//! - [`analysis::analyze`]: the analysis of a loaded project, with the
//!   standard library and, when needed, the BTF of the kernel
//! - [`build::build_checked`]: the object of a project, built with clang,
//!   and each program checked against the limits of its kernels
//!
//! Files are read through a [`vigil_diagnostics::SourceMap`], so a caller
//! can give the texts of some paths instead of the disk (the unsaved
//! buffers of an editor) with `SourceMap::with_overlays`.

pub mod analysis;
pub mod build;
pub mod deps;
pub mod project;

pub use project::{Project, SOURCE_DIR, SOURCE_EXTENSION, load, watched_files};
