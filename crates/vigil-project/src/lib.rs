//! Finding, loading, analyzing and building a project, for the vigil command
//! and the language server.

pub mod analysis;
pub mod build;
pub mod deps;
pub mod project;

pub use project::{Project, SOURCE_DIR, SOURCE_EXTENSION, load, watched_files};
