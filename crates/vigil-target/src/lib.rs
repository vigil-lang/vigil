//! The kernel targets of a project: versions, features, verifier limits and the
//! manifest.

mod arch;
pub mod manifest;
mod profile;
mod version;

pub use arch::Arch;
pub use manifest::{Dependency, GitRef, MANIFEST_NAME, Manifest, Source, parse_manifest};
pub use profile::{Feature, Limits, MIN_SUPPORTED, Profile};
pub use version::{KernelVersion, ParseVersionError};
