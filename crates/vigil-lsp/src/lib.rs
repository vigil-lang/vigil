//! this crate is the language server of Vigil: the Language Server
//! Protocol over stdio, started by `vigil lsp`, for VS Code, Neovim, Emacs
//! and any editor with a client.
//!
//! - [`run`]: serving on stdin and stdout until the client exits
//! - [`serve`]: the same on any [`lsp_server::Connection`], for tests, and
//!   [`serve_with`] with [`Options`]
//!
//! The server analyzes each project like `vigil check`, with the texts of
//! the open documents in place of the files on disk ([`world`]), and answers
//! with the queries of `vigil_sema::ide` ([`features`]): diagnostics,
//! hover, go to definition, references, highlights, outline, semantic
//! tokens, inferred types as inlay hints, formatting, completion, signature
//! help and renaming of locals.

mod features;
mod measure;
mod position;
mod server;
mod stdfiles;
mod uri;
mod world;

pub use lsp_server::Connection;
pub use server::{Options, serve, serve_with};

/// serving one client on stdin and stdout until it exits
pub fn run() -> Result<(), String> {
    let (connection, threads) = Connection::stdio();
    serve(connection)?;
    threads.join().map_err(|e| e.to_string())
}
