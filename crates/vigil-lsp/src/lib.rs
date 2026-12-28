//! The language server of Vigil, run by vigil lsp.

mod features;
mod measure;
mod position;
mod server;
mod stdfiles;
#[doc(hidden)]
pub mod uri;
mod world;

pub use lsp_server::Connection;
pub use server::{Options, serve, serve_with};

pub fn run() -> Result<(), String> {
    let (connection, threads) = Connection::stdio();
    serve(connection)?;
    threads.join().map_err(|e| e.to_string())
}
