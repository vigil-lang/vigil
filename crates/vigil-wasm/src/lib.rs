//! The compiler for the web playground, exported to WebAssembly.

use vigil_driver::playground::{self, Settings};
use wasm_bindgen::prelude::*;

fn settings(kernel: &str, arch: &str, optimize: bool) -> Settings {
    Settings {
        kernel: kernel.to_string(),
        arch: arch.to_string(),
        optimize,
    }
}

#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

#[wasm_bindgen]
pub fn compile(source: &str, kernel: &str, arch: &str, optimize: bool) -> String {
    playground::compile(source, &settings(kernel, arch, optimize)).to_string()
}

#[wasm_bindgen]
pub fn run(source: &str, kernel: &str, arch: &str, program: &str, packet: &str) -> String {
    playground::run(source, &settings(kernel, arch, true), program, packet).to_string()
}

#[wasm_bindgen]
pub fn format(source: &str) -> String {
    playground::format(source).to_string()
}

#[wasm_bindgen]
pub fn stdlib() -> String {
    playground::stdlib().to_string()
}
