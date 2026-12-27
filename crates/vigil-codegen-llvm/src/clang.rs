//! Runs clang to turn LLVM IR into an eBPF object.

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const MIN_VERSION: u32 = 15;

#[derive(Clone, Debug)]
pub struct Clang {
    pub path: PathBuf,

    pub version: u32,
}

impl Clang {
    pub fn discover() -> Result<Clang, String> {
        let path =
            std::env::var_os("VIGIL_CLANG").map_or_else(|| PathBuf::from("clang"), PathBuf::from);
        let output = Command::new(&path)
            .arg("--version")
            .output()
            .map_err(|e| format!("could not run `{}`: {e}", path.display()))?;
        let text = String::from_utf8_lossy(&output.stdout);
        let version = text
            .split("clang version ")
            .nth(1)
            .and_then(|rest| rest.split('.').next())
            .and_then(|major| major.trim().parse::<u32>().ok())
            .ok_or_else(|| format!("`{}` does not look like clang", path.display()))?;
        if version < MIN_VERSION {
            return Err(format!(
                "clang {version} is too old; Vigil needs clang {MIN_VERSION} or newer"
            ));
        }
        Ok(Clang { path, version })
    }

    pub fn compile(&self, ir: &str, cpu: &str) -> Result<Vec<u8>, ClangError> {
        self.compile_within(ir, cpu, timeout())
    }

    pub fn compile_within(
        &self,
        ir: &str,
        cpu: &str,
        limit: Option<Duration>,
    ) -> Result<Vec<u8>, ClangError> {
        if let Some(path) = std::env::var_os("VIGIL_SAVE_IR") {
            let _ = std::fs::write(path, ir);
        }
        let mut child = Command::new(&self.path)
            .args(["-target", "bpfel", &format!("-mcpu={cpu}"), "-O2"])
            .args(["-x", "ir", "-c", "-", "-o", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                ClangError::Failed(format!("could not run `{}`: {e}", self.path.display()))
            })?;

        let mut stdin = child.stdin.take().expect("stdin is piped");
        let ir = ir.to_owned();
        let writer = std::thread::spawn(move || stdin.write_all(ir.as_bytes()));
        let read = |mut pipe: Box<dyn Read + Send>| {
            std::thread::spawn(move || {
                let mut bytes = Vec::new();
                let _ = pipe.read_to_end(&mut bytes);
                bytes
            })
        };
        let stdout = read(Box::new(child.stdout.take().expect("stdout is piped")));
        let stderr = read(Box::new(child.stderr.take().expect("stderr is piped")));
        let started = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break status,
                Ok(None) => {}
                Err(e) => return Err(ClangError::Failed(format!("clang failed: {e}"))),
            }
            if limit.is_some_and(|limit| started.elapsed() >= limit) {
                let _ = child.kill();
                let _ = child.wait();
                return Err(ClangError::TimedOut(limit.unwrap_or_default().as_secs()));
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        let written = writer.join().expect("the writer does not panic");
        let (stdout, stderr) = (
            stdout.join().expect("the reader does not panic"),
            stderr.join().expect("the reader does not panic"),
        );
        if !status.success() || stdout.is_empty() {
            let stderr = String::from_utf8_lossy(&stderr);

            let message: Vec<_> = stderr
                .lines()
                .filter(|l| !l.contains("cc-wrapper") && !l.contains("nix-wrapped"))
                .take_while(|l| !l.starts_with("PLEASE submit"))
                .collect();
            let mut message = message.join("\n");
            if let Err(e) = written
                && message.trim().is_empty()
            {
                message = format!("could not write to clang: {e}");
            }
            return Err(ClangError::Failed(message));
        }
        Ok(stdout)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClangError {
    Failed(String),

    TimedOut(u64),
}

pub const DEFAULT_TIMEOUT: u64 = 120;

pub fn timeout() -> Option<Duration> {
    let seconds = std::env::var("VIGIL_CLANG_TIMEOUT")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .unwrap_or(DEFAULT_TIMEOUT);
    (seconds > 0).then(|| Duration::from_secs(seconds))
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn kills_a_clang_that_hangs() {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("vigil-clang-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("clang");
        std::fs::write(&path, "#!/bin/sh\nexec sleep 30\n").unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        let clang = Clang { path, version: 20 };
        let started = Instant::now();
        let result = clang.compile_within("", "v3", Some(Duration::from_millis(200)));
        assert_eq!(result, Err(ClangError::TimedOut(0)));
        assert!(started.elapsed() < Duration::from_secs(10));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
