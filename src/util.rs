//! Hashing, logging and progress output.
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
use std::path::Path;
use std::sync::Mutex;
use std::time::Instant;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}

pub fn sha256_bytes(b: &[u8]) -> String {
    hex(&Sha256::digest(b))
}

pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {}", path.display(), e))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(hex(&h.finalize()))
}

/// Human log (stderr + optional log file) and machine progress (JSON lines on stdout).
pub struct Log {
    file: Mutex<Option<std::fs::File>>,
    t0: Instant,
    pub progress: bool,
}

impl Log {
    pub fn new(path: Option<&Path>, progress: bool) -> Log {
        let file = path.and_then(|p| std::fs::File::create(p).ok());
        Log { file: Mutex::new(file), t0: Instant::now(), progress }
    }
    pub fn say(&self, msg: &str) {
        eprintln!("{}", msg);
        if let Some(f) = self.file.lock().unwrap().as_mut() {
            let _ = writeln!(f, "{}", msg);
        }
    }
    /// {"stage": .., "pct": .., "elapsed": .., "msg": ..} on stdout.
    pub fn stage(&self, stage: &str, pct: f64, msg: &str) {
        if !self.progress {
            return;
        }
        let v = serde_json::json!({"stage": stage, "pct": (pct * 10.0).round() / 10.0,
            "elapsed": (self.t0.elapsed().as_secs_f64() * 10.0).round() / 10.0, "msg": msg});
        let out = std::io::stdout();
        let mut o = out.lock();
        let _ = writeln!(o, "{}", v);
        let _ = o.flush();
    }
    pub fn secs(&self) -> f64 {
        self.t0.elapsed().as_secs_f64()
    }
}

pub fn write_json(path: &Path, v: &serde_json::Value) -> Result<(), String> {
    let s = serde_json::to_string_pretty(v).map_err(|e| e.to_string())?;
    std::fs::write(path, s).map_err(|e| format!("{}: {}", path.display(), e))
}
