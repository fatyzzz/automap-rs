//! End-to-end run of `automap build` on real jars; skipped when the cached
//! jars or the BML maps are not on this machine.
use std::path::PathBuf;
use std::process::Command;

fn home() -> PathBuf {
    PathBuf::from(std::env::var("HOME").unwrap_or_default())
}

fn run(source_jar: bool) -> Option<serde_json::Value> {
    let cache = home().join("Projects/fatyzzz-tools/.cache");
    let maps = home().join("Library/Application Support/PatchbayLauncher/installs/BML-0.36.0-dev.17-macos/maps");
    let (jar, src) = (cache.join("bitwig-6.1.4/bitwig.jar"), cache.join("bitwig-6.1.3/bitwig.jar"));
    if !jar.exists() || !src.exists() || !maps.join("macos-6.1.4-map1").exists() || !maps.join("macos-6.1.3-map1").exists() {
        eprintln!("skipped: cache jars or BML maps missing");
        return None;
    }
    let out = std::env::temp_dir().join(format!("automap-it-{}-{}", std::process::id(), source_jar));
    let mut c = Command::new(env!("CARGO_BIN_EXE_automap"));
    c.args(["build", "--target", "macos-6.1.4", "--mods", "/nonexistent"]).arg("--maps").arg(&maps).arg("--jar").arg(&jar).arg("--out").arg(&out);
    if source_jar {
        c.arg("--source-jar").arg(&src);
    }
    let o = c.output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let lines: Vec<serde_json::Value> = String::from_utf8(o.stdout).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert_eq!(lines.last().unwrap()["stage"], "done");
    assert!(out.join("macos-6.1.4-auto1/map.json").exists());
    let r: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(out.join("report.json")).unwrap()).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    assert_eq!(r["source"], "macos-6.1.3");
    Some(r["score_vs_official"]["macos-6.1.3"].clone())
}

#[test]
fn build_from_pack_and_from_jar() {
    let Some(pack) = run(false) else { return };
    let jar = run(true).unwrap();
    for k in ["C", "F", "M"] {
        let (p, r) = (pack[k]["precision"].as_f64().unwrap(), pack[k]["recall"].as_f64().unwrap());
        let (pj, rj) = (jar[k]["precision"].as_f64().unwrap(), jar[k]["recall"].as_f64().unwrap());
        assert!(p > 0.99 && pj > 0.99, "{} precision {} / {}", k, p, pj);
        assert!(r > 0.5 && rj > 0.95 && rj > r, "{} recall {} / {}", k, r, rj);
    }
}
