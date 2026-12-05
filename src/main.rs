//! automap: generate BML map packs (bml-map-pack-v2) for new Bitwig builds.
//!
//!   automap chain --build KEY JAR [--build KEY JAR ...] --out DIR [--maps DIR] [--mods DIR ...]
//!                 [--official DIR ...] [--start-pack DIR] [--confidence]
//!   automap build --maps DIR --jar bitwig.jar --target KEY [--mods DIR] [--source-jar JAR]
//!                 [--source KEY] --out DIR [--confidence]
//!
//! Exit codes: 0 ok, 1 error, 2 usage, 3 no usable source pack.
mod chain;
mod classfile;
mod matcher;
mod model;
mod modres;
mod mods;
mod remap;
mod sym;
mod util;
#[cfg(test)]
mod testutil;

use chain::{build_entry, Pack, MIN_CONF};
use matcher::Matcher;
use model::{Model, RemapModel};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::exit;
use util::{sha256_file, write_json, Log};

const USAGE: &str = "usage:
  automap build --maps <BML maps dir> --jar <bitwig.jar> --target <build key> --out <dir>
                [--mods <BML mods dir>]... [--source-jar <jar of the source build>] [--source <build key>]
                [--id <pack id>] [--confidence] [--quiet]
                --source equal to --target: the jar is a re-packed jar of the source pack's build; the pack keeps the
                source pack's remaps, with only what differs in the jar re-matched (report.json: identical when nothing does)
  automap chain --build <KEY> <JAR> [--build <KEY> <JAR>]... --out <dir>
                [--maps <dir>] [--mods <dir>]... [--official <pack dir>]... [--branch KEY KEY...]... [--confidence]
";

struct Args {
    cmd: String,
    one: BTreeMap<String, String>,
    many: BTreeMap<String, Vec<Vec<String>>>,
    flags: Vec<String>,
}

fn usage(msg: &str) -> ! {
    eprintln!("automap: {}\n{}", msg, USAGE);
    exit(2)
}

/// Plain `--name value...` parsing: values run until the next `--`.
fn parse_args() -> Args {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let Some(cmd) = argv.first().cloned() else { usage("missing command") };
    if cmd == "-h" || cmd == "--help" {
        print!("{}", USAGE);
        exit(0)
    }
    let mut a = Args { cmd, one: BTreeMap::new(), many: BTreeMap::new(), flags: vec![] };
    let mut i = 1;
    while i < argv.len() {
        let k = argv[i].strip_prefix("--").unwrap_or_else(|| usage(&format!("unexpected argument {}", argv[i]))).to_string();
        let mut vals = Vec::new();
        i += 1;
        while i < argv.len() && !argv[i].starts_with("--") {
            vals.push(argv[i].clone());
            i += 1;
        }
        match vals.len() {
            0 => a.flags.push(k),
            1 => {
                a.one.insert(k.clone(), vals[0].clone());
                a.many.entry(k).or_default().push(vals);
            }
            _ => a.many.entry(k).or_default().push(vals),
        }
    }
    a
}

impl Args {
    fn req(&self, k: &str) -> String {
        self.one.get(k).cloned().unwrap_or_else(|| usage(&format!("--{} is required", k)))
    }
    fn list(&self, k: &str) -> Vec<String> {
        self.many.get(k).into_iter().flatten().flatten().cloned().collect()
    }
    fn flag(&self, k: &str) -> bool {
        self.flags.iter().any(|f| f == k)
    }
}

fn bml_home() -> PathBuf {
    let home = std::env::var("HOME").unwrap_or_default();
    PathBuf::from(home).join("Library/Application Support/PatchbayLauncher/installs/BML-0.36.0-dev.17-macos")
}

/// {target build key: pack dir} for every map.json under the given dirs.
fn find_packs(dirs: &[PathBuf]) -> BTreeMap<String, PathBuf> {
    let mut out = BTreeMap::new();
    for d in dirs {
        let mut cands = vec![d.clone()];
        if let Ok(rd) = std::fs::read_dir(d) {
            let mut subs: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
            subs.sort();
            cands.extend(subs);
        }
        for p in cands {
            let Ok(t) = std::fs::read_to_string(p.join("map.json")) else { continue };
            let Ok(v) = serde_json::from_str::<Value>(&t) else { continue };
            if let Some(k) = v.get("target_build_key").and_then(|v| v.as_str()) {
                out.insert(k.to_string(), p);
            }
        }
    }
    out
}

/// "macos-6.1.10" -> ("macos", [6, 1, 10])
fn split_key(k: &str) -> (String, Vec<u64>) {
    let (p, v) = k.split_once('-').unwrap_or((k, ""));
    (p.to_string(), v.split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty()).map(|s| s.parse().unwrap_or(0)).collect())
}

/// The official pack to start from: same platform, the newest version below
/// the target; if there is none, the oldest one above it.
fn nearest_pack(packs: &BTreeMap<String, PathBuf>, target: &str) -> Option<String> {
    let (tp, tv) = split_key(target);
    let mut same: Vec<(Vec<u64>, String)> =
        packs.keys().filter(|k| *k != target).map(|k| (split_key(k), k.clone())).filter(|((p, _), _)| *p == tp).map(|((_, v), k)| (v, k)).collect();
    same.sort();
    same.iter().rev().find(|(v, _)| *v < tv).or_else(|| same.iter().find(|(v, _)| *v > tv)).map(|x| x.1.clone())
}

fn main() {
    let a = parse_args();
    let r = match a.cmd.as_str() {
        "chain" => cmd_chain(&a),
        "build" => cmd_build(&a),
        c => usage(&format!("unknown command {}", c)),
    };
    if let Err((code, e)) = r {
        eprintln!("automap: {}", e);
        if a.cmd == "build" && !a.flag("quiet") {
            println!("{}", json!({"stage": "error", "pct": 100, "msg": e, "code": code}));
        }
        exit(code)
    }
}

type Res = Result<(), (i32, String)>;

fn e1(e: String) -> (i32, String) {
    (1, e)
}

fn mods_dirs(a: &Args, default: Vec<PathBuf>) -> Vec<PathBuf> {
    let v = a.list("mods");
    if v.is_empty() {
        default
    } else {
        v.into_iter().map(PathBuf::from).collect()
    }
}

fn cmd_chain(a: &Args) -> Res {
    let out = PathBuf::from(a.req("out"));
    std::fs::create_dir_all(&out).map_err(|e| e1(e.to_string()))?;
    let log = Log::new(Some(&out.join("log.txt")), false);
    let maps = a.one.get("maps").map(PathBuf::from).unwrap_or_else(|| bml_home().join("maps"));
    let builds: Vec<(String, PathBuf)> = a
        .many
        .get("build")
        .unwrap_or_else(|| usage("--build KEY JAR is required"))
        .iter()
        .map(|v| if v.len() == 2 { (v[0].clone(), PathBuf::from(&v[1])) } else { usage("--build takes KEY JAR") })
        .collect();
    let mut dirs = vec![maps];
    dirs.extend(a.list("official").into_iter().map(PathBuf::from));
    let official = find_packs(&dirs);
    let keys: Vec<&String> = builds.iter().map(|b| &b.0).collect();
    let start = match a.one.get("start-pack") {
        Some(p) => PathBuf::from(p),
        None => official.get(keys[0]).cloned().ok_or((3, format!("no pack for {}", keys[0])))?,
    };
    let mut branches = Vec::new();
    for br in a.many.get("branch").into_iter().flatten() {
        let pos = |k: &String| keys.iter().position(|x| *x == k).unwrap_or_else(|| usage(&format!("branch key {} not in --build", k)));
        let direct = br.len() == 2 && pos(&br[1]) as i64 - pos(&br[0]) as i64 > 1;
        let sp = official.get(&br[0]).cloned().ok_or((3, format!("no pack for {}", br[0])))?;
        branches.push((format!("from-{}{}", br[0], if direct { "-direct" } else { "" }), sp, br.clone()));
    }
    let mods = mods::find_mods(&mods_dirs(a, vec![bml_home().join("mods"), PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("Projects/fatyzzz-tools/out")]));
    chain::run(&builds, &start, &out, &official, &branches, &mods, a.flag("confidence"), &log).map_err(e1)?;
    log.say(&format!("done in {:.1}s", log.secs()));
    Ok(())
}

/// The git revision Bitwig logs at start ("Starting application version <V> revision <40 hex>"), read from the jar.
fn jar_revision(jar: &Path) -> Option<String> {
    use std::io::Read;
    let mut z = zip::ZipArchive::new(std::fs::File::open(jar).ok()?).ok()?;
    let mut b = Vec::new();
    z.by_name("com/bitwig/flt/app/BitwigStudioMain.class").ok()?.read_to_end(&mut b).ok()?;
    let s = String::from_utf8_lossy(&b);
    let rest = &s[s.find("Starting application version ")?..];
    let hex = &rest[rest.find(" revision ")? + 10..];
    let rev: String = hex.chars().take_while(|c| c.is_ascii_hexdigit()).collect();
    (rev.len() == 40).then_some(rev)
}

fn cmd_build(a: &Args) -> Res {
    let maps = PathBuf::from(a.req("maps"));
    let jar = PathBuf::from(a.req("jar"));
    let target = a.req("target");
    let out = PathBuf::from(a.req("out"));
    if split_key(&target).1.is_empty() {
        usage("--target must look like <platform>-<version>, e.g. macos-6.1.8");
    }
    std::fs::create_dir_all(&out).map_err(|e| e1(format!("{}: {}", out.display(), e)))?;
    let log = Log::new(Some(&out.join("log.txt")), !a.flag("quiet"));
    log.stage("start", 0.0, "reading packs");
    let packs = find_packs(&[maps.clone()]);
    let x_key = match a.one.get("source") {
        Some(s) => s.clone(),
        None => nearest_pack(&packs, &target).ok_or((3, format!("no official pack for platform {} in {}", split_key(&target).0, maps.display())))?,
    };
    let xp = Pack::open(packs.get(&x_key).ok_or((3, format!("no pack for {} in {}", x_key, maps.display())))?).map_err(e1)?;
    log.say(&format!("source pack {} ({}), target {}", x_key, xp.path.display(), target));

    let src_jar = a.one.get("source-jar").map(PathBuf::from);
    let (ma, mb, y_sha) = {
        let x_paths = remap_sources(&maps, &x_key, &target);
        let xp_remaps: Vec<PathBuf> = xp.remaps.values().cloned().collect();
        let (ma, (mb, sha)) = rayon::join(
            || -> Result<Model, String> {
                match &src_jar {
                    Some(j) => Model::from_jar(j, &x_key, true),
                    None => {
                        let mut rm = RemapModel::new(&x_key);
                        for p in &x_paths {
                            rm.add_sources(p)?;
                        }
                        for p in &xp_remaps {
                            rm.add_targets(p)?;
                        }
                        Ok(rm.finish())
                    }
                }
            },
            || rayon::join(|| Model::from_jar(&jar, &target, true), || sha256_file(&jar)),
        );
        (ma.map_err(e1)?, mb.map_err(e1)?, sha.map_err(e1)?)
    };
    log.say(&format!(
        "A = {}: {} classes, {} members ({}); B = {}: {} classes, {} members (jar)",
        x_key,
        ma.classes.len(),
        ma.n_members(),
        if src_jar.is_some() { "jar" } else { "rebuilt from the pack's rows" },
        target,
        mb.classes.len(),
        mb.n_members()
    ));
    log.stage("model", 15.0, "models loaded");
    let quiet = |_: &str| {};
    let m = Matcher::new(&ma, &mb, &quiet).run(12);
    log.say(&format!("matched {}/{} classes, {} members in {:.1}s", m.cm.len(), ma.classes.len(), m.mm.len(), log.secs()));
    log.stage("match", 60.0, &format!("matched {} classes, {} members", m.cm.len(), m.mm.len()));

    // builds.json: the pack's own entries for its sources, plus the target
    let mut known: BTreeMap<String, Value> = BTreeMap::new();
    for b in &xp.builds {
        if let Some(k) = b.get("build_key").and_then(|v| v.as_str()) {
            known.insert(k.to_string(), b.clone());
        }
    }
    let mut bl = Vec::new();
    let mut srcs: Vec<&String> = xp.remaps.keys().collect();
    srcs.push(&x_key);
    srcs.sort();
    srcs.dedup();
    for s in srcs.into_iter().filter(|s| **s != target) {
        bl.push(known.get(s).cloned().ok_or(e1(format!("build {} not in the source pack's builds.json", s)))?);
    }
    let mut entry = if x_key == target {
        // the same build: its own entry, naming this jar
        let mut e = known.get(&x_key).cloned().ok_or(e1(format!("build {} not in the source pack's builds.json", x_key)))?;
        e["bitwig_jar_sha256"] = json!(y_sha);
        e
    } else {
        build_entry(&target, &y_sha)
    };
    // BML 0.36.0-dev.17-fz.2+ also picks a pack by the jar's revision (a rebuilt jar of the same build)
    if let Some(r) = jar_revision(&jar) {
        entry["bitwig_revision"] = json!(r);
    }
    bl.push(entry);
    let truth = packs.get(&target).map(|p| Pack::open(p).map(|p| p.remaps)).transpose().map_err(e1)?;
    let mods = mods::find_mods(&mods_dirs(a, vec![]));
    let so = chain::step(&m, &x_key, &xp.remaps, &target, &y_sha, &out, &bl, truth.as_ref(), &mods, a.flag("confidence"), a.one.get("id").map(String::as_str), &log).map_err(e1)?;
    // every class and root member of A kept as it is: the source pack fits the jar unchanged
    let identical = ma.classes.iter().all(|(c, cl)| {
        m.cm.get(c).is_some_and(|v| v.0 == *c) && cl.members.keys().all(|k| m.mm.get(&(*c, *k)).is_some_and(|v| v.0 == (*c, *k)))
    });

    // report: per mod accepted/flagged refs; mods this pack cannot serve
    let served: Vec<&str> = so.mods.iter().map(|r| r.id.as_str()).collect();
    let mut skipped = Vec::new();
    for md in &mods {
        if served.contains(&md.id.as_str()) {
            continue;
        }
        let why = match md.source() {
            None => "no built_against".to_string(),
            Some(s) if s == target => "built against the target (no remap needed)".to_string(),
            Some(s) => format!("built against {}, not a source of pack {}", s, x_key),
        };
        skipped.push(json!({"mod": md.id, "source": md.source(), "reason": why}));
    }
    let (acc, fl): (usize, usize) = so.mods.iter().fold((0, 0), |s, r| (s.0 + r.get("accepted"), s.1 + r.get("flagged")));
    let full = so.mods.iter().filter(|r| r.get("flagged") == 0 && r.get("wrong") == 0).count();
    let pack_dir = so.pack.path.clone();
    let rows: BTreeMap<String, usize> = so.pack.remaps.iter().map(|(s, p)| (s.clone(), count_rows(p))).collect();
    let report = json!({
        "target": target, "source": x_key, "source_model": if src_jar.is_some() { "jar" } else { "pack" },
        "pack": pack_dir, "jar_sha256": y_sha,
        "matched": {"classes": m.cm.len(), "classes_source": ma.classes.len(), "classes_target": mb.classes.len(), "members": m.mm.len()},
        "rows": rows, "identical": identical,
        "coverage": {"mods_checked": so.mods.len(), "mods_complete": full, "refs_accepted": acc, "refs_flagged": fl,
                     "accepted_pct": if acc + fl > 0 { (1000.0 * acc as f64 / (acc + fl) as f64).round() / 10.0 } else { 100.0 }},
        "mods": so.mods.iter().map(|r| r.json(true)).collect::<Vec<_>>(),
        "mods_skipped": skipped,
        "score_vs_official": so.score,
        "seconds": (log.secs() * 10.0).round() / 10.0,
        "min_conf": MIN_CONF,
    });
    write_json(&out.join("report.json"), &report).map_err(e1)?;
    log.say(&format!(
        "pack {}: {} mods checked, {} complete, refs accepted {} flagged {}; done in {:.1}s",
        pack_dir.display(),
        so.mods.len(),
        full,
        acc,
        fl,
        log.secs()
    ));
    log.stage("done", 100.0, &pack_dir.to_string_lossy());
    Ok(())
}

/// Remaps <key>__* in any pack under maps (source columns of key), except into `exclude`.
fn remap_sources(maps: &Path, key: &str, exclude: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(rd) = std::fs::read_dir(maps) else { return out };
    for e in rd.flatten() {
        let Ok(rr) = std::fs::read_dir(e.path().join("remap")) else { continue };
        for f in rr.flatten() {
            let n = f.file_name().to_string_lossy().into_owned();
            if let Some(rest) = n.strip_suffix(".tsv.gz").and_then(|s| s.strip_prefix(&format!("{}__", key))) {
                if rest != exclude {
                    out.push(f.path());
                }
            }
        }
    }
    out.sort();
    out
}

fn count_rows(p: &Path) -> usize {
    let mut n = 0;
    let _ = remap::for_each_row(p, |_| n += 1);
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nearest() {
        let mut p = BTreeMap::new();
        for k in ["macos-6.0", "macos-6.1.2", "macos-6.1.10", "windows-6.1.7", "macos-6.1.7"] {
            p.insert(k.to_string(), PathBuf::new());
        }
        assert_eq!(nearest_pack(&p, "macos-6.1.8").unwrap(), "macos-6.1.7");
        assert_eq!(nearest_pack(&p, "macos-6.1.11").unwrap(), "macos-6.1.10");
        assert_eq!(nearest_pack(&p, "macos-5.0").unwrap(), "macos-6.0");
        assert_eq!(nearest_pack(&p, "windows-6.1.8").unwrap(), "windows-6.1.7");
        assert!(nearest_pack(&p, "linux-6.1.8").is_none());
        assert_eq!(nearest_pack(&p, "macos-6.1.7").unwrap(), "macos-6.1.2");
    }
}
