//! Installed mods and the Bitwig names they use (port of mods.py).
//!
//! References come from each mod's mod.json (hook targets), uses.tsv (written
//! by BML's build tool) and the constant-pool/bytecode references of its
//! helper.jar.
use crate::model::desc_types;
use crate::sym::{empty, intern, Sym};
use serde_json::Value;
use std::collections::BTreeSet;
use std::path::PathBuf;

/// ('C', class, "", "") or (kind, owner, name, desc). Sorts like Python's tuples.
pub type Ref = (u8, Sym, Sym, Sym);

pub fn cref(c: Sym) -> Ref {
    (b'C', c, empty(), empty())
}

pub fn ref_str(r: &Ref) -> String {
    if r.0 == b'C' {
        format!("C {}", r.1)
    } else {
        format!("{} {} {} {}", r.0 as char, r.1, r.2, r.3)
    }
}

pub struct Mod {
    pub id: String,
    pub dir: PathBuf,
    pub json: Value,
}

impl Mod {
    /// Build key of built_against ("macos-6.1.4"), if any.
    pub fn source(&self) -> Option<String> {
        let ba = self.json.get("built_against")?;
        if ba.is_null() {
            return None;
        }
        Some(build_key(ba))
    }
}

pub fn build_key(ba: &Value) -> String {
    let s = |k: &str| ba.get(k).and_then(|v| v.as_str()).unwrap_or("").to_string();
    format!("{}-{}", s("platform").to_lowercase(), s("bitwig_version"))
}

/// Every <dir>/*/mod.json; the first directory that has a mod id wins. Sorted by id.
pub fn find_mods(dirs: &[PathBuf]) -> Vec<Mod> {
    let mut out: Vec<Mod> = Vec::new();
    for d in dirs {
        let Ok(rd) = std::fs::read_dir(d) else { continue };
        let mut subs: Vec<PathBuf> = rd.flatten().map(|e| e.path()).filter(|p| p.join("mod.json").is_file()).collect();
        subs.sort();
        for p in subs {
            let Ok(txt) = std::fs::read_to_string(p.join("mod.json")) else { continue };
            let Ok(json) = serde_json::from_str::<Value>(&txt) else { continue };
            let id = json
                .pointer("/mod/id")
                .and_then(|v| v.as_str())
                .filter(|s| !s.is_empty())
                .map(String::from)
                .unwrap_or_else(|| p.file_name().unwrap().to_string_lossy().into_owned());
            if !out.iter().any(|m| m.id == id) {
                out.push(Mod { id, dir: p, json });
            }
        }
    }
    out.sort_by(|a, b| a.id.cmp(&b.id));
    out
}

fn target_ref(t: &Value) -> Option<Ref> {
    let kind = t.get("kind")?.as_str()?;
    if kind != "field" && kind != "method" {
        return None;
    }
    let s = |k: &str| t.get(k).and_then(|v| v.as_str()).map(intern);
    Some((if kind == "field" { b'F' } else { b'M' }, s("owner")?, s("name")?, s("descriptor")?))
}

/// The set of refs the mod needs, in source names. `has(c)`: c is a Bitwig class.
pub fn mod_refs(m: &Mod, has: &dyn Fn(Sym) -> bool) -> Result<BTreeSet<Ref>, String> {
    let mut refs = BTreeSet::new();
    let cls = |refs: &mut BTreeSet<Ref>, n: Sym| {
        if has(n) {
            refs.insert(cref(n));
        }
    };
    let mem = |refs: &mut BTreeSet<Ref>, kind: u8, o: Sym, n: Sym, d: Sym| {
        if has(o) {
            refs.insert((kind, o, n, d));
            refs.insert(cref(o));
        }
        for t in desc_types(d.as_str()) {
            let t = intern(t);
            if has(t) {
                refs.insert(cref(t));
            }
        }
    };
    if let Some(Value::Object(tg)) = m.json.get("targets") {
        for t in tg.values() {
            match t.get("kind").and_then(|v| v.as_str()) {
                Some("class") => {
                    let c = t.get("class").and_then(|v| v.as_str()).filter(|s| !s.is_empty()).or(t.get("owner").and_then(|v| v.as_str()));
                    if let Some(c) = c {
                        cls(&mut refs, intern(c));
                    }
                }
                Some("field") | Some("method") => {
                    if let Some(r) = target_ref(t) {
                        mem(&mut refs, r.0, r.1, r.2, r.3);
                    }
                }
                _ => {}
            }
        }
    }
    let up = m.dir.join("uses.tsv");
    if let Ok(txt) = std::fs::read_to_string(&up) {
        for line in txt.lines() {
            let r: Vec<&str> = line.split('\t').collect();
            match r[0] {
                "C" if r.len() >= 2 => cls(&mut refs, intern(r[1])),
                "F" | "M" if r.len() >= 4 => mem(&mut refs, r[0].as_bytes()[0], intern(r[1]), intern(r[2]), intern(r[3])),
                _ => {}
            }
        }
    }
    let hp = m.dir.join("helper.jar");
    if hp.is_file() {
        for c in crate::classfile::read_jar(&hp, true)? {
            for p in c.sup.into_iter().chain(c.interfaces.iter().copied()) {
                cls(&mut refs, p);
            }
            for &(_, d, _) in &c.fields {
                for t in desc_types(d.as_str()) {
                    cls(&mut refs, intern(t));
                }
            }
            for x in &c.methods {
                for t in desc_types(x.desc.as_str()) {
                    cls(&mut refs, intern(t));
                }
                for &(o, n, d) in &x.calls {
                    mem(&mut refs, b'M', o, n, d);
                }
                for &(_, (o, n, d)) in &x.fields {
                    mem(&mut refs, b'F', o, n, d);
                }
                for t in x.types.iter().flatten() {
                    let s = t.as_str().trim_start_matches('[');
                    let s = s.strip_prefix('L').unwrap_or(s);
                    let s = s.strip_suffix(';').unwrap_or(s);
                    cls(&mut refs, intern(s));
                }
            }
        }
    }
    Ok(refs)
}

/// (hooked method ref, matched call/field ref) pairs from REPLACE_INVOKE-style hooks.
pub fn mod_constraints(m: &Mod) -> Vec<(Ref, Ref)> {
    let tg = m.json.get("targets").filter(|v| v.is_object());
    let get = |id: Option<&Value>| -> Option<Ref> { target_ref(tg?.get(id?.as_str()?)?) };
    let mut out = Vec::new();
    let Some(Value::Array(hooks)) = m.json.get("hooks") else { return out };
    for h in hooks {
        let Some(mt) = h.get("match").filter(|v| v.is_object()) else { continue };
        let outer = get(h.get("target"));
        let inner = if mt.get("target").is_some() {
            get(mt.get("target"))
        } else if mt.get("owner").is_some() {
            let op = mt.get("opcode").and_then(|v| v.as_str()).unwrap_or("");
            let kind = if op.contains("FIELD") || op.starts_with("GET") || op.starts_with("PUT") { b'F' } else { b'M' };
            let s = |k: &str| mt.get(k).and_then(|v| v.as_str()).map(intern);
            (|| Some((kind, s("owner")?, s("name")?, s("descriptor")?)))()
        } else {
            None
        };
        if let (Some(o), Some(i)) = (outer, inner) {
            out.push((o, i));
        }
    }
    out
}
