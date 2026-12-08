//! Carry BML map packs along a line of builds and check every installed mod
//! (port of chain.py).
//!
//! For each step X -> Y the two jars are matched once. Every remap S__X of the
//! pack for X is pushed through the match into S__Y (plus X__Y itself), then
//! the rows that installed mods use are re-decided by the verifying resolver:
//! an accepted ref gets the verified row, a flagged ref loses its row so BML
//! reports it missing instead of loading a wrong guess.
use crate::matcher::Matcher;
use crate::model::{real_member_name, Model};
use crate::modres::{Decision, ModResolver};
use crate::mods::{cref, mod_constraints, mod_refs, ref_str, Mod, Ref};
use crate::remap::{self, compose, direct_rows, fits, overlay, score_rows, translate_desc, Remap, Row, Rows};
use crate::sym::{FxMap, IMap, Sym};
use crate::util::{sha256_file, write_json, Log};
use flate2::write::GzEncoder;
use flate2::Compression;
use rayon::prelude::*;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub const FORMAT: &str = "bml-map-pack-v2";
pub const MIN_CONF: f64 = 0.5;

pub struct Pack {
    pub path: PathBuf,
    pub builds: Vec<Value>,
    /// source build key -> remap path S__target
    pub remaps: BTreeMap<String, PathBuf>,
}

impl Pack {
    pub fn open(path: &Path) -> Result<Pack, String> {
        let rd = |p: PathBuf| -> Result<Value, String> {
            let t = std::fs::read_to_string(&p).map_err(|e| format!("{}: {}", p.display(), e))?;
            serde_json::from_str(&t).map_err(|e| format!("{}: {}", p.display(), e))
        };
        rd(path.join("map.json"))?; // must exist and parse
        let builds = rd(path.join("builds.json"))?.get("builds").and_then(|v| v.as_array()).cloned().unwrap_or_default();
        let mut remaps = BTreeMap::new();
        if let Ok(rd) = std::fs::read_dir(path.join("remap")) {
            for e in rd.flatten() {
                let n = e.file_name().to_string_lossy().into_owned();
                if n.ends_with(".tsv.gz") {
                    if let Some((src, _)) = n.split_once("__") {
                        remaps.insert(src.to_string(), e.path());
                    }
                }
            }
        }
        Ok(Pack { path: path.into(), builds, remaps })
    }

    /// Write a bml-map-pack-v2 folder. Rows below min_conf are left out of the
    /// pack; with `confidence`, every row and its confidence go to
    /// <path>.confidence.tsv.gz next to the pack.
    #[allow(clippy::too_many_arguments)]
    pub fn write(path: &Path, pack_id: &str, target: &str, jar_sha: &str, builds: &[Value], rows_by_src: &BTreeMap<String, Rows>, min_conf: f64, confidence: bool) -> Result<Pack, String> {
        std::fs::create_dir_all(path.join("remap")).map_err(|e| format!("{}: {}", path.display(), e))?;
        if let Ok(rd) = std::fs::read_dir(path.join("remap")) {
            for e in rd.flatten() {
                let _ = std::fs::remove_file(e.path()); // stale remaps would break the pack's hash list
            }
        }
        let list: Vec<(&String, &Rows)> = rows_by_src.iter().collect();
        let shas: Vec<Result<(String, String), String>> = list
            .par_iter()
            .map(|(src, rows)| {
                let rel = format!("remap/{}__{}.tsv.gz", src, target);
                remap::write_remap(rows, &path.join(&rel), min_conf).map(|h| (rel, h))
            })
            .collect();
        if confidence {
            // one gzip member per remap (a multi-member gzip file is still one valid .gz)
            let parts: Vec<Vec<u8>> = list
                .par_iter()
                .map(|(src, rows)| {
                    let mut buf = Vec::with_capacity(rows.len() * 80);
                    for (r, c) in rows.iter() {
                        let _ = write!(buf, "{}\t{:.3}\t{}\t", src, c, if *c >= min_conf { "yes" } else { "no" });
                        r.write_tsv(&mut buf);
                        buf.push(b'\n');
                    }
                    let mut gz = GzEncoder::new(Vec::new(), Compression::new(6));
                    gz.write_all(&buf).unwrap();
                    gz.finish().unwrap()
                })
                .collect();
            let mut gz = GzEncoder::new(Vec::new(), Compression::new(6));
            gz.write_all(b"# remap\tconfidence\twritten\trow\n").unwrap();
            let mut data = gz.finish().unwrap();
            for p in parts {
                data.extend(p);
            }
            let cp = PathBuf::from(format!("{}.confidence.tsv.gz", path.to_string_lossy().trim_end_matches('/')));
            std::fs::write(&cp, data).map_err(|e| format!("{}: {}", cp.display(), e))?;
        }
        let bj = serde_json::to_string_pretty(&json!({"format_version": 2, "builds": builds})).unwrap();
        std::fs::write(path.join("builds.json"), &bj).map_err(|e| e.to_string())?;
        let mut sha = serde_json::Map::new();
        sha.insert("builds.json".into(), crate::util::sha256_bytes(bj.as_bytes()).into());
        for r in shas {
            let (rel, h) = r?;
            sha.insert(rel, h.into());
        }
        let meta = json!({"format": FORMAT, "id": pack_id, "version": "0.0.0-auto", "target_build_key": target,
            "target_jar_sha256": jar_sha, "file_sha256": sha});
        write_json(&path.join("map.json"), &meta)?;
        Pack::open(path)
    }
}

/// A remap S__X loaded for ref lookups.
pub struct SrcMap {
    pub r: Remap,
    pub parents: FxMap<Sym, Vec<Sym>>,
}

impl SrcMap {
    pub fn load(path: &Path) -> Result<SrcMap, String> {
        let r = remap::read(path)?;
        let mut parents: FxMap<Sym, Vec<Sym>> = FxMap::default();
        for &(c, p) in &r.h {
            parents.entry(c).or_default().push(p);
        }
        Ok(SrcMap { r, parents })
    }

    /// A ref in source names -> X names through this remap (None if the map
    /// lacks it). A member named through a subclass is looked up on its
    /// ancestors (H rows), then re-attached to the subclass's X name.
    pub fn to_x(&self, r: &Ref, fallback: bool) -> Option<Ref> {
        let cls = &self.r.cls;
        if r.0 == b'C' {
            return cls.get(&r.1).map(|&c| cref(c));
        }
        let mut todo = std::collections::VecDeque::from([r.1]);
        let mut seen: Vec<Sym> = Vec::new();
        while let Some(o) = todo.pop_front() {
            if seen.contains(&o) {
                continue;
            }
            seen.push(o);
            if let Some(t) = self.r.mem.get(&(o, r.0, r.2, r.3)) {
                let owner = cls.get(&r.1).copied().unwrap_or(t.0);
                return Some((r.0, owner, t.2, t.3));
            }
            if let Some(ps) = self.parents.get(&o) {
                todo.extend(ps.iter().copied());
            }
        }
        if fallback {
            // no row anywhere: a JDK/libs member (name(), getClass()...) keeps its name
            if let Some(&xo) = cls.get(&r.1) {
                let d = translate_desc(r.3, &|x| cls.get(&x).copied(), &|x| cls.contains_key(&x))?;
                return Some((r.0, xo, r.2, d));
            }
        }
        None
    }
}


#[derive(Default, Clone)]
pub struct ModReport {
    pub id: String,
    pub source: String,
    pub st: BTreeMap<&'static str, usize>,
    pub flags: Vec<(String, String)>,
    /// (ref in source names, row target, how)
    pub accepted: Vec<(String, String, String)>,
}

impl ModReport {
    fn inc(&mut self, k: &'static str) {
        *self.st.entry(k).or_default() += 1;
    }
    pub fn get(&self, k: &str) -> usize {
        *self.st.get(k).unwrap_or(&0)
    }
    pub fn json(&self, with_accepted: bool) -> Value {
        let mut v = json!({"mod": self.id, "source": self.source,
            "flags": self.flags.iter().map(|(r, w)| json!([r, w])).collect::<Vec<_>>()});
        for (k, n) in &self.st {
            v[*k] = json!(n);
        }
        if with_accepted {
            v["accepted_refs"] = self.accepted.iter().map(|(r, t, h)| json!({"ref": r, "target": t, "how": h})).collect();
        }
        v
    }
}

#[derive(PartialEq, Eq, Hash, Clone, Copy, Debug)]
enum RowKey {
    H(Sym, Sym),
    C(Sym),
    Mem(Sym, Sym, Sym),
}

fn row_key(r: &Row) -> RowKey {
    match r.kind {
        b'H' => RowKey::H(r.f[0], r.f[1]),
        b'C' => RowKey::C(r.f[0]),
        _ => RowKey::Mem(r.f[0], r.f[1], r.f[2]),
    }
}

fn ref_key(r: &Ref) -> RowKey {
    if r.0 == b'C' {
        RowKey::C(r.1)
    } else {
        RowKey::Mem(r.1, r.2, r.3)
    }
}

fn row_of(r: &Ref, pred: &Ref) -> Row {
    if r.0 == b'C' {
        Row::c(r.1, pred.1)
    } else {
        Row::m(r.0, [r.1, r.2, r.3, pred.1, pred.2, pred.3])
    }
}

/// Resolve every installed mod built against a source of pack X; patch
/// rows_by_src in place. x_remaps: {S: remap S__X} (X itself maps by
/// identity). truth: {S: official S__Y} for scoring.
#[allow(clippy::too_many_arguments)]
pub fn check_mods(m: &Matcher, x_key: &str, y_key: &str, x_remaps: &BTreeMap<String, PathBuf>, rows_by_src: &mut BTreeMap<String, Rows>, truth: Option<&BTreeMap<String, PathBuf>>, mods: &[Mod], log: &Log) -> Result<Vec<ModReport>, String> {
    let res = ModResolver::new(m);
    // per source: its map and its truth map (loaded once)
    let mut srcs: BTreeSet<String> = BTreeSet::new();
    for md in mods {
        if let Some(s) = md.source() {
            if s != y_key && (s == x_key || x_remaps.contains_key(&s)) {
                srcs.insert(s);
            }
        }
    }
    let loaded: Vec<(String, Option<Arc<SrcMap>>, Option<Arc<SrcMap>>)> = srcs
        .par_iter()
        .map(|s| -> Result<_, String> {
            let sm = if s == x_key { None } else { Some(Arc::new(SrcMap::load(&x_remaps[s])?)) };
            let gt = match truth.and_then(|t| t.get(s)) {
                Some(p) => Some(Arc::new(SrcMap::load(p)?)),
                None => None,
            };
            Ok((s.clone(), sm, gt))
        })
        .collect::<Result<_, _>>()?;
    let maps: FxMap<&str, (Option<Arc<SrcMap>>, Option<Arc<SrcMap>>)> = loaded.iter().map(|(s, a, b)| (s.as_str(), (a.clone(), b.clone()))).collect();

    // resolution of each mod does not depend on the rows: do it in parallel
    struct Prep {
        refs: BTreeSet<Ref>,
        tx: BTreeMap<Ref, Option<Ref>>,
        kept: BTreeMap<Ref, Ref>,
        dec: BTreeMap<Ref, Decision>,
    }
    let todo: Vec<(&Mod, String)> = mods.iter().filter_map(|md| md.source().filter(|s| srcs.contains(s)).map(|s| (md, s))).collect();
    let preps: Vec<Prep> = todo
        .par_iter()
        .map(|(md, s)| -> Result<Prep, String> {
            let sm = maps[s.as_str()].0.as_deref();
            let has = |c: Sym| match sm {
                None => m.a.has(c),
                Some(sm) => sm.r.cls.contains_key(&c),
            };
            let cons = mod_constraints(md);
            let mut refs = mod_refs(md, &has)?;
            refs.extend(cons.iter().map(|c| c.1).filter(|i| has(i.1)));
            let mut tx: BTreeMap<Ref, Option<Ref>> = BTreeMap::new();
            let mut kept: BTreeMap<Ref, Ref> = BTreeMap::new();
            match sm {
                None => tx.extend(refs.iter().map(|r| (*r, Some(*r)))),
                Some(sm) => {
                    for r in &refs {
                        let v = sm.to_x(r, true);
                        // no row anywhere in the owner's hierarchy: the official map treats it as a
                        // libs/JDK member that keeps its name; BML does the same
                        if let Some(v) = v.filter(|_| r.0 != b'C' && sm.to_x(r, false).is_none()) {
                            kept.insert(*r, v);
                            tx.insert(*r, None);
                        } else {
                            tx.insert(*r, v);
                        }
                    }
                }
            }
            let mut xrefs: BTreeSet<Ref> = tx.values().flatten().copied().collect();
            xrefs.extend(kept.values().copied());
            let xcons: Vec<(Ref, Ref)> = cons
                .iter()
                .filter_map(|(a, b)| Some(((*tx.get(a)?)?, (*tx.get(b)?)?)))
                .collect();
            let dec = res.resolve(&xrefs, &xcons);
            Ok(Prep { refs, tx, kept, dec })
        })
        .collect::<Result<_, _>>()?;

    let mut out = Vec::new();
    let mut by_src: FxMap<String, IMap<RowKey, Option<(Row, f64)>>> = FxMap::default();
    for ((md, s), p) in todo.iter().zip(preps) {
        let (_, gt) = &maps[s.as_str()];
        let rows = by_src.entry(s.clone()).or_insert_with(|| {
            rows_by_src.get(s).map(|v| v.iter().map(|(r, c)| (row_key(r), Some((*r, *c)))).collect()).unwrap_or_default()
        });
        // the official answer as BML finds it: the owner's row, else an ancestor's (H rows)
        let official = |r: &Ref| -> Option<Option<Ref>> {
            let g = gt.as_ref()?;
            Some(if r.0 == b'C' { g.r.cls.get(&r.1).map(|&c| cref(c)) } else { g.to_x(r, false) })
        };
        let mut rep = ModReport { id: md.id.clone(), source: s.clone(), ..Default::default() };
        for &k in ["accepted", "flagged"].iter() {
            rep.st.insert(k, 0);
        }
        if gt.is_some() {
            for k in ["ok", "wrong", "unscored", "true_flag", "false_flag"] {
                rep.st.insert(k, 0);
            }
        }
        for r in &p.refs {
            // a re-packed jar of X's build: a row the overlay kept as it is stays
            if m.same && r.0 != b'C' {
                if let Some(Some((row, _))) = rows.get(&ref_key(r)) {
                    if fits(m, row.f[1], (row.f[3], row.kind, row.f[4], row.f[5])) {
                        rep.inc("accepted");
                        continue;
                    }
                }
            }
            let v = p.tx[r];
            let d: Option<Decision>;
            if let Some(&kv) = p.kept.get(r) {
                // kept name: it must still be there in Y, if X declares it in bitwig.jar
                let (k, xo, n, xd) = kv;
                let bo = m.cm.get(&xo).map(|v| v.0);
                let bd = m.b_desc(xd);
                if let (Some(bo), Some(bd)) = (bo, bd) {
                    if m.b.resolve(bo, (k, n, bd)).is_some() {
                        continue;
                    }
                }
                if m.a.resolve(xo, (k, n, xd)).is_none() {
                    if !m.a.has(xo) || real_member_name(n.as_str()) {
                        continue; // libs/JDK member: BML keeps the name
                    }
                    // the mod's source build has it, X doesn't (newer member): take the one new member of Y
                    // with that descriptor named like the owner's other same-named members, else flag it
                    let newm: Vec<_> = bo
                        .and_then(|bo| m.b.classes.get(&bo).map(|c| (bo, c)))
                        .map(|(bo, c)| c.members.keys().filter(|kk| kk.0 == k && Some(kk.2) == bd && !m.rmm.contains_key(&(bo, **kk))).copied().collect())
                        .unwrap_or_default();
                    let sib: BTreeSet<Sym> = rows
                        .values()
                        .flatten()
                        .filter(|(row, _)| row.kind == k && row.f[0] == r.1 && row.f[1] == n)
                        .map(|(row, _)| row.f[4])
                        .collect();
                    let hit: Vec<_> = newm.iter().filter(|kk| sib.contains(&kk.1)).collect();
                    if hit.len() == 1 {
                        d = Some(Decision { accept: true, pred: Some((k, bo.unwrap(), hit[0].1, bd.unwrap())), conf: 0.9, how: "new member".into(), reason: String::new(), body_sim: None });
                    } else {
                        rep.inc("flagged");
                        let names: Vec<&str> = newm.iter().take(5).map(|kk| kk.1.as_str()).collect();
                        let mut why = format!(
                            "not in {} (member newer than the source pack); new {} members of that shape in target: {}",
                            x_key,
                            bo.map_or("None".to_string(), |b| b.to_string()),
                            if names.is_empty() { "none".to_string() } else { names.join(" ") }
                        );
                        if let Some(t) = official(r) {
                            rep.inc(if t.is_some() { "false_flag" } else { "true_flag" });
                            why += &format!(" [official: {}]", t.map_or("no row, really changed".into(), |t| ref_str(&(t.0, t.1, t.2, t.3))[2..].to_string()));
                        }
                        rep.flags.push((ref_str(r), why));
                        continue;
                    }
                } else {
                    // X declares it under that name but Y renamed it: carry the X member like any other ref
                    let dd = p.dec.get(&kv);
                    match dd {
                        Some(dd) if dd.accept && dd.how != "kept-name" && dd.how != "outside bitwig.jar" => d = Some(dd.clone()),
                        _ => {
                            rep.inc("flagged");
                            rep.flags.push((ref_str(r), "kept-name member gone in target".into()));
                            continue;
                        }
                    }
                }
            } else {
                d = v.and_then(|v| p.dec.get(&v).cloned());
            }
            if let Some(dd) = &d {
                if r.0 != b'C' && (dd.how == "kept-name" || dd.how == "outside bitwig.jar") {
                    continue;
                }
            }
            let key = ref_key(r);
            let Some(d) = d else {
                rep.inc("flagged");
                rep.flags.push((ref_str(r), "not in source map".into()));
                if let Some(e) = rows.get_mut(&key) {
                    *e = None;
                }
                continue;
            };
            let pred = d.pred.unwrap_or(*r);
            // never accept a member the target jar does not have
            if d.accept && pred.0 != b'C' && m.b.has(pred.1) && m.b.resolve(pred.1, (pred.0, pred.2, pred.3)).is_none() {
                rep.inc("flagged");
                rep.flags.push((ref_str(r), format!("target member missing ({})", ref_str(&pred))));
                if let Some(e) = rows.get_mut(&key) {
                    *e = None;
                }
                continue;
            }
            if d.accept {
                rep.inc("accepted");
                let new = row_of(r, &pred);
                rep.accepted.push((ref_str(r), ref_str(&pred)[2..].to_string(), d.how.clone()));
                rows.insert(key, Some((new, d.conf.max(0.9))));
                if let Some(t) = official(r) {
                    match t {
                        None if r.0 != b'C' && gt.as_ref().unwrap().r.cls.contains_key(&r.1) => rep.inc("unscored"),
                        None => rep.inc("unscored"),
                        Some(t) => {
                            let ok = if r.0 == b'C' { t.1 == pred.1 } else { t.1 == pred.1 && t.2 == pred.2 && t.3 == pred.3 };
                            rep.inc(if ok { "ok" } else { "wrong" });
                            if !ok && rep.flags.len() < 40 {
                                rep.flags.push((ref_str(r), format!("WRONG vs official: got {}, official {} (how {})", ref_str(&pred), ref_str(&t), d.how)));
                            }
                        }
                    }
                }
            } else {
                rep.inc("flagged");
                let mut why = d.reason.clone();
                if let Some(t) = official(r) {
                    rep.inc(if t.is_some() { "false_flag" } else { "true_flag" });
                    why += &format!(" [official: {}]", t.map_or("no row, really changed".into(), |t| ref_str(&t)[2..].to_string()));
                }
                rep.flags.push((ref_str(r), why));
                if let Some(e) = rows.get_mut(&key) {
                    *e = None;
                }
            }
        }
        let extra = if gt.is_some() {
            format!(
                "  (vs official: ok {} wrong {} unscored {}, flags confirmed {} false {})",
                rep.get("ok"),
                rep.get("wrong"),
                rep.get("unscored"),
                rep.get("true_flag"),
                rep.get("false_flag")
            )
        } else {
            String::new()
        };
        log.say(&format!("  mod {:<38} [{}] accepted {:>4} flagged {:>3}{}", rep.id, s, rep.get("accepted"), rep.get("flagged"), extra));
        for (r, why) in rep.flags.iter().take(6) {
            log.say(&format!("      {}: {}", r, why));
        }
        out.push(rep);
    }
    for (s, rows) in by_src {
        rows_by_src.insert(s, rows.into_values().flatten().collect());
    }
    Ok(out)
}

pub struct StepOut {
    pub pack: Pack,
    pub mods: Vec<ModReport>,
    pub score: BTreeMap<String, Value>,
}

/// One link of the chain: X's remaps carried to Y, mods checked, pack written.
/// `pack_id` None: "<y_key>-auto1". x_key == y_key (a re-packed jar of X's build): X's remaps go through the match, no X__X.
#[allow(clippy::too_many_arguments)]
pub fn step(m: &Matcher, x_key: &str, x_remaps: &BTreeMap<String, PathBuf>, y_key: &str, y_sha: &str, out_dir: &Path, builds: &[Value], truth: Option<&BTreeMap<String, PathBuf>>, mods: &[Mod], confidence: bool, pack_id: Option<&str>, log: &Log) -> Result<StepOut, String> {
    let srcs: Vec<(&String, &PathBuf)> = x_remaps.iter().filter(|(s, _)| s.as_str() != y_key).collect();
    let same = m.same;
    let composed: Vec<Result<(String, Rows), String>> = srcs
        .par_iter()
        .map(|(s, p)| remap::read(p).map(|r| ((*s).clone(), if same { overlay(&r, m).0 } else { compose(&r, m) })))
        .collect();
    let mut rows: BTreeMap<String, Rows> = BTreeMap::new();
    if x_key != y_key {
        rows.insert(x_key.to_string(), direct_rows(m));
    }
    for c in composed {
        let (s, r) = c?;
        rows.insert(s, r);
    }
    log.stage("mods", 70.0, "checking installed mods");
    let mreps = check_mods(m, x_key, y_key, x_remaps, &mut rows, truth, mods, log)?;
    log.stage("write", 85.0, "writing the pack");
    let id = pack_id.map_or_else(|| format!("{}-auto1", y_key), str::to_string);
    let pack = Pack::write(&out_dir.join(&id), &id, y_key, y_sha, builds, &rows, MIN_CONF, confidence)?;
    let mut score = BTreeMap::new();
    if let Some(truth) = truth {
        let items: Vec<(&String, &PathBuf)> = truth.iter().filter(|(s, _)| rows.contains_key(*s)).collect();
        let scored: Vec<Result<(String, [(char, remap::Score); 3]), String>> =
            items.par_iter().map(|(s, p)| remap::read(p).map(|gt| ((*s).clone(), score_rows(&rows[*s], &gt, MIN_CONF)))).collect();
        for sc in scored {
            let (s, sc) = sc?;
            log.say(&format!(
                "  {}__{} vs official: {}",
                s,
                y_key,
                sc.iter().map(|(k, v)| format!("{} P {:.4} R {:.4}", k, v.precision, v.recall)).collect::<Vec<_>>().join("  ")
            ));
            let mut o = serde_json::Map::new();
            for (k, v) in sc {
                o.insert(k.to_string(), v.json());
            }
            score.insert(s, Value::Object(o));
        }
    }
    Ok(StepOut { pack, mods: mreps, score })
}

pub fn build_entry(key: &str, sha: &str) -> Value {
    let plat = key.split('-').next().unwrap_or("");
    // BML matches a mod's built_against architecture too: macOS builds are universal, the others x64
    json!({"build_key": key, "bitwig_version": key.split_once('-').map_or("", |x| x.1), "platform": plat,
        "architecture": if plat == "macos" { "universal" } else { "x64" }, "bitwig_jar_sha256": sha})
}

pub fn load_jar_model(path: &Path, key: &str) -> Result<Model, String> {
    Model::from_jar(path, key, true)
}

/// builds: [(key, jar)] in order; start_pack: pack of builds[0].
/// official: {key: pack dir} for scoring and branch starts.
/// branches: [(label, start pack dir, keys)].
#[allow(clippy::too_many_arguments)]
pub fn run(builds: &[(String, PathBuf)], start_pack: &Path, out_dir: &Path, official: &BTreeMap<String, PathBuf>, branches: &[(String, PathBuf, Vec<String>)], mods: &[Mod], confidence: bool, log: &Log) -> Result<Vec<Value>, String> {
    std::fs::create_dir_all(out_dir).map_err(|e| e.to_string())?;
    let jars: BTreeMap<&str, &PathBuf> = builds.iter().map(|(k, j)| (k.as_str(), j)).collect();
    let mut chains: Vec<(String, PathBuf, Vec<String>)> = vec![("chain".into(), start_pack.into(), builds.iter().map(|b| b.0.clone()).collect())];
    chains.extend(branches.iter().cloned());
    let shas: Vec<Result<(String, String), String>> = builds.par_iter().map(|(k, j)| sha256_file(j).map(|h| (k.clone(), h))).collect();
    let mut known: BTreeMap<String, Value> = BTreeMap::new();
    let mut sha_of: BTreeMap<String, String> = BTreeMap::new();
    for r in shas {
        let (k, h) = r?;
        known.insert(k.clone(), build_entry(&k, &h));
        sha_of.insert(k, h);
    }
    let mut packs: BTreeMap<(String, String), Pack> = BTreeMap::new();
    let mut pairs: Vec<(String, String)> = Vec::new();
    for (label, sp, keys) in &chains {
        packs.insert((label.clone(), keys[0].clone()), Pack::open(sp)?);
        for w in keys.windows(2) {
            let p = (w[0].clone(), w[1].clone());
            if !pairs.contains(&p) {
                pairs.push(p);
            }
        }
    }
    let mut report: Vec<Value> = Vec::new();
    let mut models: BTreeMap<String, Arc<Model>> = BTreeMap::new();
    let quiet = |s: &str| if std::env::var_os("AUTOMAP_DEBUG").is_some() { eprintln!("  {}", s) };
    for (pi, (x, y)) in pairs.iter().enumerate() {
        models.retain(|k, _| k == x || k == y);
        let need: Vec<&String> = [x, y].into_iter().filter(|k| !models.contains_key(*k)).collect();
        let loaded: Vec<Result<(String, Model), String>> = need
            .par_iter()
            .map(|k| {
                let j = jars.get(k.as_str()).ok_or(format!("no jar for {}", k))?;
                load_jar_model(j, k).map(|m| ((*k).clone(), m))
            })
            .collect();
        for l in loaded {
            let (k, md) = l?;
            models.insert(k, Arc::new(md));
        }
        let t0 = std::time::Instant::now();
        let (ma, mb) = (models[x].clone(), models[y].clone());
        let m = Matcher::new(&ma, &mb, &quiet).run(100);
        log.say(&format!(
            "== {} -> {}: matched {}/{} classes, {} members in {:.1}s",
            x,
            y,
            m.cm.len(),
            ma.classes.len(),
            m.mm.len(),
            t0.elapsed().as_secs_f64()
        ));
        log.stage("match", 100.0 * (pi as f64 + 0.3) / pairs.len() as f64, &format!("{} -> {}", x, y));
        for (label, _, keys) in &chains {
            let Some(ix) = keys.iter().position(|k| k == x) else { continue };
            if keys.get(ix + 1) != Some(y) || !packs.contains_key(&(label.clone(), x.clone())) {
                continue;
            }
            log.say(&format!("-- {}", label));
            let xp = &packs[&(label.clone(), x.clone())];
            for bb in &xp.builds {
                if let Some(k) = bb.get("build_key").and_then(|v| v.as_str()) {
                    known.entry(k.to_string()).or_insert_with(|| bb.clone());
                }
            }
            let mut srcs: BTreeSet<&String> = xp.remaps.keys().collect();
            srcs.insert(x);
            let mut bl: Vec<Value> = Vec::new();
            for s in srcs.into_iter().filter(|s| *s != y) {
                bl.push(known.get(s).cloned().ok_or(format!("build {} not in any builds.json", s))?);
            }
            bl.push(known[y].clone());
            let truth = match official.get(y) {
                Some(p) => Some(Pack::open(p)?.remaps),
                None => None,
            };
            let so = step(&m, x, &xp.remaps.clone(), y, &sha_of[y], &out_dir.join(label), &bl, truth.as_ref(), mods, confidence, None, log)?;
            report.push(json!({"chain": label, "step": format!("{}->{}", x, y), "classes": m.cm.len(), "classes_a": ma.classes.len(),
                "members": m.mm.len(), "mods": so.mods.iter().map(|r| r.json(false)).collect::<Vec<_>>(), "score": so.score,
                "seconds": t0.elapsed().as_secs_f64().round()}));
            packs.insert((label.clone(), y.clone()), so.pack);
            write_json(&out_dir.join("chain-report.json"), &Value::Array(report.clone()))?;
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sym::intern;
    #[test]
    fn pack_roundtrip() {
        let dir = std::env::temp_dir().join(format!("automap-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let i = intern;
        let rows: Rows = vec![
            (Row::h(i("ab"), i("java/lang/Object")), 1.0),
            (Row::c(i("ab"), i("cd")), 0.9),
            (Row::c(i("ef"), i("gh")), 0.3), // below MIN_CONF: left out
            (Row::m(b'M', [i("ab"), i("go"), i("(Lab;)V"), i("cd"), i("zz"), i("(Lcd;)V")]), 0.95),
        ];
        let mut by = BTreeMap::new();
        by.insert("macos-6.1.4".to_string(), rows);
        let builds = vec![build_entry("macos-6.1.4", "aa"), build_entry("macos-6.1.7", "bb")];
        let p = Pack::write(&dir.join("macos-6.1.7-auto1"), "macos-6.1.7-auto1", "macos-6.1.7", "bb", &builds, &by, MIN_CONF, true).unwrap();
        let f = &p.remaps["macos-6.1.4"];
        assert!(f.ends_with("remap/macos-6.1.4__macos-6.1.7.tsv.gz"));
        let mut lines = Vec::new();
        crate::remap::for_each_row(f, |r| lines.push(r.join("\t"))).unwrap();
        assert_eq!(lines, vec!["H\tab\tjava/lang/Object", "C\tab\tcd", "M\tab\tgo\t(Lab;)V\tcd\tzz\t(Lcd;)V"]);
        let meta: Value = serde_json::from_str(&std::fs::read_to_string(p.path.join("map.json")).unwrap()).unwrap();
        assert_eq!(meta["format"], FORMAT);
        assert_eq!(meta["target_build_key"], "macos-6.1.7");
        for (rel, h) in meta["file_sha256"].as_object().unwrap() {
            assert_eq!(&crate::util::sha256_file(&p.path.join(rel)).unwrap(), h.as_str().unwrap());
        }
        assert_eq!(meta["file_sha256"].as_object().unwrap().len(), 2);
        assert_eq!(p.builds.len(), 2);
        assert!(dir.join("macos-6.1.7-auto1.confidence.tsv.gz").exists());
        let sm = SrcMap::load(f).unwrap();
        assert_eq!(sm.to_x(&(b'C', i("ab"), i(""), i("")), false), Some((b'C', i("cd"), i(""), i(""))));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
