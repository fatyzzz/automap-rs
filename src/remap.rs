//! Remap files (BML `*.tsv.gz`): reading, writing, composing a human remap
//! with a match, and scoring (port of evaluate.py).
use crate::matcher::Matcher;
use crate::model::{desc_spans, map_desc};
use crate::sym::{intern, FxMap, IMap, Sym};
use flate2::read::MultiGzDecoder;
use flate2::write::GzEncoder;
use flate2::Compression;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;

/// One remap row. H: [child, parent]; C: [source, target];
/// F/M: [owner, name, desc, target owner, target name, target desc].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Row {
    pub kind: u8,
    pub f: [Sym; 6],
}

impl Row {
    pub fn h(c: Sym, p: Sym) -> Row {
        let e = crate::sym::empty();
        Row { kind: b'H', f: [c, p, e, e, e, e] }
    }
    pub fn c(s: Sym, t: Sym) -> Row {
        let e = crate::sym::empty();
        Row { kind: b'C', f: [s, t, e, e, e, e] }
    }
    pub fn m(kind: u8, f: [Sym; 6]) -> Row {
        Row { kind, f }
    }
    pub fn fields(&self) -> &[Sym] {
        match self.kind {
            b'H' | b'C' => &self.f[..2],
            _ => &self.f,
        }
    }
    pub fn write_tsv(&self, out: &mut Vec<u8>) {
        out.push(self.kind);
        for s in self.fields() {
            out.push(b'\t');
            out.extend_from_slice(s.as_str().as_bytes());
        }
    }
}

pub type Rows = Vec<(Row, f64)>;
pub type MemKey = (Sym, u8, Sym, Sym); // owner, kind, name, desc

pub fn for_each_row(path: &Path, mut f: impl FnMut(&[&str])) -> Result<(), String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {}", path.display(), e))?;
    let mut r = BufReader::with_capacity(1 << 20, MultiGzDecoder::new(BufReader::with_capacity(1 << 20, file)));
    let mut line = String::new();
    loop {
        line.clear();
        let n = r.read_line(&mut line).map_err(|e| format!("{}: {}", path.display(), e))?;
        if n == 0 {
            break;
        }
        let l = line.strip_suffix('\n').unwrap_or(&line);
        let cols: Vec<&str> = l.split('\t').collect();
        f(&cols);
    }
    Ok(())
}

pub struct Remap {
    pub cls: IMap<Sym, Sym>,
    pub mem: IMap<MemKey, MemKey>,
    pub h: Vec<(Sym, Sym)>,
}

/// (classes {src: tgt}, members {(owner, kind, name, desc): (towner, kind, tname, tdesc)}, H rows).
pub fn read_remap(path: &Path) -> Result<(IMap<Sym, Sym>, IMap<MemKey, MemKey>, Vec<(Sym, Sym)>), String> {
    let mut cls = IMap::default();
    let mut mem = IMap::default();
    let mut h = Vec::new();
    for_each_row(path, |r| match r[0] {
        "C" if r.len() >= 3 => {
            cls.insert(intern(r[1]), intern(r[2]));
        }
        "F" | "M" if r.len() >= 7 => {
            let k = r[0].as_bytes()[0];
            mem.insert((intern(r[1]), k, intern(r[2]), intern(r[3])), (intern(r[4]), k, intern(r[5]), intern(r[6])));
        }
        "H" if r.len() >= 3 => h.push((intern(r[1]), intern(r[2]))),
        _ => {}
    })?;
    Ok((cls, mem, h))
}

pub fn read(path: &Path) -> Result<Remap, String> {
    let (cls, mem, h) = read_remap(path)?;
    Ok(Remap { cls, mem, h })
}

/// Translate a descriptor with a class map; None if a class of `known`
/// (a Bitwig class) has no mapping.
pub fn translate_desc(desc: Sym, cmap: &impl Fn(Sym) -> Option<Sym>, known: &impl Fn(Sym) -> bool) -> Option<Sym> {
    if desc_spans(desc.as_str()).is_empty() {
        return Some(desc);
    }
    let mut changed = false;
    let out = map_desc(desc.as_str(), |n| {
        let s = intern(n);
        match cmap(s) {
            Some(t) => {
                changed |= t != s;
                Some(Some(t))
            }
            None if known(s) => None,
            None => Some(None),
        }
    })?;
    Some(if changed { intern(&out) } else { desc })
}

/// Rows of human remap S->A pushed through match A->B: an S->B remap.
/// H rows are copied (they describe S).
pub fn compose(r: &Remap, m: &Matcher) -> Rows {
    let cmap = |x: Sym| m.cm.get(&x).map(|v| v.0);
    let known = |x: Sym| m.a.has(x);
    let mut rows: Rows = r.h.iter().map(|&(s, p)| (Row::h(s, p), 1.0)).collect();
    for (&s, &x) in &r.cls {
        if let Some(&(y, c, _)) = m.cm.get(&x) {
            rows.push((Row::c(s, y), c));
        }
    }
    for (&(so, k, sn, sd), &(xo, _, xn, xd)) in &r.mem {
        let Some(ro) = m.a.resolve(xo, (k, xn, xd)) else { continue };
        let Some(&(yo, oc, _)) = m.cm.get(&xo) else { continue };
        let Some(&((_, bk), c, _)) = m.mm.get(&ro) else { continue };
        let Some(td) = translate_desc(xd, &cmap, &known) else { continue };
        rows.push((Row::m(k, [so, sn, sd, yo, bk.1, td]), c.min(oc)));
    }
    rows
}

/// The X__Y remap straight from the match (declaring and alias owners).
pub fn direct_rows(m: &Matcher) -> Rows {
    let cmap = |x: Sym| m.cm.get(&x).map(|v| v.0);
    let known = |x: Sym| m.a.has(x);
    let mut rows = Rows::new();
    let mut names: Vec<Sym> = m.a.classes.keys().copied().collect();
    names.sort();
    for n in names {
        let c = &m.a.classes[&n];
        let mut ps = c.parents.clone();
        ps.sort();
        rows.extend(ps.into_iter().map(|p| (Row::h(n, p), 1.0)));
        if let Some(&(y, conf, _)) = m.cm.get(&n) {
            rows.push((Row::c(n, y), conf));
        }
    }
    for (&(ro, k), &((_, bk), c, _)) in &m.mm {
        let Some(td) = translate_desc(k.2, &cmap, &known) else { continue };
        let mut owners = vec![ro];
        if let Some(v) = m.a.mentions.get(&(ro, k)) {
            let mut v = v.clone();
            v.sort();
            owners.extend(v);
        }
        for o in owners {
            if let Some(&(y, oc, _)) = m.cm.get(&o) {
                rows.push((Row::m(k.0, [o, k.1, k.2, y, bk.1, td]), c.min(oc)));
            }
        }
    }
    rows
}

/// Gzip a remap (rows with confidence >= min_conf); returns the file's sha256.
pub fn write_remap(rows: &Rows, path: &Path, min_conf: f64) -> Result<String, String> {
    let mut buf = Vec::with_capacity(rows.len() * 64);
    for (r, c) in rows {
        if *c >= min_conf {
            r.write_tsv(&mut buf);
            buf.push(b'\n');
        }
    }
    let mut gz = GzEncoder::new(Vec::with_capacity(buf.len() / 6), Compression::new(6));
    gz.write_all(&buf).map_err(|e| e.to_string())?;
    let data = gz.finish().map_err(|e| e.to_string())?;
    std::fs::write(path, &data).map_err(|e| format!("{}: {}", path.display(), e))?;
    Ok(crate::util::sha256_bytes(&data))
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Score {
    pub tp: usize,
    pub fp: usize,
    pub extra: usize,
    pub truth: usize,
    pub precision: f64,
    pub precision_vs_rows: f64,
    pub recall: f64,
}

impl Score {
    pub fn json(&self) -> serde_json::Value {
        serde_json::json!({"tp": self.tp, "fp": self.fp, "extra": self.extra, "truth": self.truth,
            "precision": self.precision, "precision_vs_rows": self.precision_vs_rows, "recall": self.recall})
    }
}

/// items: (prediction == truth, truth exists, confidence), predictions only; plus n_truth.
fn score(items: &[(bool, bool, f64)], n_truth: usize, th: f64) -> Score {
    let (mut tp, mut fp, mut extra) = (0, 0, 0);
    for &(ok, has_t, c) in items {
        if c < th {
            continue;
        }
        if ok {
            tp += 1;
        } else {
            fp += 1;
            extra += (!has_t) as usize;
        }
    }
    let div = |a: usize, b: usize| if b > 0 { a as f64 / b as f64 } else { 0.0 };
    Score { tp, fp, extra, truth: n_truth, precision: div(tp, tp + fp), precision_vs_rows: div(tp, tp + fp - extra), recall: div(tp, n_truth) }
}

/// P/R of rows against a real remap, per row kind (alias rows included), at `th`.
pub fn score_rows(rows: &Rows, gt: &Remap, th: f64) -> [(char, Score); 3] {
    let mut got_c: IMap<Sym, (Sym, f64)> = IMap::default();
    let mut got_m: [IMap<MemKey, ([Sym; 3], f64)>; 2] = Default::default();
    for (r, c) in rows {
        match r.kind {
            b'C' => {
                got_c.insert(r.f[0], (r.f[1], *c));
            }
            b'F' | b'M' => {
                let i = (r.kind == b'M') as usize;
                got_m[i].insert((r.f[0], r.kind, r.f[1], r.f[2]), ([r.f[3], r.f[4], r.f[5]], *c));
            }
            _ => {}
        }
    }
    // C
    let mut items = Vec::new();
    for (k, (p, c)) in &got_c {
        let t = gt.cls.get(k);
        items.push((t == Some(p), t.is_some(), *c));
    }
    let sc = score(&items, gt.cls.len(), th);
    let mut out = [('C', sc), ('F', Score::default()), ('M', Score::default())];
    for (i, kind) in [b'F', b'M'].into_iter().enumerate() {
        let mut items = Vec::new();
        let mut n_truth = 0;
        let mut found: FxMap<MemKey, ()> = FxMap::default();
        for (k, (p, c)) in &got_m[i] {
            let t = gt.mem.get(k);
            if t.is_some() {
                found.insert(*k, ());
            }
            let ok = t.is_some_and(|t| [t.0, t.2, t.3] == *p);
            items.push((ok, t.is_some(), *c));
        }
        for k in gt.mem.keys() {
            if k.1 == kind {
                n_truth += 1;
            }
        }
        let _ = found;
        out[i + 1] = (kind as char, score(&items, n_truth, th));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn score_counts() {
        let items = [(true, true, 0.9), (false, true, 0.9), (false, false, 0.7), (true, true, 0.3)];
        let s = score(&items, 5, 0.5);
        assert_eq!((s.tp, s.fp, s.extra, s.truth), (1, 2, 1, 5));
        assert!((s.precision_vs_rows - 0.5).abs() < 1e-12);
    }
}
