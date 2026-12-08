//! Match the classes and root members of two Models (port of match.py).
//!
//! Rounds, repeated until nothing new is matched: exact fingerprints, members
//! of matched class pairs, propagation (descriptor / call-list votes), and
//! IDF-weighted similarity. Feature strings are never built: they are hashed
//! piece by piece (`StrHash`), so equal strings give equal hashes.
use crate::model::{desc_spans, map_desc, package, real_class_name, real_member_name, Cls, Key, MRef, MemId, Member, Model};
use crate::sym::{intern, FxMap, FxSet, IMap, StrHash, Sym};
use rayon::prelude::*;

pub type How = &'static str;

/// Number of arguments of a method descriptor.
pub fn arity(desc: &str) -> usize {
    let b = desc.as_bytes();
    let end = desc.find(')').unwrap_or(b.len());
    let (mut i, mut n) = (1, 0);
    while i < end {
        while i < end && b[i] == b'[' {
            i += 1;
        }
        if i < end && b[i] == b'L' {
            i += b[i..].iter().position(|&c| c == b';').map_or(end - i, |j| j + 1);
        } else {
            i += 1;
        }
        n += 1;
    }
    n
}

/// Feature multiset in first-seen order (Python Counter insertion order).
#[derive(Default, Clone)]
pub struct Feat {
    pub ord: Vec<(u64, u32)>,
    pub sorted: Vec<(u64, u32)>,
}

impl Feat {
    fn from_hashes(hs: Vec<u64>) -> Feat {
        let mut ord: Vec<(u64, u32)> = Vec::with_capacity(hs.len());
        let mut pos: FxMap<u64, usize> = FxMap::default();
        for h in hs {
            match pos.get(&h) {
                Some(&i) => ord[i].1 += 1,
                None => {
                    pos.insert(h, ord.len());
                    ord.push((h, 1));
                }
            }
        }
        let mut sorted = ord.clone();
        sorted.sort_unstable();
        Feat { ord, sorted }
    }
    fn key(&self) -> u64 {
        let mut h = StrHash::new();
        for (k, v) in &self.sorted {
            h.bytes(&k.to_le_bytes());
            h.bytes(&v.to_le_bytes());
        }
        h.finish()
    }
}

/// Most common entry (first inserted wins ties), like Counter.most_common(1).
fn most_common<K: Copy>(c: &IMap<K, u32>) -> (K, u32) {
    let mut best: Option<(K, u32)> = None;
    for (k, &v) in c {
        if best.is_none_or(|b| v > b.1) {
            best = Some((*k, v));
        }
    }
    best.unwrap()
}

pub struct Matcher<'m> {
    pub a: &'m Model,
    pub b: &'m Model,
    pub cm: IMap<Sym, (Sym, f64, How)>,
    pub rcm: FxMap<Sym, Sym>,
    pub mm: IMap<MRef, (MRef, f64, How)>,
    pub rmm: FxMap<MRef, MRef>,
    pub code: bool,
    /// B is a re-packed jar of A's build (see same_build)
    pub same: bool,
    used: [FxMap<Sym, Vec<(Sym, MemId)>>; 2],
    names: [FxMap<Sym, Vec<(Sym, MemId)>>; 2],
    ovd: [FxMap<Sym, IMap<MRef, MemId>>; 2],
    log: &'m (dyn Fn(&str) + Sync),
}

#[derive(PartialEq, Clone, Copy)]
enum Tk {
    Plain,
    Known,
    Unknown,
}

impl<'m> Matcher<'m> {
    pub fn new(a: &'m Model, b: &'m Model, log: &'m (dyn Fn(&str) + Sync)) -> Self {
        let mut used: [FxMap<Sym, Vec<(Sym, MemId)>>; 2] = Default::default();
        let mut names: [FxMap<Sym, Vec<(Sym, MemId)>>; 2] = Default::default();
        let mut ovd: [FxMap<Sym, IMap<MRef, MemId>>; 2] = Default::default();
        for (side, mdl) in [a, b].into_iter().enumerate() {
            for (o, c) in &mdl.classes {
                for &i in c.members.values() {
                    let x = mdl.m(i);
                    let mut seen: Vec<&str> = Vec::new();
                    for t in crate::model::desc_types(x.desc.as_str()) {
                        if seen.contains(&t) {
                            continue;
                        }
                        seen.push(t);
                        let t = intern(t);
                        if mdl.has(t) && t != *o {
                            used[side].entry(t).or_default().push((*o, i));
                        }
                    }
                }
            }
            for ((o, k), cs) in &mdl.mentions {
                for c in cs {
                    names[side].entry(*c).or_default().push((*o, mdl.classes[o].members[k]));
                }
            }
            for (r, lst) in &mdl.overrides {
                for &(o, x) in lst {
                    ovd[side].entry(o).or_default().insert(*r, x);
                }
            }
        }
        Matcher {
            a,
            b,
            cm: IMap::default(),
            rcm: FxMap::default(),
            mm: IMap::default(),
            rmm: FxMap::default(),
            code: a.has_code && b.has_code,
            same: false,
            used,
            names,
            ovd,
            log,
        }
    }

    #[inline]
    pub fn mdl(&self, side: usize) -> &'m Model {
        if side == 0 {
            self.a
        } else {
            self.b
        }
    }

    // ---- tokens -------------------------------------------------------------
    fn tok_kind(&self, side: usize, t: Sym) -> Tk {
        if !self.mdl(side).has(t) {
            Tk::Plain
        } else if (side == 0 && self.cm.contains_key(&t)) || (side == 1 && self.rcm.contains_key(&t)) {
            Tk::Known
        } else {
            Tk::Unknown
        }
    }

    fn w_tok(&self, h: &mut StrHash, side: usize, t: Sym) {
        if !self.mdl(side).has(t) {
            h.str(t.as_str());
            return;
        }
        let a = if side == 0 { self.cm.contains_key(&t).then_some(t) } else { self.rcm.get(&t).copied() };
        match a {
            Some(a) => {
                h.byte(b'#');
                h.str(a.as_str());
            }
            None => {
                h.byte(b'?');
                h.str(package(t.as_str()));
            }
        }
    }

    fn w_nd(&self, h: &mut StrHash, side: usize, desc: &str) {
        let mut last = 0;
        for (s, e) in desc_spans(desc) {
            h.str(&desc[last..s]);
            self.w_tok(h, side, intern(&desc[s..e]));
            last = e;
        }
        h.str(&desc[last..]);
    }

    fn w_sig(&self, h: &mut StrHash, side: usize, x: &Member) {
        h.byte(x.kind);
        self.w_nd(h, side, x.desc.as_str());
        let n = x.name.as_str();
        if n.starts_with('<') || real_member_name(n) {
            h.byte(b' ');
            h.str(n);
        }
    }

    /// (hash, contains '?')
    fn sig(&self, side: usize, x: &Member) -> (u64, bool) {
        let mut h = StrHash::new();
        self.w_sig(&mut h, side, x);
        (h.finish(), h.q)
    }

    pub fn features(&self, side: usize, c: &Cls) -> Feat {
        let mdl = self.mdl(side);
        let mut hs = Vec::with_capacity(8 + c.members.len() * 2);
        let mut h = StrHash::new();
        h.str("P:");
        h.str(package(c.name.as_str()));
        hs.push(h.finish());
        for &p in &c.parents {
            let mut h = StrHash::new();
            h.str("S:");
            self.w_tok(&mut h, side, p);
            hs.push(h.finish());
        }
        for &i in c.members.values() {
            hs.push(self.sig(side, mdl.m(i)).0);
        }
        for (pre, tab) in [("U:", &self.used[side]), ("N:", &self.names[side])] {
            for &(o, i) in tab.get(&c.name).map_or(&[][..], |v| &v[..]) {
                if self.tok_kind(side, o) == Tk::Unknown {
                    continue;
                }
                let mut h = StrHash::new();
                h.str(pre);
                self.w_tok(&mut h, side, o);
                h.byte(b'.');
                self.w_sig(&mut h, side, mdl.m(i));
                hs.push(h.finish());
            }
        }
        if self.code {
            for s in &c.strings {
                let mut h = StrHash::new();
                h.str("s:");
                h.str(s.as_str());
                hs.push(h.finish());
            }
        }
        Feat::from_hashes(hs)
    }

    // ---- bookkeeping ----------------------------------------------------------
    pub fn add_class(&mut self, a: Sym, b: Sym, conf: f64, how: How) -> bool {
        if self.cm.contains_key(&a) || self.rcm.contains_key(&b) {
            return false;
        }
        self.cm.insert(a, (b, conf, how));
        self.rcm.insert(b, a);
        true
    }

    pub fn add_member(&mut self, ao: Sym, ak: Key, bo: Sym, bk: Key, conf: f64, how: How) -> bool {
        if self.mm.contains_key(&(ao, ak)) || self.rmm.contains_key(&(bo, bk)) || ak.0 != bk.0 {
            return false;
        }
        self.mm.insert((ao, ak), ((bo, bk), conf, how));
        self.rmm.insert((bo, bk), (ao, ak));
        true
    }

    // ---- passes ---------------------------------------------------------------
    /// B holds member k of class n: through n's hierarchy, or (an unobfuscated name) from a library parent B doesn't hold.
    pub fn b_has_member(&self, n: Sym, k: &Key) -> bool {
        let b = self.b;
        b.has(n)
            && (b.resolve(n, *k).is_some()
                || (real_member_name(k.1.as_str()) && self.b_lib_parent(n)))
    }

    /// Class n of B (or an ancestor) extends or implements a class outside B other than Object: a JDK/library type.
    pub fn b_lib_parent(&self, n: Sym) -> bool {
        let b = self.b;
        std::iter::once(n).chain(b.ancestors(n).iter().copied()).any(|c| b.classes[&c].parents.iter().any(|p| p.as_str() != "java/lang/Object" && !b.has(*p)))
    }

    /// The same build (a re-packed or patched jar of it): when nearly every class of A is in B under its own name with
    /// all its root members (name and descriptor), names were not reshuffled, so every same-named class and member is
    /// itself. The 90% gate keeps two different builds, where a small obfuscated class can coincide by chance, out.
    fn same_build(&mut self) {
        let a = self.a;
        // other platforms of one version share most names but reshuffle a few hundred classes: not the same build
        let plat = |m: &Model| m.label.split_once('-').map(|x| x.0.to_string());
        if plat(a).is_some() && plat(a) != plat(self.b) {
            return;
        }
        let whole = |n: &Sym, c: &Cls| self.b.has(*n) && c.members.keys().all(|k| self.b_has_member(*n, k));
        let same = a.classes.iter().filter(|(n, c)| whole(n, c)).count();
        if a.classes.is_empty() || same * 10 < a.classes.len() * 9 {
            return;
        }
        let keep: Vec<(Sym, f64, Vec<Key>)> = a
            .classes
            .iter()
            .filter(|(n, _)| self.b.has(**n))
            .map(|(&n, c)| (n, if whole(&n, c) { 1.0 } else { 0.9 }, c.members.keys().copied().filter(|k| self.b_has_member(n, k)).collect()))
            .collect();
        self.same = true;
        let (mut nc, mut nm) = (0, 0);
        for (n, conf, ks) in keep {
            nc += self.add_class(n, n, conf, "same-build") as usize;
            for k in ks {
                nm += self.add_member(n, k, n, k, 1.0, "same-build") as usize;
            }
        }
        (self.log)(&format!("same build: {} of {} classes whole, {} classes and {} members kept as they are", same, a.classes.len(), nc, nm));
    }

    fn anchors(&mut self) {
        let mut n = 0;
        for &name in self.a.classes.keys() {
            if real_class_name(name.as_str()) && self.b.has(name) {
                n += self.add_class(name, name, 1.0, "same-name") as usize;
            }
        }
        (self.log)(&format!("anchors: {} classes with unobfuscated names", n));
    }

    fn unmatched_feats(&self, side: usize) -> Vec<(Sym, Feat)> {
        let mdl = self.mdl(side);
        let todo: Vec<&Cls> = mdl
            .classes
            .values()
            .filter(|c| if side == 0 { !self.cm.contains_key(&c.name) } else { !self.rcm.contains_key(&c.name) })
            .collect();
        todo.par_iter().map(|c| (c.name, self.features(side, c))).collect()
    }

    fn exact_round(&mut self, twins: bool) -> usize {
        let mut fa: IMap<u64, Vec<Sym>> = IMap::default();
        let mut fb: FxMap<u64, Vec<Sym>> = FxMap::default();
        for (n, f) in self.unmatched_feats(0) {
            fa.entry(f.key()).or_default().push(n);
        }
        for (n, f) in self.unmatched_feats(1) {
            fb.entry(f.key()).or_default().push(n);
        }
        let mut n = 0;
        for (h, la) in &fa {
            let Some(lb) = fb.get(h) else { continue };
            if la.len() == 1 && lb.len() == 1 {
                n += self.add_class(la[0], lb[0], 0.95, "exact") as usize;
            } else if twins && la.len() * lb.len() <= 64 {
                n += self.split_twins(la, lb);
            }
        }
        n
    }

    /// Summed code similarity of what two classes implement.
    fn class_code(&self, a: Sym, b: Sym) -> f64 {
        let (ca, cb) = (&self.a.classes[&a], &self.b.classes[&b]);
        let mut gb: FxMap<u64, Vec<&Member>> = FxMap::default();
        for &i in cb.members.values() {
            let y = self.b.m(i);
            if y.ninsn > 0 {
                gb.entry(self.sig(1, y).0).or_default().push(y);
            }
        }
        let mut s = 0.0;
        for &i in ca.members.values() {
            let x = self.a.m(i);
            if x.ninsn == 0 {
                continue;
            }
            if let Some(ys) = gb.get(&self.sig(0, x).0) {
                s += ys.iter().map(|y| self.code_sim(x, y)).fold(f64::MIN, f64::max);
            }
        }
        if let (Some(ova), Some(ovb)) = (self.ovd[0].get(&a), self.ovd[1].get(&b)) {
            for (r, &x) in ova {
                if let Some(p) = self.mm.get(r) {
                    if let Some(&y) = ovb.get(&p.0) {
                        s += self.code_sim(self.a.m(x), self.b.m(y));
                    }
                }
            }
        }
        s
    }

    fn split_twins(&mut self, la: &[Sym], lb: &[Sym]) -> usize {
        if !self.code {
            return 0;
        }
        let s: Vec<Vec<f64>> = la.iter().map(|&x| lb.iter().map(|&y| self.class_code(x, y)).collect()).collect();
        let mut n = 0;
        for (i, &x) in la.iter().enumerate() {
            // max((S, y)): ties go to the larger name
            let j = (0..lb.len()).max_by(|&p, &q| s[i][p].total_cmp(&s[i][q]).then(lb[p].cmp(&lb[q]))).unwrap();
            let best = s[i][j];
            let rivals = (0..lb.len()).filter(|&q| q != j).map(|q| s[i][q]).chain((0..la.len()).filter(|&w| w != i).map(|w| s[w][j]));
            let r = rivals.fold(0.0f64, f64::max);
            if best > 0.0 && best - r >= 0.1 {
                n += self.add_class(x, lb[j], 0.8, "twin-code") as usize;
            }
        }
        n
    }

    fn member_round(&mut self, fin: bool) -> usize {
        let mut n = 0;
        let pairs: Vec<(Sym, Sym, f64)> = self.cm.iter().map(|(&a, &(b, c, _))| (a, b, c)).collect();
        for (ao, bo, cconf) in pairs {
            let (ca, cb) = (&self.a.classes[&ao], &self.b.classes[&bo]);
            let ua: Vec<Key> = ca.members.keys().filter(|k| !self.mm.contains_key(&(ao, **k))).copied().collect();
            let ub: Vec<Key> = cb.members.keys().filter(|k| !self.rmm.contains_key(&(bo, **k))).copied().collect();
            if !ua.is_empty() && !ub.is_empty() {
                let mut ga: IMap<u64, (bool, Vec<Key>)> = IMap::default();
                let mut gb: FxMap<u64, Vec<Key>> = FxMap::default();
                for k in ua {
                    let (h, q) = self.sig(0, self.a.m(ca.members[&k]));
                    ga.entry(h).or_insert((q, vec![])).1.push(k);
                }
                for k in ub {
                    gb.entry(self.sig(1, self.b.m(cb.members[&k])).0).or_default().push(k);
                }
                for (s, (q, la)) in &ga {
                    let Some(lb) = gb.get(s) else { continue };
                    if la.len() == 1 && lb.len() == 1 {
                        n += self.add_member(ao, la[0], bo, lb[0], cconf.min(if *q { 0.9 } else { 1.0 }), "sig") as usize;
                        continue;
                    }
                    let k = self.by_mentions(ao, la, bo, lb, cconf);
                    n += k;
                    if k > 0 {
                        continue;
                    }
                    if self.code {
                        n += self.by_code(ao, la, bo, lb, cconf);
                    } else if fin && la.len() == lb.len() {
                        // shortcut: no bytecode on one side -> same-signature twins are a guess
                        let (mut x, mut y) = (la.clone(), lb.clone());
                        x.sort();
                        y.sort();
                        for (x, y) in x.into_iter().zip(y) {
                            n += self.add_member(ao, x, bo, y, cconf / la.len() as f64, "guess") as usize;
                        }
                    }
                }
            }
            if fin {
                n += self.loose_members(ao, bo, cconf);
                n += self.kept_names(ao, bo, cconf);
            }
        }
        n
    }

    /// A descriptor in B's names, or None while a Bitwig class in it is unmatched.
    pub fn b_desc(&self, desc: Sym) -> Option<Sym> {
        if desc_spans(desc.as_str()).is_empty() {
            return Some(desc);
        }
        let s = map_desc(desc.as_str(), |t| {
            let t = intern(t);
            if !self.a.has(t) {
                return Some(None);
            }
            self.cm.get(&t).map(|v| Some(v.0))
        })?;
        Some(intern(&s))
    }

    fn kept_names(&mut self, ao: Sym, bo: Sym, cconf: f64) -> usize {
        let obj = intern("java/lang/Object");
        let outside = std::iter::once(bo)
            .chain(self.b.ancestors(bo).iter().copied())
            .any(|c| self.b.classes[&c].parents.iter().any(|&p| !self.b.has(p) && p != obj));
        if !outside {
            return 0;
        }
        let mut n = 0;
        let keys: Vec<Key> = self.a.classes[&ao].members.keys().copied().collect();
        for k in keys {
            if self.mm.contains_key(&(ao, k)) || k.1.as_str().starts_with('<') {
                continue;
            }
            let Some(d) = self.b_desc(k.2) else { continue };
            let kb = (k.0, k.1, d);
            if self.b.resolve(bo, kb).is_none() {
                let f = if real_member_name(k.1.as_str()) { 0.6 } else { 0.4 };
                n += self.add_member(ao, k, bo, kb, cconf * f, "kept-name") as usize;
            }
        }
        n
    }

    /// (sorted token hashes, any matched-class token)
    fn mention_key(&self, side: usize, owner: Sym, k: Key) -> (Vec<u64>, bool) {
        let mut v = Vec::new();
        let mut known = false;
        if let Some(os) = self.mdl(side).mentions.get(&(owner, k)) {
            for &o in os {
                let mut h = StrHash::new();
                self.w_tok(&mut h, side, o);
                v.push(h.finish());
                known |= self.tok_kind(side, o) == Tk::Known;
            }
        }
        v.sort_unstable();
        v.dedup();
        (v, known)
    }

    fn by_mentions(&mut self, ao: Sym, la: &[Key], bo: Sym, lb: &[Key], cconf: f64) -> usize {
        let mut ga: IMap<(Vec<u64>, bool), Vec<Key>> = IMap::default();
        let mut gb: FxMap<Vec<u64>, Vec<Key>> = FxMap::default();
        for &k in la {
            ga.entry(self.mention_key(0, ao, k)).or_default().push(k);
        }
        for &k in lb {
            gb.entry(self.mention_key(1, bo, k).0).or_default().push(k);
        }
        let mut n = 0;
        for ((s, known), xa) in &ga {
            let Some(xb) = gb.get(s) else { continue };
            if !s.is_empty() && xa.len() == 1 && xb.len() == 1 && *known {
                n += self.add_member(ao, xa[0], bo, xb[0], cconf * 0.9, "mentions") as usize;
            }
        }
        n
    }

    fn w_shape(&self, h: &mut StrHash, side: usize, k: Key) {
        let d = k.2.as_str();
        h.byte(k.0);
        if k.0 == b'F' {
            self.w_nd(h, side, d);
        } else {
            self.w_nd(h, side, d.split_once(')').map_or("", |x| x.1));
            h.byte(0);
            h.bytes(&(arity(d) as u32).to_le_bytes());
        }
    }

    fn loose_members(&mut self, ao: Sym, bo: Sym, cconf: f64) -> usize {
        let mut ga: IMap<u64, Vec<Key>> = IMap::default();
        let mut gb: FxMap<u64, Vec<Key>> = FxMap::default();
        for &k in self.a.classes[&ao].members.keys() {
            if !self.mm.contains_key(&(ao, k)) && !k.1.as_str().starts_with('<') {
                let mut h = StrHash::new();
                self.w_shape(&mut h, 0, k);
                ga.entry(h.finish()).or_default().push(k);
            }
        }
        for &k in self.b.classes[&bo].members.keys() {
            if !self.rmm.contains_key(&(bo, k)) && !k.1.as_str().starts_with('<') {
                let mut h = StrHash::new();
                self.w_shape(&mut h, 1, k);
                gb.entry(h.finish()).or_default().push(k);
            }
        }
        let mut n = 0;
        for (s, la) in &ga {
            if let Some(lb) = gb.get(s) {
                if la.len() == 1 && lb.len() == 1 {
                    n += self.add_member(ao, la[0], bo, lb[0], cconf * 0.6, "loose") as usize;
                }
            }
        }
        n
    }

    /// A call/field reference as a side-independent token hash.
    fn ref_tok(&self, side: usize, kind: u8, r: (Sym, Sym, Sym), op: Option<u8>) -> u64 {
        let (o, n, d) = r;
        let mdl = self.mdl(side);
        let mut h = StrHash::new();
        if let Some(op) = op {
            h.str(&op.to_string());
        }
        let known = mdl.has(o);
        if known {
            if let Some(rr) = mdl.resolve(o, (kind, n, d)) {
                let a = if side == 0 { self.mm.contains_key(&rr).then_some(rr) } else { self.rmm.get(&rr).copied() };
                if let Some(a) = a {
                    h.byte(b'#');
                    h.str(a.0.as_str());
                    h.byte(b'.');
                    h.str(a.1 .1.as_str());
                    h.str(a.1 .2.as_str());
                    return h.finish();
                }
            }
        }
        self.w_tok(&mut h, side, o);
        h.byte(b'.');
        if real_member_name(n.as_str()) || !known {
            h.str(n.as_str());
        }
        self.w_nd(&mut h, side, d.as_str());
        h.finish()
    }

    fn ref_toks(&self, side: usize, x: &Member) -> Vec<u64> {
        let mut v: Vec<u64> = x.calls.iter().map(|&r| self.ref_tok(side, b'M', r, None)).collect();
        v.extend(x.fields.iter().map(|&(op, r)| self.ref_tok(side, b'F', r, Some(op))));
        v.sort_unstable();
        v
    }

    pub fn code_sim(&self, x: &Member, y: &Member) -> f64 {
        let s = if x.strs.is_empty() && y.strs.is_empty() {
            0.5
        } else {
            let sx: FxSet<Sym> = x.strs.iter().copied().collect();
            let inter = y.strs.iter().filter(|s| sx.contains(s)).count();
            inter as f64 / (x.strs.len() + y.strs.len() - inter) as f64
        };
        let size = 1.0 - (x.ninsn as f64 - y.ninsn as f64).abs() / (x.ninsn.max(y.ninsn).max(1) as f64);
        let (ca, cb) = (self.ref_toks(0, x), self.ref_toks(1, y));
        // multiset intersection / union over two sorted lists
        let (mut i, mut j, mut inter, mut tot) = (0, 0, 0usize, 0usize);
        while i < ca.len() || j < cb.len() {
            if j >= cb.len() || (i < ca.len() && ca[i] < cb[j]) {
                i += 1;
                tot += 1;
            } else if i >= ca.len() || cb[j] < ca[i] {
                j += 1;
                tot += 1;
            } else {
                i += 1;
                j += 1;
                inter += 1;
                tot += 1;
            }
        }
        let c = if tot > 0 { inter as f64 / tot as f64 } else { 0.5 };
        0.35 * s + 0.25 * size + 0.3 * c + 0.1 * ((x.ops == y.ops) as u8 as f64)
    }

    /// Code similarity of two root members; for bodiless ones, the mean
    /// similarity of their overrides in matched classes.
    pub fn root_sim(&self, ao: Sym, x: Key, bo: Sym, y: Key) -> f64 {
        let xa = self.a.m(self.a.classes[&ao].members[&x]);
        let xb = self.b.m(self.b.classes[&bo].members[&y]);
        if xa.ninsn > 0 && xb.ninsn > 0 {
            return self.code_sim(xa, xb);
        }
        let Some(ovb) = self.b.overrides.get(&(bo, y)) else { return 0.0 };
        let Some(ova) = self.a.overrides.get(&(ao, x)) else { return 0.0 };
        let ovb: FxMap<Sym, MemId> = ovb.iter().copied().collect();
        let sims: Vec<f64> = ova
            .iter()
            .filter_map(|&(oa, ma)| {
                let bo = self.cm.get(&oa)?.0;
                Some(self.code_sim(self.a.m(ma), self.b.m(*ovb.get(&bo)?)))
            })
            .collect();
        if sims.is_empty() {
            0.0
        } else {
            sims.iter().sum::<f64>() / sims.len() as f64
        }
    }

    fn by_code(&mut self, ao: Sym, la: &[Key], bo: Sym, lb: &[Key], cconf: f64) -> usize {
        if la.len() * lb.len() > 400 {
            return 0; // shortcut: skip huge same-signature groups (quadratic), rare
        }
        let mut pairs: Vec<(f64, Key, Key)> = Vec::with_capacity(la.len() * lb.len());
        for &x in la {
            for &y in lb {
                pairs.push((self.root_sim(ao, x, bo, y), x, y));
            }
        }
        pairs.sort_by(|p, q| q.0.total_cmp(&p.0).then(q.1.cmp(&p.1)).then(q.2.cmp(&p.2)));
        let mut best_a: FxMap<Key, Vec<f64>> = FxMap::default();
        let mut best_b: FxMap<Key, Vec<f64>> = FxMap::default();
        for &(s, x, y) in &pairs {
            best_a.entry(x).or_default().push(s);
            best_b.entry(y).or_default().push(s);
        }
        let mut n = 0;
        for &(s, x, y) in &pairs {
            if self.mm.contains_key(&(ao, x)) || self.rmm.contains_key(&(bo, y)) {
                continue;
            }
            let second = [best_a[&x].get(1), best_b[&y].get(1)].into_iter().flatten().fold(0.0f64, |m, &v| m.max(v));
            if s < 0.5 || s - second < 0.02 {
                continue;
            }
            n += self.add_member(ao, x, bo, y, cconf * (0.5 + s - second).min(1.0), "code") as usize;
        }
        n
    }

    /// `sup`: also let a matched pair vote for its superclasses when unmatched interfaces sit beside them (a last
    /// resort once nothing else moves: it can outvote a later similarity match).
    fn propagate(&mut self, sup: bool) -> (usize, usize) {
        let (a, b) = (self.a, self.b);
        let mut votes: IMap<Sym, IMap<Sym, u32>> = IMap::default();
        let mut mvotes: IMap<MRef, IMap<MRef, u32>> = IMap::default();
        let free = |s: &Self, x: Sym, y: Sym| a.has(x) && b.has(y) && !s.cm.contains_key(&x) && !s.rcm.contains_key(&y);
        for (&(ao, ak), &((bo, bk), _, _)) in &self.mm {
            let (ta, tb) = (crate::model::desc_types(ak.2.as_str()), crate::model::desc_types(bk.2.as_str()));
            if ta.len() == tb.len() {
                for (x, y) in ta.into_iter().zip(tb) {
                    let (x, y) = (intern(x), intern(y));
                    if free(self, x, y) {
                        *votes.entry(x).or_default().entry(y).or_default() += 1;
                    }
                }
            }
            if !(self.code && ak.0 == b'M') {
                continue;
            }
            // a same-build pair can name a member B only inherits (no root entry in bo): no code to compare
            let (Some(&ia), Some(&ib)) = (a.classes[&ao].members.get(&ak), b.classes[&bo].members.get(&bk)) else { continue };
            let (xa, xb) = (a.m(ia), b.m(ib));
            if xa.types.len() == xb.types.len() {
                for (x, y) in xa.types.iter().zip(&xb.types) {
                    if let (Some(x), Some(y)) = (x, y) {
                        if free(self, *x, *y) {
                            *votes.entry(*x).or_default().entry(*y).or_default() += 1;
                        }
                    }
                }
            }
            let fa: Vec<_> = xa.fields.iter().map(|f| f.1).collect();
            let fb: Vec<_> = xb.fields.iter().map(|f| f.1).collect();
            for (k, ra, rb) in [(b'M', &xa.calls, &xb.calls), (b'F', &fa, &fb)] {
                if ra.len() != rb.len() {
                    continue;
                }
                for (&(o1, n1, d1), &(o2, n2, d2)) in ra.iter().zip(rb.iter()) {
                    if a.has(o1) && b.has(o2) {
                        if !self.cm.contains_key(&o1) && !self.rcm.contains_key(&o2) {
                            *votes.entry(o1).or_default().entry(o2).or_default() += 1;
                        }
                        let r1 = a.resolve(o1, (k, n1, d1));
                        let r2 = b.resolve(o2, (k, n2, d2));
                        if let (Some(r1), Some(r2)) = (r1, r2) {
                            if !self.mm.contains_key(&r1) {
                                *mvotes.entry(r1).or_default().entry(r2).or_default() += 1;
                            }
                        }
                    }
                }
            }
        }
        // hierarchy: a lone unmatched parent (or child) on both sides of a matched pair
        let mut kids: [FxMap<Sym, Vec<Sym>>; 2] = Default::default();
        for (side, mdl) in [a, b].into_iter().enumerate() {
            for (n, c) in &mdl.classes {
                for &p in &c.parents {
                    kids[side].entry(p).or_default().push(*n);
                }
            }
        }
        for (&ao, &(bo, _, _)) in &self.cm {
            let empty: Vec<Sym> = vec![];
            let rels = [
                (&a.classes[&ao].parents, &b.classes[&bo].parents),
                (kids[0].get(&ao).unwrap_or(&empty), kids[1].get(&bo).unwrap_or(&empty)),
            ];
            for (ra, rb) in rels {
                let ua: Vec<Sym> = ra.iter().filter(|x| a.has(**x) && !self.cm.contains_key(*x)).copied().collect();
                let ub: Vec<Sym> = rb.iter().filter(|y| b.has(**y) && !self.rcm.contains_key(*y)).copied().collect();
                if ua.len() == 1 && ub.len() == 1 {
                    *votes.entry(ua[0]).or_default().entry(ub[0]).or_default() += 1;
                }
            }
            if let (true, Some(&x), Some(&y)) = (sup, a.classes[&ao].parents.first(), b.classes[&bo].parents.first()) {
                if free(self, x, y) && a.classes[&ao].parents.len() > 1 {
                    *votes.entry(x).or_default().entry(y).or_default() += 1;
                }
            }
        }
        let mut back: IMap<Sym, IMap<Sym, u32>> = IMap::default();
        for (x, c) in &votes {
            for (y, v) in c {
                *back.entry(*y).or_default().entry(*x).or_default() += v;
            }
        }
        let mut n = 0;
        for (x, c) in &votes {
            let (y, v) = most_common(c);
            let tot: u32 = c.values().sum();
            let r = v as f64 / tot as f64;
            if most_common(&back[&y]).0 == *x && r >= 0.75 {
                n += self.add_class(*x, y, (0.5 + 0.1 * v as f64).min(0.9) * r, "vote") as usize;
            }
        }
        let mut m = 0;
        for (r1, c) in &mvotes {
            let (r2, v) = most_common(c);
            if (v as f64) / (c.values().sum::<u32>() as f64) < 0.75 {
                continue;
            }
            if self.cm.get(&r1.0).map(|p| p.0) == Some(r2.0) {
                m += self.add_member(r1.0, r1.1, r2.0, r2.1, (0.6 + 0.1 * v as f64).min(0.95), "callvote") as usize;
            }
        }
        (n, m)
    }

    /// A weak class match (below the pack's 0.5 cut) that a confident child pair confirms: the child's parent on
    /// each side is that pair, and no confident child disagrees. Raises it (and its members, in proportion) to 0.6.
    /// Typical case: an abstract base matched only by similarity whose concrete subclass is matched later.
    fn corroborate(&mut self) -> usize {
        const WEAK: f64 = 0.5;
        const RAISED: f64 = 0.6;
        let (a, b) = (self.a, self.b);
        let mut total = 0;
        loop {
            // (support, conflict) per weak A class, from confident matched children
            let mut ev: FxMap<Sym, (u32, u32)> = FxMap::default();
            for (&c, &(d, conf, _)) in &self.cm {
                if conf < WEAK {
                    continue;
                }
                let (pc, pd) = (&a.classes[&c].parents, &b.classes[&d].parents);
                for &x in pc {
                    if let Some(&(y, xc, _)) = self.cm.get(&x) {
                        if xc < WEAK {
                            let e = ev.entry(x).or_default();
                            if pd.contains(&y) { e.0 += 1 } else { e.1 += 1 }
                        }
                    }
                }
                for &y in pd {
                    if let Some(&x) = self.rcm.get(&y) {
                        if self.cm[&x].1 < WEAK && !pc.contains(&x) {
                            ev.entry(x).or_default().1 += 1;
                        }
                    }
                }
            }
            // and its own matched parents must sit among the B class's parents
            let fits = |x: &Sym| {
                let pb = &b.classes[&self.cm[x].0].parents;
                a.classes[x].parents.iter().all(|p| self.cm.get(p).is_none_or(|q| pb.contains(&q.0)))
            };
            let up: Vec<Sym> = ev.iter().filter(|(x, &(s, k))| s > 0 && k == 0 && fits(x)).map(|(x, _)| *x).collect();
            if up.is_empty() {
                return total;
            }
            let mut f: FxMap<Sym, f64> = FxMap::default();
            for x in up {
                let e = self.cm.get_mut(&x).unwrap();
                f.insert(x, RAISED / e.1.max(1e-6));
                e.1 = RAISED;
            }
            total += f.len();
            for (k, v) in self.mm.iter_mut() {
                if let Some(f) = f.get(&k.0) {
                    v.1 = (v.1 * f).min(1.0);
                }
            }
        }
    }

    /// Same-signature members of a matched class pair told apart by their matched neighbours: a callee, accessed
    /// field or caller that only x references among x's unmatched (or weak) siblings, whose counterpart only y
    /// references among y's. x and y must agree on every such unique neighbour, code similarity must not prefer
    /// another sibling, and a single neighbour is not enough among more than 16 siblings. Repeated to a fixpoint,
    /// so a match carries along call chains (setter -> final helper -> protected impl). Replaces weak (below-cut)
    /// matches. Typical case: generated int setters of one class, alike but for the field and the next call.
    fn by_neighbours(&mut self) -> usize {
        const WEAK: f64 = 0.5;
        let (a, b) = (self.a, self.b);
        // callers of each root member (calls and field accesses, resolved), per side
        let users = |mdl: &Model| {
            let mut u: FxMap<MRef, Vec<MRef>> = FxMap::default();
            for (o, c) in &mdl.classes {
                for (k, &i) in &c.members {
                    let x = mdl.m(i);
                    let refs = x.calls.iter().map(|&r| (b'M', r)).chain(x.fields.iter().map(|&(_, r)| (b'F', r)));
                    for (kind, (ro, rn, rd)) in refs {
                        if let Some(r) = mdl.has(ro).then(|| mdl.resolve(ro, (kind, rn, rd))).flatten() {
                            u.entry(r).or_default().push((*o, *k));
                        }
                    }
                }
            }
            u
        };
        let us = [users(a), users(b)];
        let mut total = 0;
        loop {
            // neighbours of (o, k) on `side`, as confidently matched A members tagged 0 callee / 1 caller
            let nb = |s: &Self, side: usize, o: Sym, k: Key| -> FxSet<(u8, MRef)> {
                let mdl = s.mdl(side);
                let conf_a = |r: MRef| -> Option<MRef> {
                    let r = if side == 0 { r } else { *s.rmm.get(&r)? };
                    let e = s.mm.get(&r)?;
                    // a pick among same-shape siblings (code similarity, guesses) is no anchor: its errors would spread
                    (e.1 >= WEAK && !matches!(e.2, "code" | "guess" | "loose" | "kept-name")).then_some(r)
                };
                let mut v = FxSet::default();
                let x = mdl.m(mdl.classes[&o].members[&k]);
                let refs = x.calls.iter().map(|&r| (b'M', r)).chain(x.fields.iter().map(|&(_, r)| (b'F', r)));
                for (kind, (ro, rn, rd)) in refs {
                    if let Some(r) = mdl.has(ro).then(|| mdl.resolve(ro, (kind, rn, rd))).flatten().and_then(conf_a) {
                        v.insert((0, r));
                    }
                }
                for &r in us[side].get(&(o, k)).map_or(&[][..], |v| &v[..]) {
                    if let Some(r) = conf_a(r) {
                        v.insert((1, r));
                    }
                }
                v
            };
            let mut found: Vec<(Sym, Key, Sym, Key, f64)> = Vec::new();
            for (&ao, &(bo, cconf, _)) in &self.cm {
                if cconf < WEAK {
                    continue;
                }
                let open_a = |k: &Key| self.mm.get(&(ao, *k)).is_none_or(|v| v.1 < WEAK);
                let open_b = |k: &Key| self.rmm.get(&(bo, *k)).is_none_or(|r| self.mm[r].1 < WEAK);
                let mut ga: IMap<u64, (Vec<Key>, Vec<Key>)> = IMap::default();
                for (k, &i) in &a.classes[&ao].members {
                    if open_a(k) && !k.1.as_str().starts_with('<') {
                        ga.entry(self.sig(0, a.m(i)).0).or_default().0.push(*k);
                    }
                }
                if ga.is_empty() {
                    continue;
                }
                for (k, &i) in &b.classes[&bo].members {
                    if open_b(k) && !k.1.as_str().starts_with('<') {
                        if let Some(g) = ga.get_mut(&self.sig(1, b.m(i)).0) {
                            g.1.push(*k);
                        }
                    }
                }
                for (la, lb) in ga.values() {
                    if la.is_empty() || lb.is_empty() {
                        continue;
                    }
                    let na: Vec<_> = la.iter().map(|&k| nb(self, 0, ao, k)).collect();
                    let nbb: Vec<_> = lb.iter().map(|&k| nb(self, 1, bo, k)).collect();
                    // neighbour -> the one member referencing it (None: several)
                    let only = |ns: &[FxSet<(u8, MRef)>]| {
                        let mut m: FxMap<(u8, MRef), Option<usize>> = FxMap::default();
                        for (i, s) in ns.iter().enumerate() {
                            for r in s {
                                m.entry(*r).and_modify(|e| *e = None).or_insert(Some(i));
                            }
                        }
                        m
                    };
                    let (oa, ob) = (only(&na), only(&nbb));
                    // i -> j -> number of unique neighbours they share
                    let (mut fa, mut fb): (FxMap<usize, FxMap<usize, u32>>, FxMap<usize, FxSet<usize>>) = Default::default();
                    for (r, i) in &oa {
                        if let (Some(i), Some(Some(j))) = (i, ob.get(r)) {
                            *fa.entry(*i).or_default().entry(*j).or_default() += 1;
                            fb.entry(*j).or_default().insert(*i);
                        }
                    }
                    for (i, js) in &fa {
                        let (&j, &cnt) = js.iter().next().unwrap();
                        // one neighbour among many siblings: a wrong anchor would start a chain of wrong picks
                        if js.len() > 1 || fb[&j].len() > 1 || (cnt == 1 && la.len().max(lb.len()) > 16) {
                            continue;
                        }
                        // and (methods) code similarity must not prefer another sibling (same-shape setters tie there)
                        let sim = |x: Key, y: Key| self.root_sim(ao, x, bo, y);
                        if la[*i].0 == b'F' || {
                            let s = sim(la[*i], lb[j]);
                            lb.iter().filter(|&&y| y != lb[j]).all(|&y| sim(la[*i], y) < s)
                                && la.iter().filter(|&&x| x != la[*i]).all(|&x| sim(x, lb[j]) < s)
                        } {
                            found.push((ao, la[*i], bo, lb[j], cconf));
                        }
                    }
                }
            }
            found.sort_by(|p, q| (p.0, p.1).cmp(&(q.0, q.1)));
            let mut n = 0;
            for (ao, x, bo, y, cconf) in found {
                for (o, k) in [self.mm.get(&(ao, x)).map(|v| v.0), Some((bo, y))].into_iter().flatten() {
                    if let Some(r) = self.rmm.get(&(o, k)).copied() {
                        if self.mm[&r].1 >= WEAK {
                            continue; // already taken this pass
                        }
                        self.mm.swap_remove(&r);
                        self.rmm.remove(&(o, k));
                    }
                }
                // at least WEAK, so it is final: a pair left below the cut would be found again
                n += self.add_member(ao, x, bo, y, (cconf * 0.9).max(WEAK), "neighbours") as usize;
            }
            if n == 0 {
                return total;
            }
            total += n;
        }
    }

    fn similarity_round(&mut self, min_score: f64, max_df: u32) -> usize {
        let fb = self.unmatched_feats(1);
        let fa = self.unmatched_feats(0);
        if fa.is_empty() || fb.is_empty() {
            return 0;
        }
        let mut df: FxMap<u64, u32> = FxMap::default();
        for (_, f) in &fb {
            for (k, _) in &f.ord {
                *df.entry(*k).or_default() += 1;
            }
        }
        let mut index: FxMap<u64, Vec<u32>> = FxMap::default();
        for (i, (_, f)) in fb.iter().enumerate() {
            for (k, _) in &f.ord {
                if df[k] <= max_df {
                    index.entry(*k).or_default().push(i as u32);
                }
            }
        }
        let nb = fb.len() as f64;
        let idf = |k: u64| (1.0 + nb / (1.0 + *df.get(&k).unwrap_or(&0) as f64)).ln();
        let score = |f1: &Feat, f2: &Feat| {
            let (mut inter, mut union) = (0.0, 0.0);
            let (x, y) = (&f1.sorted, &f2.sorted);
            let (mut i, mut j) = (0, 0);
            while i < x.len() || j < y.len() {
                if j >= y.len() || (i < x.len() && x[i].0 < y[j].0) {
                    union += x[i].1 as f64 * idf(x[i].0);
                    i += 1;
                } else if i >= x.len() || y[j].0 < x[i].0 {
                    union += y[j].1 as f64 * idf(y[j].0);
                    j += 1;
                } else {
                    let w = idf(x[i].0);
                    inter += x[i].1.min(y[j].1) as f64 * w;
                    union += x[i].1.max(y[j].1) as f64 * w;
                    i += 1;
                    j += 1;
                }
            }
            if union > 0.0 {
                inter / union
            } else {
                0.0
            }
        };
        // per A class: top-20 candidates by shared rare features, scored
        let best: Vec<Option<Vec<(f64, u32)>>> = fa
            .par_iter()
            .map(|(_, f)| {
                let mut cands: IMap<u32, u32> = IMap::default();
                for (k, _) in &f.ord {
                    if let Some(l) = index.get(k) {
                        for &b in l {
                            *cands.entry(b).or_default() += 1;
                        }
                    }
                }
                if cands.is_empty() {
                    return None;
                }
                let mut c: Vec<(u32, u32, usize)> = cands.iter().enumerate().map(|(i, (&b, &n))| (b, n, i)).collect();
                c.sort_by(|p, q| q.1.cmp(&p.1).then(p.2.cmp(&q.2)));
                c.truncate(20);
                let mut scored: Vec<(f64, u32)> = c.iter().map(|&(b, _, _)| (score(f, &fb[b as usize].1), b)).collect();
                scored.sort_by(|p, q| q.0.total_cmp(&p.0).then(fb[q.1 as usize].0.cmp(&fb[p.1 as usize].0)));
                Some(scored)
            })
            .collect();
        let mut cand_of_b: FxMap<u32, Vec<(f64, Sym)>> = FxMap::default();
        for (i, sc) in best.iter().enumerate() {
            for &(s, b) in sc.iter().flatten() {
                cand_of_b.entry(b).or_default().push((s, fa[i].0));
            }
        }
        for v in cand_of_b.values_mut() {
            v.sort_by(|p, q| q.0.total_cmp(&p.0).then(q.1.cmp(&p.1)));
        }
        let mut n = 0;
        for (i, sc) in best.iter().enumerate() {
            let Some(sc) = sc else { continue };
            let a = fa[i].0;
            let (s, b) = sc[0];
            let second = sc.get(1).map_or(0.0, |x| x.0);
            let cb = &cand_of_b[&b];
            if std::env::var("AUTOMAP_DEBUG_CLS").is_ok_and(|v| v.split(',').any(|x| x == a.as_str())) {
                eprintln!("sim {} top {:?} b-side {:?}", a.as_str(), sc.iter().take(3).map(|x| (x.0, fb[x.1 as usize].0.as_str())).collect::<Vec<_>>(), cb.iter().take(3).map(|x| (x.0, x.1.as_str())).collect::<Vec<_>>());
            }
            if cb[0].1 != a || s < min_score {
                continue;
            }
            let second_b = cb.get(1).map_or(0.0, |x| x.0);
            let margin = s - second.max(second_b);
            if margin < 0.05 {
                continue;
            }
            n += self.add_class(a, fb[b as usize].0, (s * (0.5 + margin)).min(0.9), "similar") as usize;
        }
        n
    }

    /// Unmatched enums with nearly the same constant names (their <clinit> strings): an enum that gained or lost a
    /// constant changes too much for the feature match. Mutual best, Jaccard >= 0.6, 0.2 ahead of the runner-up.
    fn enum_round(&mut self) -> usize {
        let enums = |side: usize| -> Vec<(Sym, FxSet<Sym>)> {
            let mdl = self.mdl(side);
            mdl.classes
                .values()
                .filter(|c| if side == 0 { !self.cm.contains_key(&c.name) } else { !self.rcm.contains_key(&c.name) })
                .filter(|c| c.parents.iter().any(|p| p.as_str() == "java/lang/Enum"))
                // short strings are mostly obfuscated names
                .map(|c| (c.name, c.strings.iter().copied().filter(|s| s.as_str().len() >= 4).collect::<FxSet<Sym>>()))
                .filter(|(_, s)| s.len() >= 3)
                .collect()
        };
        let (ea, eb) = (enums(0), enums(1));
        let jac = |x: &FxSet<Sym>, y: &FxSet<Sym>| {
            let i = x.iter().filter(|s| y.contains(s)).count();
            i as f64 / (x.len() + y.len() - i) as f64
        };
        // best and runner-up for each side
        let top = |from: &[(Sym, FxSet<Sym>)], to: &[(Sym, FxSet<Sym>)]| -> FxMap<Sym, (f64, Sym, f64)> {
            from.iter()
                .filter_map(|(n, s)| {
                    let (mut b, mut bn, mut sec) = (0.0, None, 0.0);
                    for (m, t) in to {
                        let j = jac(s, t);
                        if j > b {
                            sec = b;
                            b = j;
                            bn = Some(*m);
                        } else if j > sec {
                            sec = j;
                        }
                    }
                    bn.map(|m| (*n, (b, m, sec)))
                })
                .collect()
        };
        let (ta, tb) = (top(&ea, &eb), top(&eb, &ea));
        let mut n = 0;
        for (a, _) in &ea {
            let Some(&(j, b, sec)) = ta.get(a) else { continue };
            let Some(&(_, back, sec_b)) = tb.get(&b) else { continue };
            if back == *a && j >= 0.6 && j - sec.max(sec_b) >= 0.2 {
                n += self.add_class(*a, b, j.min(0.9), "enum-names") as usize;
            }
        }
        n
    }

    // ---- driver -----------------------------------------------------------------
    pub fn run(mut self, max_rounds: usize) -> Self {
        self.same_build();
        self.anchors();
        for r in 0..max_rounds {
            let mut e = 0;
            loop {
                let k = self.exact_round(false);
                e += k;
                if k == 0 {
                    break;
                }
            }
            if e == 0 {
                e = self.exact_round(true);
            }
            let mem = self.member_round(false);
            let (mut pc, pm) = self.propagate(false);
            let mut s = if e == 0 && pc == 0 { self.similarity_round(0.5, 64) + self.enum_round() } else { 0 };
            if e + mem + pc + pm + s == 0 {
                (pc, s) = (self.propagate(true).0, 0);
            }
            (self.log)(&format!(
                "round {}: exact {}, members {}, vote classes {}, vote members {}, similar {} -> {} classes, {} members",
                r,
                e,
                mem,
                pc,
                pm,
                s,
                self.cm.len(),
                self.mm.len()
            ));
            if e + mem + pc + pm + s == 0 {
                break;
            }
        }
        let h = self.corroborate();
        let f = self.member_round(true);
        let nbm = if self.code { self.by_neighbours() } else { 0 };
        (self.log)(&format!("hierarchy-confirmed classes: {}, final members: {}, by neighbours: {}", h, f, nbm));
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classfile::parse_class;
    use crate::testutil::{class_bytes, ClassDef, Op};

    /// A tiny build; `n` renames the obfuscated names.
    fn build(n: &dyn Fn(&'static str) -> &'static str) -> Model {
        let ab = n("ab");
        let lab: &'static str = Box::leak(format!("L{};", ab).into_boxed_str());
        let defs = vec![
            ClassDef {
                name: "com/bw/Engine",
                sup: "java/lang/Object",
                fields: vec![("core", lab)],
                methods: vec![("start", "()V", vec![Op::Aload0, Op::Get("com/bw/Engine", "core", lab), Op::Call(ab, n("go"), "()V")])],
            },
            ClassDef {
                name: ab,
                sup: "java/lang/Object",
                fields: vec![(n("q"), "I")],
                methods: vec![
                    (n("go"), "()V", vec![Op::Ldc("hello engine"), Op::Aload0, Op::Get(ab, n("q"), "I")]),
                    (n("hm"), "()V", vec![Op::Ldc("other text")]),
                ],
            },
        ];
        let raw = defs.iter().map(|d| parse_class(&class_bytes(d), true).unwrap()).collect();
        Model::from_classes(raw, "t", true)
    }

    #[test]
    fn tiny_match() {
        let a = build(&|s| s);
        let b = build(&|s| match s {
            "ab" => "cd",
            "go" => "zz",
            "hm" => "yy",
            "q" => "pp",
            x => x,
        });
        let quiet = |_: &str| {};
        let m = Matcher::new(&a, &b, &quiet).run(12);
        assert_eq!(m.cm[&intern("ab")].0.as_str(), "cd");
        let k = |n: &str, d: &str| (b'M', intern(n), intern(d));
        assert_eq!(m.mm[&(intern("ab"), k("go", "()V"))].0 .1 .1.as_str(), "zz");
        assert_eq!(m.mm[&(intern("ab"), k("hm", "()V"))].0 .1 .1.as_str(), "yy");
        assert_eq!(m.mm[&(intern("ab"), (b'F', intern("q"), intern("I")))].0 .1 .1.as_str(), "pp");
    }
    #[test]
    fn same_build_needs_same_platform() {
        let quiet = |_: &str| {};
        let (mut a, mut b) = (build(&|s| s), build(&|s| s));
        a.label = "macos-6.2".into();
        b.label = "macos-6.2".into();
        assert!(Matcher::new(&a, &b, &quiet).run(12).same);
        b.label = "windows-6.2".into();
        assert!(!Matcher::new(&a, &b, &quiet).run(12).same);
    }
    #[test]
    fn child_confirms_weak_parent() {
        let mk = |base: &'static str, kid: &'static str, other: &'static str, other_sup: &'static str| {
            let c = |name, sup| ClassDef { name, sup, fields: vec![], methods: vec![] };
            let defs = [c(base, "java/lang/Object"), c(kid, base), c(other, other_sup)];
            Model::from_classes(defs.iter().map(|d| parse_class(&class_bytes(d), true).unwrap()).collect(), "t", true)
        };
        let quiet = |_: &str| {};
        let run = |b: &Model| {
            let a = mk("ba", "ki", "ot", "java/lang/Object");
            let mut m = Matcher::new(&a, b, &quiet);
            m.add_class(intern("ba"), intern("BA"), 0.4, "similar");
            m.add_class(intern("ki"), intern("KI"), 0.9, "vote");
            m.add_class(intern("ot"), intern("OT"), 0.9, "vote");
            m.corroborate();
            m.cm[&intern("ba")].1
        };
        assert_eq!(run(&mk("BA", "KI", "OT", "java/lang/Object")), 0.6);
        // a confident B child of BA whose A side does not extend ba: left weak
        assert_eq!(run(&mk("BA", "KI", "OT", "BA")), 0.4);
    }
    #[test]
    fn neighbours_split_same_shape_chain() {
        // per field: a public setter calls its own impl, which reads the field; all setters share "(I)V"
        let mk = |c: &'static str, n: &dyn Fn(&'static str) -> &'static str| {
            let set = |s, i, f| (n(s), "(I)V", vec![Op::Aload0, Op::Call(c, n(i), "(I)V")]);
            let imp = |i, f| (n(i), "(I)V", vec![Op::Aload0, Op::Get(c, n(f), "I")]);
            let d = ClassDef {
                name: c,
                sup: "java/lang/Object",
                fields: vec![(n("fa"), "I"), (n("fb"), "I")],
                methods: vec![set("sa", "ia", "fa"), set("sb", "ib", "fb"), imp("ia", "fa"), imp("ib", "fb")],
            };
            Model::from_classes(vec![parse_class(&class_bytes(&d), true).unwrap()], "t", true)
        };
        let a = mk("aa", &|s| s);
        let b = mk("bb", &|s| match s {
            "sa" => "zq", "sb" => "zw", "ia" => "zr", "ib" => "zt", "fa" => "zy", "fb" => "zu", x => x,
        });
        let quiet = |_: &str| {};
        let mut m = Matcher::new(&a, &b, &quiet);
        let (f, mt) = (|n: &str| (b'F', intern(n), intern("I")), |n: &str| (b'M', intern(n), intern("(I)V")));
        let (aa, bb) = (intern("aa"), intern("bb"));
        m.add_class(aa, bb, 0.6, "vote");
        m.add_member(aa, f("fa"), bb, f("zy"), 0.6, "callvote");
        m.add_member(aa, f("fb"), bb, f("zu"), 0.6, "callvote");
        m.add_member(aa, mt("ia"), bb, mt("zt"), 0.3, "code"); // a weak wrong pick gets replaced
        assert_eq!(m.by_neighbours(), 4);
        let got = |n: &str| m.mm[&(aa, mt(n))].0 .1 .1.as_str();
        assert_eq!([got("ia"), got("ib"), got("sa"), got("sb")], ["zr", "zt", "zq", "zw"]);
        // a code-similarity pick is no anchor: nothing to split by
        let mut m = Matcher::new(&a, &b, &quiet);
        m.add_class(aa, bb, 0.6, "vote");
        m.add_member(aa, f("fa"), bb, f("zy"), 0.6, "code");
        m.add_member(aa, f("fb"), bb, f("zu"), 0.6, "code");
        assert_eq!(m.by_neighbours(), 0);
    }
    #[test]
    fn arity_counts() {
        assert_eq!(arity("(I[[LA;JLjava/lang/String;)V"), 4);
        assert_eq!(arity("()V"), 0);
    }
}
