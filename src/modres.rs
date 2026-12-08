//! Resolve the Bitwig names a mod uses, with verification instead of guessing
//! (port of modres.py).
//!
//! For every reference (in build A names) the resolver either accepts one
//! build B counterpart or flags the reference, with a reason. A candidate is
//! accepted only if it passes BML's offline checks (same kind, descriptor
//! translated through the class match, static stays static, hooked bodies
//! still contain the matched call/field) and its fingerprint beats the other
//! candidates clearly.
use crate::classfile::Ref3;
use crate::matcher::Matcher;
use crate::model::{desc_spans, Key, MRef, MemId, Member, Model};
use crate::mods::{cref, Ref};
use crate::sym::{FxMap, FxSet, ISet, Sym};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

const ACC_STATIC: u16 = 0x0008;

/// Descriptor with every class name dropped (`L...;` -> `L;`).
pub fn skeleton(desc: &str) -> String {
    let mut out = String::with_capacity(desc.len());
    let mut last = 0;
    for (a, b) in desc_spans(desc) {
        out.push_str(&desc[last..a]);
        last = b;
    }
    out.push_str(&desc[last..]);
    out
}

/// `got` differs from `want` only in returning a class of `b` that extends/implements want's return class (also in `b`).
pub fn covariant(b: &Model, got: &str, want: &str) -> bool {
    let ret = |d: &str| d.rsplit_once(')').map(|(p, r)| (p.to_string(), r.strip_prefix('L').and_then(|r| r.strip_suffix(';')).map(str::to_string)));
    let (Some((gp, Some(g))), Some((wp, Some(w)))) = (ret(got), ret(want)) else { return false };
    let w = crate::sym::intern(&w);
    gp == wp && b.has(w) && b.ancestors(crate::sym::intern(&g)).contains(&w)
}

type Index = FxMap<MRef, ISet<Ref3>>;

/// root member -> the methods (owner, name, desc) that call/access it.
fn index(mdl: &Model) -> Index {
    let scan = |o: Sym, x: &Member, out: &mut Vec<(MRef, Ref3)>| {
        for &(co, n, d) in &x.calls {
            for r in mdl.resolve_all(co, (b'M', n, d)) {
                out.push((r, (o, x.name, x.desc)));
            }
        }
        for &(_, (co, n, d)) in &x.fields {
            for r in mdl.resolve_all(co, (b'F', n, d)) {
                out.push((r, (o, x.name, x.desc)));
            }
        }
    };
    let cls: Vec<_> = mdl.classes.iter().collect();
    let mut parts: Vec<Vec<(MRef, Ref3)>> = cls
        .par_iter()
        .map(|(o, c)| {
            let mut out = Vec::new();
            for &i in c.members.values() {
                let x = mdl.m(i);
                if x.has_code {
                    scan(**o, x, &mut out);
                }
            }
            out
        })
        .collect();
    let ovs: Vec<_> = mdl.overrides.values().collect();
    parts.extend(ovs.par_iter().map(|lst| {
        let mut out = Vec::new();
        for &(o, i) in lst.iter() {
            scan(o, mdl.m(i), &mut out);
        }
        out
    }).collect::<Vec<_>>());
    let mut idx: Index = FxMap::default();
    for p in parts {
        for (r, t) in p {
            idx.entry(r).or_default().insert(t);
        }
    }
    idx
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub accept: bool,
    pub pred: Option<Ref>,
    pub conf: f64,
    pub how: String,
    pub reason: String,
    pub body_sim: Option<f64>,
}

impl Decision {
    fn acc(pred: Ref, conf: f64, how: impl Into<String>, reason: impl Into<String>, body: Option<f64>) -> Self {
        Decision { accept: true, pred: Some(pred), conf, how: how.into(), reason: reason.into(), body_sim: body }
    }
    fn flag(pred: Option<Ref>, conf: f64, reason: impl Into<String>, body: Option<f64>) -> Self {
        Decision { accept: false, pred, conf, how: String::new(), reason: reason.into(), body_sim: body }
    }
    fn gone(reason: impl Into<String>) -> Self {
        Self::flag(None, 0.0, reason, None)
    }
}

pub struct ModResolver<'r, 'm> {
    pub m: &'r Matcher<'m>,
    ca: Index,
    cb: Index,
    decls: [FxMap<(Sym, Key), MemId>; 2],
    b_overrides: FxMap<Sym, Vec<Key>>, // B class -> keys it declares as overrides (sorted)
}

impl<'r, 'm> ModResolver<'r, 'm> {
    pub fn new(m: &'r Matcher<'m>) -> Self {
        let (ca, cb) = if m.code { rayon::join(|| index(m.a), || index(m.b)) } else { Default::default() };
        let mut decls: [FxMap<(Sym, Key), MemId>; 2] = Default::default();
        for (side, mdl) in [m.a, m.b].into_iter().enumerate() {
            for ((_, k), lst) in &mdl.overrides {
                for &(o, x) in lst {
                    decls[side].insert((o, *k), x);
                }
            }
        }
        let mut b_overrides: FxMap<Sym, Vec<Key>> = FxMap::default();
        for (c, k) in decls[1].keys() {
            if !k.1.as_str().starts_with('<') {
                b_overrides.entry(*c).or_default().push(*k);
            }
        }
        b_overrides.values_mut().for_each(|v| v.sort());
        ModResolver { m, ca, cb, decls, b_overrides }
    }

    // ---- fingerprints ------------------------------------------------------
    /// A caller (owner, name, desc) in B names, or None while unmatched.
    fn a_tok(&self, t: Ref3) -> Option<Ref3> {
        let (o, n, d) = t;
        let bo = self.m.cm.get(&o)?;
        let r = self.m.a.resolve(o, (b'M', n, d))?;
        let p = self.m.mm.get(&r)?;
        Some((bo.0, p.0 .1 .1, p.0 .1 .2))
    }

    fn b_known(&self, t: Ref3) -> bool {
        let (o, n, d) = t;
        self.m.rcm.contains_key(&o) && self.m.b.resolve(o, (b'M', n, d)).is_some_and(|r| self.m.rmm.contains_key(&r))
    }

    fn caller_sim(&self, ra: MRef, rb: MRef) -> Option<f64> {
        let a: FxSet<Ref3> = self.ca.get(&ra).into_iter().flatten().filter_map(|&t| self.a_tok(t)).collect();
        let b: FxSet<Ref3> = self.cb.get(&rb).into_iter().flatten().filter(|&&t| self.b_known(t)).copied().collect();
        if a.is_empty() && b.is_empty() {
            return None;
        }
        let inter = a.iter().filter(|t| b.contains(t)).count();
        Some(inter as f64 / (a.len() + b.len() - inter) as f64)
    }

    fn code_of(&self, side: usize, t: Ref3) -> Option<&'m Member> {
        let mdl = self.m.mdl(side);
        let (o, n, d) = t;
        let r = mdl.resolve(o, (b'M', n, d))?;
        if r.0 == o {
            return mdl.member(&r);
        }
        self.decls[side].get(&(o, r.1)).map(|&i| mdl.m(i))
    }

    /// Call-site context: in each matched caller, the k-th reference to a
    /// same-signature member of the owner in A votes for the k-th such
    /// reference in the caller's B counterpart.
    fn site_votes(&self, ra: MRef, bo: Sym, want_d: Sym) -> FxMap<Key, u32> {
        let (ao, ka) = ra;
        let kind = ka.0;
        let mut votes: FxMap<Key, u32> = FxMap::default();
        let seq = |side: usize, x: &Member, owner: Sym, d: Sym| -> Vec<Key> {
            let mdl = self.m.mdl(side);
            let refs: Vec<Ref3> = if kind == b'M' { x.calls.clone() } else { x.fields.iter().map(|f| f.1).collect() };
            refs.into_iter()
                .filter(|&(o, _, dd)| dd == d && mdl.has(o))
                .filter_map(|(o, n, dd)| mdl.resolve(o, (kind, n, dd)))
                .filter(|r| r.0 == owner)
                .map(|r| r.1)
                .collect()
        };
        for &t in self.ca.get(&ra).into_iter().flatten() {
            let Some(xa) = self.code_of(0, t) else { continue };
            let Some(xb) = self.a_tok(t).and_then(|tb| self.code_of(1, tb)) else { continue };
            let (sa, sb) = (seq(0, xa, ao, ka.2), seq(1, xb, bo, want_d));
            if sa.len() == sb.len() {
                for (k, kb) in sa.into_iter().zip(sb) {
                    if k == ka {
                        *votes.entry(kb).or_default() += 1;
                    }
                }
            }
        }
        votes
    }

    /// Which matched fields a method reads/writes (opcode + field), Jaccard.
    fn field_sim(&self, xa: &Member, xb: &Member) -> Option<f64> {
        let m = self.m;
        let mut a: FxSet<(u8, MRef)> = FxSet::default();
        let mut b: FxSet<(u8, MRef)> = FxSet::default();
        for &(op, (o, n, d)) in &xa.fields {
            if let Some(p) = m.a.resolve(o, (b'F', n, d)).and_then(|r| m.mm.get(&r)) {
                a.insert((op, p.0));
            }
        }
        for &(op, (o, n, d)) in &xb.fields {
            if let Some(r) = m.b.resolve(o, (b'F', n, d)) {
                if m.rmm.contains_key(&r) {
                    b.insert((op, r));
                }
            }
        }
        if a.is_empty() && b.is_empty() {
            return None;
        }
        let inter = a.iter().filter(|t| b.contains(t)).count();
        Some(inter as f64 / (a.len() + b.len() - inter) as f64)
    }

    /// Mean code similarity of the overrides in matched subclasses (vtable).
    fn override_sim(&self, ao: Sym, ka: Key, bo: Sym, kb: Key) -> Option<f64> {
        let ovb: FxMap<Sym, MemId> = self.m.b.overrides.get(&(bo, kb))?.iter().copied().collect();
        let sims: Vec<f64> = self
            .m
            .a
            .overrides
            .get(&(ao, ka))?
            .iter()
            .filter_map(|&(o, x)| {
                let y = *ovb.get(&self.m.cm.get(&o)?.0)?;
                Some(self.m.code_sim(self.m.a.m(x), self.m.b.m(y)))
            })
            .collect();
        (!sims.is_empty()).then(|| sims.iter().sum::<f64>() / sims.len() as f64)
    }

    /// Weighted mean of the evidence that exists for this pair. -> (score, body similarity)
    fn score(&self, ao: Sym, ka: Key, bo: Sym, kb: Key, votes: Option<&FxMap<Key, u32>>) -> (f64, Option<f64>) {
        let m = self.m;
        let xa = m.a.m(m.a.classes[&ao].members[&ka]);
        let (root, xb) = self.b_decl(bo, kb);
        let bo = root;
        let mut parts: Vec<(f64, f64)> = Vec::with_capacity(5);
        let mut body = None;
        if ka.0 == b'M' && m.code {
            let ov = self.override_sim(ao, ka, bo, kb);
            if xa.ninsn > 0 || xb.ninsn > 0 || ov.is_some() {
                // an override in the class itself (root in an ancestor): compare its own body
                let own = m.b.classes[&bo].members.get(&kb).is_none_or(|&i| !std::ptr::eq(xb, m.b.m(i))) && xa.ninsn > 0 && xb.ninsn > 0;
                let s = if own { m.code_sim(xa, xb) } else { m.root_sim(ao, ka, bo, kb) };
                body = Some(s);
                parts.push((0.6, s));
            }
            if xa.ninsn > 0 && xb.ninsn > 0 {
                if let Some(f) = self.field_sim(xa, xb) {
                    parts.push((0.2, f));
                }
                if let Some(ov) = ov {
                    parts.push((0.3, ov));
                }
            }
        }
        if let Some(c) = self.caller_sim((ao, ka), (bo, kb)) {
            parts.push((0.4, c));
        }
        if let Some(v) = votes {
            let tot: u32 = v.values().sum();
            if tot >= 2 {
                // one call site can be a reordered body
                parts.push((0.4, *v.get(&kb).unwrap_or(&0) as f64 / tot as f64));
            }
        }
        if parts.is_empty() {
            return (0.0, body);
        }
        let w: f64 = parts.iter().map(|p| p.0).sum();
        (parts.iter().map(|p| p.0 * p.1).sum::<f64>() / w, body)
    }

    // ---- checks ------------------------------------------------------------
    fn hard_ok(xa: &Member, xb: &Member, want_d: Option<Sym>) -> Option<&'static str> {
        match want_d {
            Some(d) if xb.desc != d => return Some("descriptor"),
            None if skeleton(xb.desc.as_str()) != skeleton(xa.desc.as_str()) => return Some("descriptor"),
            _ => {}
        }
        if let (Some(a), Some(b)) = (xa.access, xb.access) {
            if (a ^ b) & ACC_STATIC != 0 {
                return Some("static");
            }
        }
        None
    }

    fn body_has(xb: &Member, inner: &Ref, mdl: &Model) -> bool {
        let (kind, o, n, d) = *inner;
        let r = if mdl.has(o) { mdl.resolve(o, (kind, n, d)) } else { None };
        let refs: Vec<Ref3> = if kind == b'M' { xb.calls.clone() } else { xb.fields.iter().map(|f| f.1).collect() };
        refs.into_iter().any(|(co, cn, cd)| {
            (co, cn, cd) == (o, n, d) || (r.is_some() && mdl.has(co) && mdl.resolve(co, (kind, cn, cd)) == r)
        })
    }

    /// The code of member k as declared in owner (an override when owner != root).
    fn body(&self, root: Sym, k: Key, owner: Sym) -> &'m Member {
        let b = self.m.b;
        if owner != root {
            if let Some(&i) = self.decls[1].get(&(owner, k)) {
                return b.m(i);
            }
        }
        match b.classes[&root].members.get(&k) {
            Some(&i) => b.m(i),
            None => self.b_decl(root, k).1,
        }
    }

    /// Member k as declared in B class c: its root class and the declaration in c
    /// (an override when the root is an ancestor).
    fn b_decl(&self, c: Sym, k: Key) -> (Sym, &'m Member) {
        let b = self.m.b;
        match b.classes[&c].members.get(&k) {
            Some(&i) => (c, b.m(i)),
            None => (b.resolve(c, k).map_or(c, |r| r.0), b.m(self.decls[1][&(c, k)])),
        }
    }

    // ---- resolution --------------------------------------------------------
    /// refs in A names; constraints: (hooked method ref, inner ref) pairs.
    pub fn resolve(&self, refs: &BTreeSet<Ref>, constraints: &[(Ref, Ref)]) -> BTreeMap<Ref, Decision> {
        let mut need: FxMap<Ref, Vec<Ref>> = FxMap::default();
        for (t, i) in constraints {
            need.entry(*t).or_default().push(*i);
        }
        let inner_refs: FxSet<Ref> = constraints.iter().map(|c| c.1).collect();
        let mut order: Vec<Ref> = refs.iter().copied().collect();
        order.sort_by_key(|r| (!inner_refs.contains(r), r.0 != b'C', *r));
        let mut out: BTreeMap<Ref, Decision> = BTreeMap::new();
        // refs without hook constraints do not depend on each other: resolve those in parallel
        let (dep, free): (Vec<Ref>, Vec<Ref>) = order.iter().partition(|r| need.contains_key(r));
        let pre: Vec<(Ref, Decision)> = free.par_iter().map(|&r| (r, self.resolve_one(&r, &[]))).collect();
        out.extend(pre);
        for r in dep {
            let inners: Vec<(Ref, Option<Decision>)> = need[&r].iter().map(|i| (*i, out.get(i).cloned())).collect();
            let d = self.resolve_one(&r, &inners);
            out.insert(r, d);
        }
        // an undecided inner ref of an accepted hook: the hooked body must contain it
        for (t, inner) in constraints {
            let (Some(dout), Some(din)) = (out.get(t), out.get(inner)) else { continue };
            if !dout.accept || din.accept || !self.m.a.has(inner.1) {
                continue;
            }
            let dout = dout.clone();
            let hits = self.in_body(dout.pred.unwrap(), *inner);
            if hits.len() == 1 {
                out.insert(*inner, Decision::acc(hits[0], 0.9, "hook body", "", None));
            } else if hits.is_empty() {
                let why = format!("hook pattern gone (hooked body has no candidate for {})", inner.2);
                out.insert(*t, Decision::flag(dout.pred, dout.conf, why, None));
            }
        }
        out
    }

    /// B refs in the hooked body that could be inner: same kind, owner and descriptor shape.
    fn in_body(&self, outer: Ref, inner: Ref) -> Vec<Ref> {
        let m = self.m;
        let r = m.b.resolve(outer.1, (b'M', outer.2, outer.3));
        let ra = m.a.resolve(inner.1, (inner.0, inner.2, inner.3));
        let (Some(r), Some(ra)) = (r, ra) else { return vec![] };
        let Some(&(want_owner, _, _)) = m.cm.get(&ra.0) else { return vec![] };
        let x = self.body(r.0, r.1, outer.1);
        let want_d = m.b_desc(inner.3);
        let refs: Vec<Ref3> = if inner.0 == b'M' { x.calls.clone() } else { x.fields.iter().map(|f| f.1).collect() };
        let mut hits = Vec::new();
        for (o, n, d) in refs {
            let rb = if m.b.has(o) { m.b.resolve(o, (inner.0, n, d)) } else { None };
            let shape_ok = match want_d {
                Some(w) => d == w,
                None => skeleton(d.as_str()) == skeleton(inner.3.as_str()),
            };
            if rb.is_some_and(|rb| rb.0 == want_owner) && shape_ok {
                let p = (inner.0, m.cm.get(&inner.1).map_or(o, |v| v.0), n, d);
                if !hits.contains(&p) {
                    hits.push(p);
                }
            }
        }
        hits
    }

    pub fn resolve_class(&self, name: Sym) -> Decision {
        let m = self.m;
        let Some(&(b, c, how)) = m.cm.get(&name) else { return Decision::gone("class removed (no counterpart)") };
        if c >= 0.5 {
            return Decision::acc(cref(b), c, how, "", None);
        }
        let ka = &m.a.classes[&name].members;
        let agree = ka.keys().filter(|k| m.mm.get(&(name, **k)).is_some_and(|p| p.0 .0 == b)).count();
        if !ka.is_empty() && agree as f64 / ka.len() as f64 >= 0.5 {
            return Decision::acc(cref(b), 0.9, "members", "", None);
        }
        Decision { accept: false, pred: Some(cref(b)), conf: c, how: how.into(), reason: "class changed (weak match)".into(), body_sim: None }
    }

    pub fn resolve_one(&self, r: &Ref, inners: &[(Ref, Option<Decision>)]) -> Decision {
        let m = self.m;
        if r.0 == b'C' {
            return self.resolve_class(r.1);
        }
        let (kind, owner, name, desc) = *r;
        if !m.a.has(owner) {
            return Decision::acc(*r, 1.0, "outside bitwig.jar", "", None);
        }
        let po = self.resolve_class(owner);
        if !po.accept {
            return Decision::gone(format!("owner {}", po.reason));
        }
        let bowner = po.pred.unwrap().1;
        let want_d = m.b_desc(desc);
        let Some(ra) = m.a.resolve(owner, (kind, name, desc)) else {
            // libs/JDK member: keeps its name
            return match want_d {
                None => Decision::gone("descriptor class removed"),
                Some(d) => Decision::acc((kind, bowner, name, d), 1.0, "kept-name", "", None),
            };
        };
        if let (Some(&((_, bk), _, "same-build")), Some(d)) = (m.mm.get(&ra), want_d) {
            return Decision::acc((kind, bowner, bk.1, d), 1.0, "same-build", "", None); // a re-packed jar of the same build
        }
        let (ao, ka) = ra;
        let xa = m.a.m(m.a.classes[&ao].members[&ka]);
        // the declaring ancestor is gone (e.g. an interface folded into the owner): look in the owner's counterpart,
        // among members no A member claims yet
        let (bo, folded) = match m.cm.get(&ao) {
            Some(&(bo, _, _)) => (bo, false),
            None if ao != owner && m.b.has(bowner) => (bowner, true),
            None => return Decision::gone("declaring class removed"),
        };
        let cb = &m.b.classes[&bo];
        let ctor = ka.1.as_str().starts_with('<');
        let mut cands: Vec<Key> = cb
            .members
            .keys()
            .filter(|k| k.0 == kind && if ctor { k.1 == ka.1 } else { !k.1.as_str().starts_with('<') })
            .copied()
            .collect();
        // a member that became an override in B (its root moved to a new ancestor)
        if !ctor {
            let ov = self.b_overrides.get(&bo).into_iter().flatten();
            cands.extend(ov.filter(|k| k.0 == kind && m.b.resolve(bo, **k).is_some_and(|r| !m.rmm.contains_key(&r))));
        }
        if folded {
            cands.retain(|k| m.b.resolve(bo, *k).is_some_and(|r| !m.rmm.contains_key(&r)));
        }
        if cands.is_empty() {
            return Decision::gone(format!("member removed (class has no {} left)", if kind == b'F' { "fields" } else { "methods" }));
        }
        let mut why: FxMap<Key, &'static str> = FxMap::default();
        let mut passing: Vec<Key> = Vec::new();
        let check = |k: Key, want: Option<Sym>| -> Option<&'static str> {
            let mut w = Self::hard_ok(xa, self.b_decl(bo, k).1, want);
            if w.is_none() && kind == b'M' {
                for (_, dec) in inners {
                    let Some(dec) = dec.as_ref().filter(|d| d.accept) else { continue };
                    if !Self::body_has(self.body(bo, k, bowner), dec.pred.as_ref().unwrap(), m.b) {
                        w = Some("hook pattern");
                        break;
                    }
                }
            }
            w
        };
        for &k in &cands {
            match check(k, want_d) {
                Some(w) => {
                    why.insert(k, w);
                }
                None => passing.push(k),
            }
        }
        // covariant return: no exact match, but exactly one method with the same parameters returns a B subtype of
        // the translated return class; the row then carries B's descriptor
        if let Some(d) = want_d.filter(|_| passing.is_empty() && kind == b'M' && !ctor) {
            let cov: Vec<Key> = cands
                .iter()
                .copied()
                .filter(|k| why.get(k) == Some(&"descriptor") && covariant(m.b, k.2.as_str(), d.as_str()) && check(*k, Some(k.2)).is_none())
                .collect();
            if cov.len() == 1 {
                why.remove(&cov[0]);
                passing = cov;
            }
        }
        let p = m.mm.get(&ra);
        let pred = |k: Key| (kind, bowner, k.1, k.2);
        let votes = match want_d {
            Some(d) if passing.len() > 1 => Some(self.site_votes(ra, bo, d)),
            _ => None,
        };
        let mut scored: Vec<((f64, Option<f64>), Key)> = passing.iter().map(|&k| (self.score(ao, ka, bo, k, votes.as_ref()), k)).collect();
        scored.sort_by(|x, y| y.0 .0.total_cmp(&x.0 .0)); // stable: ties keep member order
        if let Some(&((pbo, pk), pc, phow)) = p {
            if pbo == bo && passing.contains(&pk) && pc >= 0.5 {
                let s = scored.iter().find(|x| x.1 == pk).unwrap().0;
                let others = scored.iter().filter(|x| x.1 != pk).map(|x| x.0 .0).fold(0.0f64, f64::max);
                if passing.len() == 1 || s.0 >= 0.5 || s.0 >= others + 0.1 {
                    return Decision::acc(pred(pk), pc.max(0.9), format!("{}+checked", phow), format!("{:.2} vs {:.2}", s.0, others), s.1);
                }
                // bodiless (abstract/interface) methods: body evidence is weak, callers decide
                let c = self.caller_sim((ao, ka), (bo, pk)).unwrap_or(0.0);
                let co = passing.iter().filter(|&&k| k != pk).map(|&k| self.caller_sim((ao, ka), (bo, k)).unwrap_or(0.0)).fold(0.0f64, f64::max);
                if c >= 0.5 && c >= co + 0.3 {
                    return Decision::acc(pred(pk), pc.max(0.9), format!("{}+callers", phow), "", s.1);
                }
            }
        }
        // static constants (enum-like instances) whose <clinit> stores a distinct string label in each
        if let Some(la) = m.a.labels.get(&(ao, ka.1)).filter(|_| kind == b'F') {
            let hit: Vec<Key> = passing.iter().filter(|k| m.b.labels.get(&(bo, k.1)) == Some(la)).copied().collect();
            if hit.len() == 1 {
                return Decision::acc(pred(hit[0]), 0.95, "clinit-label", la.as_str().to_string(), None);
            }
        }
        if std::env::var_os("AUTOMAP_DEBUG").is_some() {
            let ca = self.ca.get(&ra).map_or(0, |v| v.len());
            eprintln!("    cands {:?}", cands.iter().filter(|k| k.2 == ka.2).map(|k| k.1).collect::<Vec<_>>());
            for k in self.b_overrides.get(&bo).into_iter().flatten().filter(|k| k.2 == ka.2) {
                let r = m.b.resolve(bo, *k);
                eprintln!("    ov {} root {:?} rmm {:?}", k.1, r.map(|r| r.0), r.and_then(|r| m.rmm.get(&r)).map(|x| format!("{:?}", x)));
            }
            eprintln!("    debug [{}] {}.{}{} -> {} callers_a={} pred={:?} rejected={:?} inners={:?}", owner, ao, ka.1, ka.2, bo, ca, p.map(|x| (x.0 .1 .1, x.1, x.2)), why.iter().map(|(k, w)| format!("{}{}:{}", k.1, k.2, w)).collect::<Vec<_>>(), inners.iter().map(|(r, d)| (r.1, r.2, d.as_ref().map(|d| (d.accept, d.pred.map(|p| (p.1, p.2)))))).collect::<Vec<_>>());
            for ((s, b), k) in &scored {
                eprintln!("      {}{} score {:.2} body {:?} caller {:?}", k.1, k.2, s, b, self.caller_sim(ra, (bo, *k)));
            }
        }
        if let Some(&((best, body), k)) = scored.first() {
            // a runner-up the class match already gave to another A member is no rival
            let rival = |x: &&((f64, Option<f64>), Key)| m.rmm.get(&(bo, x.1)).is_none_or(|o| *o == ra);
            let second = scored.iter().skip(1).filter(rival).map(|x| x.0 .0).next().unwrap_or(0.0);
            if (best >= 0.5 && best - second >= 0.15) || (scored.len() == 1 && best >= 0.35) {
                return Decision::acc(pred(k), 0.9, "verified", format!("{:.2} vs {:.2}", best, second), body);
            }
            // look-alike bodies (accessors of different fields): the best touches exactly the matched fields, no rival
            // comes close
            if best >= 0.5 && kind == b'M' && m.code {
                let fs = |kk: Key| self.field_sim(xa, self.b_decl(bo, kk).1).unwrap_or(0.0);
                if fs(k) >= 0.99 && scored.iter().skip(1).filter(rival).all(|x| fs(x.1) <= 0.5) {
                    return Decision::acc(pred(k), 0.85, "verified+fields", format!("{:.2} vs {:.2}", best, second), body);
                }
            }
            // an exact tie: members keep their declaration order, so with as many same-descriptor members on both
            // sides the one at the same position wins
            if best >= 0.5 && best - second < 0.005 {
                let same_d = |c: &crate::model::Cls, d: Sym| c.members.keys().filter(|x| x.0 == kind && x.2 == d).copied().collect::<Vec<Key>>();
                let (la, lb) = (same_d(&m.a.classes[&ao], ka.2), same_d(cb, k.2));
                let tied: Vec<Key> = scored.iter().filter(|x| best - x.0 .0 < 0.005).map(|x| x.1).collect();
                if la.len() == lb.len() && tied.iter().all(|t| t.2 == k.2) {
                    if let Some(&t) = la.iter().position(|x| *x == ka).and_then(|i| lb.get(i)).filter(|t| tied.contains(t)) {
                        return Decision::acc(pred(t), 0.8, "verified+order", format!("{:.2} tie", best), body);
                    }
                }
            }
            if scored.len() == 1 {
                return Decision::flag(Some(pred(k)), best, format!("body changed (only candidate, similarity {:.2})", best), body);
            }
            return Decision::flag(Some(pred(k)), best, format!("ambiguous ({} candidates, best {:.2} vs {:.2})", scored.len(), best, second), body);
        }
        // nothing passes: say which check fails for the most similar candidate
        let mut best = cands[0];
        let mut s = self.score(ao, ka, bo, best, None).0;
        for &k in &cands[1..] {
            let v = self.score(ao, ka, bo, k, None).0;
            if v > s {
                best = k;
                s = v;
            }
        }
        match why.get(&best).copied() {
            Some("descriptor") if s >= 0.5 => {
                Decision::flag(Some(pred(best)), s, format!("descriptor changed (likely {}{})", best.1, best.2), None)
            }
            Some("hook pattern") => Decision::flag(Some(pred(best)), s, "hook pattern gone (hooked call/field not in body)", None),
            Some("static") => Decision::flag(Some(pred(best)), s, "static/instance changed", None),
            _ => Decision::gone("member removed (no candidate with the same descriptor)"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classfile::parse_class;
    use crate::testutil::{class_bytes, ClassDef};

    #[test]
    fn covariant_return() {
        let def = |name, sup| ClassDef { name, sup, fields: vec![], methods: vec![] };
        let raw = [def("T", "java/lang/Object"), def("S", "T"), def("U", "java/lang/Object")]
            .iter()
            .map(|d| parse_class(&class_bytes(d), true).unwrap())
            .collect();
        let b = Model::from_classes(raw, "t", true);
        assert!(covariant(&b, "(I)LS;", "(I)LT;"));
        assert!(!covariant(&b, "(J)LS;", "(I)LT;")); // params differ
        assert!(!covariant(&b, "(I)LU;", "(I)LT;")); // not a subtype
        assert!(!covariant(&b, "(I)LT;", "(I)LS;")); // supertype
        assert!(!covariant(&b, "(I)LS;", "(I)LGone;")); // old return class not in B
        assert!(!covariant(&b, "(I)[LS;", "(I)[LT;")); // arrays: not handled
    }
}
