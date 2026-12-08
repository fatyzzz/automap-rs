//! One build's structure, from a bitwig.jar or rebuilt from map-pack rows
//! (port of model.py).
//!
//! Per class: its parents (superclass + interfaces as one set) and its *root*
//! members: declared members that do not also appear (same name + descriptor)
//! in a bitwig ancestor. Overrides and the packs' inherited alias rows are
//! folded onto the ancestor that introduces the member.
use crate::classfile::{read_jar, Ref3};
use crate::sym::{intern, FxMap, FxSet, IMap, ISet, Sym};
use rayon::prelude::*;
use std::path::Path;

pub type Key = (u8, Sym, Sym); // kind (b'F' / b'M'), name, desc
pub type MRef = (Sym, Key); // root owner, key

pub fn simple(name: &str) -> &str {
    name.rsplit('/').next().unwrap_or(name)
}

pub fn package(name: &str) -> &str {
    match name.rfind('/') {
        Some(i) => &name[..i],
        None => "",
    }
}

/// True when a class name is not obfuscated (outer simple name > 3 chars).
/// Windows device names escaped as case-coded 4-letter names (auXX, cOnn) are
/// obfuscated too.
pub fn real_class_name(name: &str) -> bool {
    let s = simple(name).split('$').next().unwrap_or("");
    let ch: Vec<char> = s.chars().collect();
    if ch.len() == 4 && ch[0].is_lowercase() {
        let low: String = ch[..3].iter().flat_map(|c| c.to_lowercase()).collect();
        if ["aux", "con", "nul", "prn"].contains(&low.as_str())
            && ch[3].to_lowercase().eq(ch[2].to_lowercase())
        {
            return false;
        }
    }
    ch.len() > 3
}

pub fn real_member_name(name: &str) -> bool {
    name.chars().count() > 3
}

/// Spans (start, end) of the class names in a descriptor, like the regex
/// `L([^;]+);` (non-overlapping, left to right).
pub fn desc_spans(desc: &str) -> Vec<(usize, usize)> {
    let b = desc.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'L' {
            match b[i + 1..].iter().position(|&c| c == b';') {
                None => break,
                Some(0) => i += 1,
                Some(j) => {
                    out.push((i + 1, i + 1 + j));
                    i = i + 2 + j;
                }
            }
        } else {
            i += 1;
        }
    }
    out
}

/// Classes named in a descriptor, in order.
pub fn desc_types(desc: &str) -> Vec<&str> {
    desc_spans(desc).into_iter().map(|(a, b)| &desc[a..b]).collect()
}

/// Replace every class of a descriptor with `f(name)`; None when `f` says so.
pub fn map_desc(desc: &str, mut f: impl FnMut(&str) -> Option<Option<Sym>>) -> Option<String> {
    let mut out = String::with_capacity(desc.len() + 8);
    let mut last = 0;
    for (a, b) in desc_spans(desc) {
        match f(&desc[a..b])? {
            Some(s) => {
                out.push_str(&desc[last..a]);
                out.push_str(s.as_str());
            }
            None => out.push_str(&desc[last..b]),
        }
        last = b;
    }
    out.push_str(&desc[last..]);
    Some(out)
}

#[derive(Debug, Clone)]
pub struct Member {
    pub kind: u8,
    pub name: Sym,
    pub desc: Sym,
    pub access: Option<u16>,
    pub has_code: bool,
    /// distinct string constants (set semantics), sorted by pointer
    pub strs: Vec<Sym>,
    pub calls: Vec<Ref3>,
    pub fields: Vec<(u8, Ref3)>,
    pub types: Vec<Option<Sym>>,
    pub ninsn: u32,
    pub ops: u32,
}

impl Member {
    pub fn bare(kind: u8, name: Sym, desc: Sym, access: Option<u16>) -> Self {
        Member { kind, name, desc, access, has_code: false, strs: vec![], calls: vec![], fields: vec![], types: vec![], ninsn: 0, ops: 0 }
    }
    pub fn key(&self) -> Key {
        (self.kind, self.name, self.desc)
    }
}

pub type MemId = u32;

#[derive(Debug, Default)]
pub struct Cls {
    pub name: Sym,
    pub parents: Vec<Sym>, // a set, in first-seen order
    pub members: IMap<Key, MemId>, // root members only
    pub strings: Vec<Sym>,         // a set
}

impl Cls {
    fn new(name: Sym) -> Self {
        Cls { name, ..Default::default() }
    }
    fn add_parent(&mut self, p: Sym) {
        if !self.parents.contains(&p) {
            self.parents.push(p);
        }
    }
}

#[derive(Default)]
pub struct Model {
    #[allow(dead_code)] // for debugging
    pub label: String,
    pub classes: IMap<Sym, Cls>,
    pub has_code: bool,
    pub mem: Vec<Member>,
    /// root -> classes other than the root that name the member (overrides,
    /// references through a subclass). Packs carry these as alias rows.
    pub mentions: IMap<MRef, Vec<Sym>>,
    /// root -> declared overrides with their code
    pub overrides: IMap<MRef, Vec<(Sym, MemId)>>,
    /// (class, static field) -> the string <clinit> loads right before storing it, when unique in the class
    pub labels: FxMap<(Sym, Sym), Sym>,
    anc: Vec<Vec<Sym>>, // by class index
}

impl Model {
    #[inline]
    pub fn m(&self, id: MemId) -> &Member {
        &self.mem[id as usize]
    }
    #[inline]
    pub fn has(&self, c: Sym) -> bool {
        self.classes.contains_key(&c)
    }
    pub fn member(&self, r: &MRef) -> Option<&Member> {
        self.classes.get(&r.0)?.members.get(&r.1).map(|&i| self.m(i))
    }

    pub fn from_jar(path: &Path, label: &str, code: bool) -> Result<Model, String> {
        Ok(Self::from_classes(read_jar(path, code)?, label, code))
    }

    pub fn from_classes(raw: Vec<crate::classfile::ClassInfo>, label: &str, code: bool) -> Model {
        let mut m = Model { label: label.into(), has_code: code, ..Default::default() };
        let mut decl: Vec<(Sym, Vec<MemId>)> = Vec::with_capacity(raw.len());
        // members first (parallel conversion), then the class table
        let members: Vec<Vec<Member>> = raw
            .par_iter()
            .map(|ci| {
                let mut ms = Vec::with_capacity(ci.fields.len() + ci.methods.len());
                for &(n, d, a) in &ci.fields {
                    ms.push(Member::bare(b'F', n, d, Some(a)));
                }
                for mi in &ci.methods {
                    let mut x = Member::bare(b'M', mi.name, mi.desc, Some(mi.access));
                    if code {
                        x.has_code = true;
                        let mut s = mi.strings.clone();
                        s.sort_by_key(|s| s.as_str().as_ptr() as usize);
                        s.dedup();
                        x.strs = s;
                        x.calls = mi.calls.clone();
                        x.fields = mi.fields.clone();
                        x.types = mi.types.clone();
                        x.ninsn = mi.ninsn;
                        x.ops = mi.ops;
                    }
                    ms.push(x);
                }
                ms
            })
            .collect();
        for (ci, ms) in raw.iter().zip(members) {
            let mut c = Cls::new(ci.name);
            if let Some(s) = ci.sup {
                c.add_parent(s);
            }
            for &i in &ci.interfaces {
                c.add_parent(i);
            }
            let mut strings = FxSet::default();
            let mut ids = Vec::with_capacity(ms.len());
            for x in ms {
                if code {
                    for &s in &x.strs {
                        if strings.insert(s) {
                            c.strings.push(s);
                        }
                    }
                }
                ids.push(m.mem.len() as MemId);
                m.mem.push(x);
            }
            decl.push((ci.name, ids));
            m.classes.insert(ci.name, c);
        }
        m.set_roots(&decl);
        if code {
            for ci in &raw {
                let Some(cl) = ci.methods.iter().find(|mi| mi.name.as_str() == "<clinit>") else { continue };
                let own: Vec<(Sym, Sym)> = cl.labels.iter().filter(|(r, _)| r.0 == ci.name).map(|(r, s)| (r.1, *s)).collect();
                for &(f, s) in &own {
                    if own.iter().filter(|x| x.1 == s).count() == 1 {
                        m.labels.insert((ci.name, f), s);
                    }
                }
            }
            for ci in &raw {
                for mi in &ci.methods {
                    for &(o, n, d) in &mi.calls {
                        m.mention(o, (b'M', n, d));
                    }
                    for &(_, (o, n, d)) in &mi.fields {
                        m.mention(o, (b'F', n, d));
                    }
                }
            }
        }
        m
    }

    fn mention(&mut self, owner: Sym, key: Key) {
        let Some(c) = self.classes.get(&owner) else { return };
        if c.members.contains_key(&key) {
            return;
        }
        if let Some(r) = self.resolve(owner, key) {
            let v = self.mentions.entry(r).or_default();
            if !v.contains(&owner) {
                v.push(owner);
            }
        }
    }


    fn finish_decl(m: &mut Model, decl: IMap<Sym, ISet<Key>>) {
        let mut d2 = Vec::with_capacity(decl.len());
        for (o, ks) in decl {
            let mut ids = Vec::with_capacity(ks.len());
            for (kind, n, d) in ks {
                ids.push(m.mem.len() as MemId);
                m.mem.push(Member::bare(kind, n, d, None));
            }
            d2.push((o, ids));
        }
        m.set_roots(&d2);
    }

    fn compute_ancestors(&mut self) {
        let n = self.classes.len();
        let mut anc = Vec::with_capacity(n);
        for i in 0..n {
            let c = &self.classes[i];
            let mut seen: Vec<Sym> = Vec::new();
            let mut s: FxSet<Sym> = FxSet::default();
            let mut todo: Vec<Sym> = c.parents.clone();
            todo.sort_by(|a, b| b.cmp(a));
            while let Some(p) = todo.pop() {
                if s.contains(&p) {
                    continue;
                }
                let Some(pc) = self.classes.get(&p) else { continue };
                s.insert(p);
                seen.push(p);
                let mut ps = pc.parents.clone();
                ps.sort_by(|a, b| b.cmp(a));
                todo.extend(ps);
            }
            anc.push(seen);
        }
        self.anc = anc;
    }

    pub fn ancestors(&self, name: Sym) -> &[Sym] {
        match self.classes.get_index_of(&name) {
            Some(i) => &self.anc[i],
            None => &[],
        }
    }

    fn set_roots(&mut self, decl: &[(Sym, Vec<MemId>)]) {
        self.compute_ancestors();
        // private members are not inherited: a same-named member below one is a new root
        let keys: FxMap<Sym, FxSet<Key>> = decl
            .iter()
            .map(|(o, ms)| (*o, ms.iter().filter(|&&i| self.m(i).access.is_none_or(|a| a & 0x0002 == 0)).map(|&i| self.m(i).key()).collect()))
            .collect();
        let roots: Vec<Vec<(Key, MemId)>> = decl
            .par_iter()
            .map(|(o, ms)| {
                let anc = self.ancestors(*o);
                ms.iter()
                    .filter_map(|&i| {
                        let k = self.m(i).key();
                        let inherited = anc.iter().any(|a| keys.get(a).is_some_and(|s| s.contains(&k)));
                        (!inherited).then_some((k, i))
                    })
                    .collect()
            })
            .collect();
        for ((o, _), rs) in decl.iter().zip(roots) {
            let c = self.classes.get_mut(o).unwrap();
            for (k, i) in rs {
                c.members.insert(k, i);
            }
        }
        for (o, ms) in decl {
            for &i in ms {
                let k = self.m(i).key();
                self.mention(*o, k);
                if self.m(i).has_code && !self.classes[o].members.contains_key(&k) {
                    if let Some(r) = self.resolve(*o, k) {
                        self.overrides.entry(r).or_default().push((*o, i));
                    }
                }
            }
        }
    }

    /// (root owner, key) that a reference through `owner` lands on.
    pub fn resolve(&self, owner: Sym, k: Key) -> Option<MRef> {
        let i = self.classes.get_index_of(&owner)?;
        if self.classes[i].members.contains_key(&k) {
            return Some((owner, k));
        }
        for &a in &self.anc[i] {
            if self.classes[&a].members.contains_key(&k) {
                return Some((a, k));
            }
        }
        None
    }

    /// Every root a reference through `owner` can land on (diamonds).
    pub fn resolve_all(&self, owner: Sym, k: Key) -> Vec<MRef> {
        let Some(i) = self.classes.get_index_of(&owner) else { return vec![] };
        std::iter::once(owner)
            .chain(self.anc[i].iter().copied())
            .filter(|o| self.classes[o].members.contains_key(&k))
            .map(|o| (o, k))
            .collect()
    }

    pub fn n_members(&self) -> usize {
        self.classes.values().map(|c| c.members.len()).sum()
    }
}

/// A build rebuilt from map-pack rows: source columns of remaps X__* (what
/// Python's `--a <key>` does) and/or target columns of remaps S__X.
pub struct RemapModel {
    m: Model,
    decl: IMap<Sym, ISet<Key>>,
}

impl RemapModel {
    pub fn new(label: &str) -> Self {
        RemapModel { m: Model { label: label.into(), ..Default::default() }, decl: IMap::default() }
    }
    fn cls(&mut self, c: Sym) -> &mut Cls {
        self.m.classes.entry(c).or_insert_with(|| Cls::new(c))
    }

    /// Source columns of remap X__T: class names, H rows, member names and descriptors.
    pub fn add_sources(&mut self, path: &Path) -> Result<(), String> {
        crate::remap::for_each_row(path, |r| match r[0] {
            "H" if r.len() >= 3 => {
                let p = intern(r[2]);
                self.cls(intern(r[1])).add_parent(p);
            }
            "C" if r.len() >= 2 => {
                self.cls(intern(r[1]));
            }
            "F" | "M" if r.len() >= 4 => {
                let c = intern(r[1]);
                self.cls(c);
                self.decl.entry(c).or_default().insert((r[0].as_bytes()[0], intern(r[2]), intern(r[3])));
            }
            _ => {}
        })
    }

    /// Target columns of remap S__X: C rows name X classes, F/M rows X members
    /// (incl. alias rows), H rows are carried to X names through the C rows.
    pub fn add_targets(&mut self, path: &Path) -> Result<(), String> {
        let (cls, mem, h) = crate::remap::read_remap(path)?;
        for (_, &x) in &cls {
            self.cls(x);
        }
        for (c, par) in h {
            let Some(&xc) = cls.get(&c) else { continue };
            let xp = cls.get(&par).copied().unwrap_or(par); // a parent outside the map keeps its name
            self.cls(xc).add_parent(xp);
        }
        for (_, t) in &mem {
            let (o, k, n, d) = *t;
            self.cls(o);
            self.decl.entry(o).or_default().insert((k, n, d));
        }
        Ok(())
    }

    pub fn finish(mut self) -> Model {
        Model::finish_decl(&mut self.m, self.decl);
        self.m
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn names() {
        assert!(real_class_name("com/bitwig/Device"));
        assert!(!real_class_name("com/bitwig/Foo"));
        assert!(!real_class_name("aBc"));
        assert!(!real_class_name("auXX"));
        assert!(real_class_name("auXY"));
        assert!(!real_class_name("abc$Inner"));
        assert_eq!(desc_types("(I[[LA;JLjava/lang/String;)LB;"), vec!["A", "java/lang/String", "B"]);
        assert_eq!(desc_types("L;LA;"), vec!["A"]);
        assert_eq!(map_desc("(LA;LB;)V", |n| Some(if n == "A" { Some(intern("Z")) } else { None })).unwrap(), "(LZ;LB;)V");
    }

    #[test]
    fn clinit_labels() {
        use crate::testutil::{class_bytes, ClassDef, Op};
        let ops = vec![
            Op::Ldc("one"), Op::Put("K", "a", "LK;"),
            Op::Ldc("two"), Op::Put("K", "b", "LK;"),
            Op::Put("K", "c", "LK;"), // no string since the last store: no label
            Op::Ldc("dup"), Op::Put("K", "d", "LK;"),
            Op::Ldc("dup"), Op::Put("K", "e", "LK;"), // shared label: neither keeps it
            Op::Ldc("x"), Op::Put("Other", "f", "LK;"),
        ];
        let b = class_bytes(&ClassDef { name: "K", sup: "java/lang/Object", fields: vec![], methods: vec![("<clinit>", "()V", ops)] });
        let m = Model::from_classes(vec![crate::classfile::parse_class(&b, true).unwrap()], "t", true);
        let l = |f: &str| m.labels.get(&(intern("K"), intern(f))).map(|s| s.as_str());
        assert_eq!((l("a"), l("b"), l("c"), l("d"), l("e")), (Some("one"), Some("two"), None, None, None));
        assert_eq!(m.labels.len(), 2);
    }
}
