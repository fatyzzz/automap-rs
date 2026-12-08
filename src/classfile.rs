//! Minimal in-memory JVM class file reader (port of classfile.py).
//!
//! Never extracts anything to disk: obfuscated names like `aB` and `Ab` collide
//! on case-insensitive file systems. Jars are read into memory and their
//! entries parsed in parallel.
use crate::sym::{intern, Sym};
use rayon::prelude::*;
use std::io::Read;

pub type Ref3 = (Sym, Sym, Sym); // owner, name, desc

#[derive(Default, Debug, Clone)]
pub struct Method {
    pub name: Sym,
    pub desc: Sym,
    pub access: u16,
    pub strings: Vec<Sym>,
    pub calls: Vec<Ref3>,
    pub fields: Vec<(u8, Ref3)>,
    pub types: Vec<Option<Sym>>,
    pub ninsn: u32,
    pub ops: u32,
    /// putstatic target -> the last string constant loaded since the previous putstatic (constant labels)
    pub labels: Vec<(Ref3, Sym)>,
}

#[derive(Default, Debug)]
pub struct ClassInfo {
    pub name: Sym,
    #[allow(dead_code)]
    pub access: u16,
    pub sup: Option<Sym>,
    pub interfaces: Vec<Sym>,
    pub fields: Vec<(Sym, Sym, u16)>,
    pub methods: Vec<Method>,
}

impl Default for Sym {
    fn default() -> Self {
        crate::sym::empty()
    }
}

// Operand byte counts for fixed-length opcodes; -1 = variable length.
const fn op_len() -> [i8; 256] {
    let mut t = [0i8; 256];
    let pairs: [(usize, i8); 37] = [
        (0x10, 1), (0x11, 2), (0x12, 1), (0x13, 2), (0x14, 2),
        (0x15, 1), (0x16, 1), (0x17, 1), (0x18, 1), (0x19, 1),
        (0x36, 1), (0x37, 1), (0x38, 1), (0x39, 1), (0x3a, 1),
        (0x84, 2), (0xa9, 1),
        (0xb2, 2), (0xb3, 2), (0xb4, 2), (0xb5, 2),
        (0xb6, 2), (0xb7, 2), (0xb8, 2), (0xb9, 4), (0xba, 4),
        (0xbb, 2), (0xbc, 1), (0xbd, 2), (0xc0, 2), (0xc1, 2), (0xc5, 3),
        (0xc6, 2), (0xc7, 2), (0xc8, 4), (0xc9, 4), (0x00, 0),
    ];
    let mut i = 0;
    while i < pairs.len() {
        t[pairs[i].0] = pairs[i].1;
        i += 1;
    }
    let mut op = 0x99;
    while op < 0xa9 {
        t[op] = 2;
        op += 1;
    }
    t[0xaa] = -1;
    t[0xab] = -1;
    t[0xc4] = -1;
    t
}
static LEN: [i8; 256] = op_len();

#[derive(Clone, Copy)]
enum Cp {
    None,
    Utf(usize, usize), // byte range in data
    One(u8, u16),      // Class, String, MethodType, Module, Package
    Two(u8, u16, u16), // Field/Method/InterfaceMethod ref, NameAndType, Dynamic, InvokeDynamic
    Handle(u16),       // MethodHandle -> reference index
}

struct Pool<'a> {
    data: &'a [u8],
    cp: Vec<Cp>,
    syms: Vec<Option<Sym>>,
}

type R<T> = Result<T, String>;

fn u1(d: &[u8], p: usize) -> R<u8> {
    d.get(p).copied().ok_or_else(|| "truncated class file".to_string())
}
fn u2(d: &[u8], p: usize) -> R<u16> {
    Ok(((u1(d, p)? as u16) << 8) | u1(d, p + 1)? as u16)
}
fn u4(d: &[u8], p: usize) -> R<u32> {
    Ok(((u2(d, p)? as u32) << 16) | u2(d, p + 2)? as u32)
}

impl<'a> Pool<'a> {
    fn get(&self, k: usize) -> Cp {
        self.cp.get(k).copied().unwrap_or(Cp::None)
    }
    fn utf(&mut self, k: usize) -> R<Sym> {
        if let Some(Some(s)) = self.syms.get(k) {
            return Ok(*s);
        }
        match self.get(k) {
            Cp::Utf(a, b) => {
                let s = intern(&String::from_utf8_lossy(&self.data[a..b]));
                self.syms[k] = Some(s);
                Ok(s)
            }
            _ => Err(format!("cp #{} is not utf8", k)),
        }
    }
    fn cls(&mut self, k: usize) -> R<Option<Sym>> {
        if k == 0 {
            return Ok(None);
        }
        match self.get(k) {
            Cp::One(7, n) => Ok(Some(self.utf(n as usize)?)),
            _ => Err(format!("cp #{} is not a class", k)),
        }
    }
    fn reference(&mut self, k: usize) -> R<Ref3> {
        match self.get(k) {
            Cp::Two(_, c, nt) => {
                let o = self.cls(c as usize)?.unwrap_or_default();
                match self.get(nt as usize) {
                    Cp::Two(12, n, d) => Ok((o, self.utf(n as usize)?, self.utf(d as usize)?)),
                    _ => Err("bad name and type".into()),
                }
            }
            _ => Err(format!("cp #{} is not a member ref", k)),
        }
    }
}

enum Call {
    Ref(Ref3),
    Indy(u16),
}

pub fn parse_class(data: &[u8], with_code: bool) -> R<ClassInfo> {
    let d = data;
    let mut pos = 8;
    let n = u2(d, pos)? as usize;
    pos += 2;
    let mut cp = vec![Cp::None; n.max(1)];
    let mut i = 1;
    while i < n {
        let tag = u1(d, pos)?;
        match tag {
            1 => {
                let ln = u2(d, pos + 1)? as usize;
                if pos + 3 + ln > d.len() {
                    return Err("truncated utf8".into());
                }
                cp[i] = Cp::Utf(pos + 3, pos + 3 + ln);
                pos += 3 + ln;
            }
            3 | 4 => pos += 5,
            5 | 6 => {
                pos += 9;
                i += 1;
            }
            7 | 8 | 16 | 19 | 20 => {
                cp[i] = Cp::One(tag, u2(d, pos + 1)?);
                pos += 3;
            }
            9 | 10 | 11 | 12 | 17 | 18 => {
                cp[i] = Cp::Two(tag, u2(d, pos + 1)?, u2(d, pos + 3)?);
                pos += 5;
            }
            15 => {
                cp[i] = Cp::Handle(u2(d, pos + 2)?);
                pos += 4;
            }
            _ => return Err(format!("bad cp tag {}", tag)),
        }
        i += 1;
    }
    let mut pool = Pool { data: d, syms: vec![None; cp.len()], cp };
    let mut c = ClassInfo { access: u2(d, pos)?, ..Default::default() };
    let this = u2(d, pos + 2)? as usize;
    let sup = u2(d, pos + 4)? as usize;
    pos += 6;
    c.name = pool.cls(this)?.ok_or("class without a name")?;
    c.sup = pool.cls(sup)?;
    let ni = u2(d, pos)? as usize;
    pos += 2;
    for j in 0..ni {
        let k = u2(d, pos + 2 * j)? as usize;
        if let Some(s) = pool.cls(k)? {
            c.interfaces.push(s);
        }
    }
    pos += 2 * ni;
    let skip_attrs = |mut p: usize| -> R<usize> {
        let na = u2(d, p)?;
        p += 2;
        for _ in 0..na {
            p += 6 + u4(d, p + 2)? as usize;
        }
        Ok(p)
    };
    let nf = u2(d, pos)?;
    pos += 2;
    for _ in 0..nf {
        let acc = u2(d, pos)?;
        let nm = pool.utf(u2(d, pos + 2)? as usize)?;
        let ds = pool.utf(u2(d, pos + 4)? as usize)?;
        c.fields.push((nm, ds, acc));
        pos = skip_attrs(pos + 6)?;
    }
    let nm_ = u2(d, pos)?;
    pos += 2;
    let mut indy: Vec<Vec<Call>> = Vec::new();
    for _ in 0..nm_ {
        let acc = u2(d, pos)?;
        let mut m = Method {
            name: pool.utf(u2(d, pos + 2)? as usize)?,
            desc: pool.utf(u2(d, pos + 4)? as usize)?,
            access: acc,
            ..Default::default()
        };
        pos += 6;
        let na = u2(d, pos)?;
        pos += 2;
        let mut calls = Vec::new();
        for _ in 0..na {
            let an = u2(d, pos)? as usize;
            let alen = u4(d, pos + 2)? as usize;
            if with_code && pool.utf(an)?.as_str() == "Code" {
                let clen = u4(d, pos + 10)? as usize;
                walk(&mut pool, pos + 14, clen, &mut m, &mut calls)?;
            }
            pos += 6 + alen;
        }
        indy.push(calls);
        c.methods.push(m);
    }
    if with_code {
        link_indy(&mut pool, pos, &mut c, indy)?;
    }
    Ok(c)
}

/// Replace each invokedynamic placeholder by the methods its bootstrap
/// arguments point at (lambda body / method reference), in bytecode order.
fn link_indy(pool: &mut Pool, mut pos: usize, c: &mut ClassInfo, indy: Vec<Vec<Call>>) -> R<()> {
    let d = pool.data;
    let mut bsm: Vec<Vec<Ref3>> = Vec::new();
    let na = u2(d, pos)?;
    pos += 2;
    for _ in 0..na {
        let an = u2(d, pos)? as usize;
        let alen = u4(d, pos + 2)? as usize;
        if pool.utf(an)?.as_str() == "BootstrapMethods" {
            let mut q = pos + 8;
            for _ in 0..u2(d, pos + 6)? {
                let nargs = u2(d, q + 2)? as usize;
                let mut v = Vec::new();
                for j in 0..nargs {
                    let a = u2(d, q + 4 + 2 * j)? as usize;
                    if let Cp::Handle(r) = pool.get(a) {
                        if let Cp::Two(10 | 11, _, _) = pool.get(r as usize) {
                            v.push(pool.reference(r as usize)?);
                        }
                    }
                }
                bsm.push(v);
                q += 4 + 2 * nargs;
            }
        }
        pos += 6 + alen;
    }
    for (m, calls) in c.methods.iter_mut().zip(indy) {
        for call in calls {
            match call {
                Call::Ref(r) => m.calls.push(r),
                Call::Indy(k) => {
                    if let Cp::Two(_, b, _) = pool.get(k as usize) {
                        if let Some(v) = bsm.get(b as usize) {
                            m.calls.extend(v.iter().copied());
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn walk(pool: &mut Pool, start: usize, length: usize, m: &mut Method, calls: &mut Vec<Call>) -> R<()> {
    let d = pool.data;
    let end = start + length;
    let mut p = start;
    let mut h: u32 = 0;
    let mut n: u32 = 0;
    let mut last: Option<Sym> = None;
    while p < end {
        let op = u1(d, p)?;
        n += 1;
        h = h.wrapping_mul(31).wrapping_add(op as u32);
        match op {
            0x12 | 0x13 => {
                let k = if op == 0x12 { u1(d, p + 1)? as usize } else { u2(d, p + 1)? as usize };
                match pool.get(k) {
                    Cp::One(8, s) => {
                        let s = pool.utf(s as usize)?;
                        m.strings.push(s);
                        last = Some(s);
                    }
                    Cp::One(7, s) => {
                        let s = pool.utf(s as usize)?;
                        m.types.push(Some(s))
                    }
                    _ => {}
                }
            }
            0xb2..=0xb5 => {
                let r = pool.reference(u2(d, p + 1)? as usize)?;
                m.fields.push((op, r));
                if op == 0xb3 {
                    if let Some(s) = last.take() {
                        m.labels.push((r, s));
                    }
                }
            }
            0xb6..=0xb9 => calls.push(Call::Ref(pool.reference(u2(d, p + 1)? as usize)?)),
            0xba => calls.push(Call::Indy(u2(d, p + 1)?)),
            0xbb | 0xbd | 0xc0 | 0xc1 | 0xc5 => {
                let t = pool.cls(u2(d, p + 1)? as usize)?;
                m.types.push(t)
            }
            _ => {}
        }
        let ln = LEN[op as usize];
        if ln >= 0 {
            p += 1 + ln as usize;
        } else if op == 0xc4 {
            p += if u1(d, p + 1)? == 0x84 { 6 } else { 4 };
        } else {
            let mut q = p + 1;
            q += (4 - (q - start) % 4) % 4;
            if op == 0xaa {
                let lo = u4(d, q + 4)? as i32 as i64;
                let hi = u4(d, q + 8)? as i32 as i64;
                p = (q as i64 + 12 + 4 * (hi - lo + 1)) as usize;
            } else {
                let np = u4(d, q + 4)? as i32 as i64;
                p = (q as i64 + 8 + 8 * np) as usize;
            }
        }
    }
    m.ninsn = n;
    m.ops = h;
    Ok(())
}

/// Every `.class` entry (outside META-INF) of a jar held in memory, in
/// central-directory order.
pub fn class_entries(bytes: &[u8]) -> R<Vec<Vec<u8>>> {
    let z = zip::ZipArchive::new(std::io::Cursor::new(bytes)).map_err(|e| e.to_string())?;
    let names: Vec<usize> = (0..z.len())
        .filter(|&i| {
            z.name_for_index(i)
                .and_then(|r| r.ok())
                .is_some_and(|n| n.ends_with(".class") && !n.starts_with("META-INF/"))
        })
        .collect();
    names
        .par_chunks(256)
        .map_init(
            || z.clone(),
            |z, chunk| -> R<Vec<Vec<u8>>> {
                let mut out = Vec::with_capacity(chunk.len());
                for &i in chunk {
                    let mut f = z.by_index(i).map_err(|e| e.to_string())?;
                    let mut v = Vec::with_capacity(f.size() as usize);
                    f.read_to_end(&mut v).map_err(|e| e.to_string())?;
                    out.push(v);
                }
                Ok(out)
            },
        )
        .collect::<R<Vec<_>>>()
        .map(|v| v.into_iter().flatten().collect())
}

/// Every class of a jar, parsed in memory, in jar order (a later duplicate
/// name replaces the earlier one in place, like a Python dict).
pub fn read_jar(path: &std::path::Path, with_code: bool) -> R<Vec<ClassInfo>> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {}", path.display(), e))?;
    read_jar_bytes(&bytes, with_code).map_err(|e| format!("{}: {}", path.display(), e))
}

pub fn read_jar_bytes(bytes: &[u8], with_code: bool) -> R<Vec<ClassInfo>> {
    let entries = class_entries(bytes)?;
    let parsed: Vec<ClassInfo> = entries.par_iter().map(|e| parse_class(e, with_code)).collect::<R<_>>()?;
    let mut idx = crate::sym::FxMap::default();
    let mut out: Vec<ClassInfo> = Vec::with_capacity(parsed.len());
    for c in parsed {
        if let Some(&k) = idx.get(&c.name) {
            out[k] = c;
        } else {
            idx.insert(c.name, out.len());
            out.push(c);
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{class_bytes, ClassDef, Op};
    #[test]
    fn parses_names_and_code() {
        let b = class_bytes(&ClassDef {
            name: "com/bw/Engine",
            sup: "java/lang/Object",
            fields: vec![("core", "Lab;")],
            methods: vec![("start", "()V", vec![Op::Ldc("hi"), Op::Aload0, Op::Get("com/bw/Engine", "core", "Lab;"), Op::Call("ab", "go", "(I)V")])],
        });
        let c = parse_class(&b, true).unwrap();
        assert_eq!(c.name.as_str(), "com/bw/Engine");
        assert_eq!(c.sup.unwrap().as_str(), "java/lang/Object");
        assert_eq!((c.fields[0].0.as_str(), c.fields[0].1.as_str()), ("core", "Lab;"));
        let m = &c.methods[0];
        assert_eq!((m.name.as_str(), m.desc.as_str()), ("start", "()V"));
        assert_eq!(m.strings.iter().map(|s| s.as_str()).collect::<Vec<_>>(), vec!["hi"]);
        assert_eq!(m.calls, vec![(intern("ab"), intern("go"), intern("(I)V"))]);
        assert_eq!(m.fields[0].1, (intern("com/bw/Engine"), intern("core"), intern("Lab;")));
        assert_eq!(m.ninsn, 5);
        assert!(parse_class(&b[..20], true).is_err());
    }
}
