//! Tiny class file assembler for tests.
use std::collections::HashMap;

/// Instructions the tests need.
pub enum Op<'a> {
    Ldc(&'a str),
    /// invokevirtual owner name desc
    Call(&'a str, &'a str, &'a str),
    /// getfield owner name desc
    Get(&'a str, &'a str, &'a str),
    /// putstatic owner name desc
    Put(&'a str, &'a str, &'a str),
    Aload0,
}

pub struct ClassDef<'a> {
    pub name: &'a str,
    pub sup: &'a str,
    pub fields: Vec<(&'a str, &'a str)>,
    pub methods: Vec<(&'a str, &'a str, Vec<Op<'a>>)>,
}

#[derive(Default)]
struct Pool {
    data: Vec<u8>,
    n: u16,
    idx: HashMap<Vec<u8>, u16>,
}

impl Pool {
    fn add(&mut self, e: Vec<u8>) -> u16 {
        if let Some(&i) = self.idx.get(&e) {
            return i;
        }
        self.n += 1;
        self.data.extend(&e);
        self.idx.insert(e, self.n);
        self.n
    }
    fn utf8(&mut self, s: &str) -> u16 {
        let mut e = vec![1];
        e.extend((s.len() as u16).to_be_bytes());
        e.extend(s.as_bytes());
        self.add(e)
    }
    fn two(&mut self, tag: u8, a: u16, b: Option<u16>) -> u16 {
        let mut e = vec![tag];
        e.extend(a.to_be_bytes());
        if let Some(b) = b {
            e.extend(b.to_be_bytes());
        }
        self.add(e)
    }
    fn class(&mut self, s: &str) -> u16 {
        let u = self.utf8(s);
        self.two(7, u, None)
    }
    fn member(&mut self, tag: u8, o: &str, n: &str, d: &str) -> u16 {
        let c = self.class(o);
        let (n, d) = (self.utf8(n), self.utf8(d));
        let nt = self.two(12, n, Some(d));
        self.two(tag, c, Some(nt))
    }
}

pub fn class_bytes(c: &ClassDef) -> Vec<u8> {
    let mut p = Pool::default();
    let this = p.class(c.name);
    let sup = p.class(c.sup);
    let code_attr = p.utf8("Code");
    let mut body = Vec::new();
    body.extend(0x0021u16.to_be_bytes()); // public super
    body.extend(this.to_be_bytes());
    body.extend(sup.to_be_bytes());
    body.extend(0u16.to_be_bytes()); // interfaces
    body.extend((c.fields.len() as u16).to_be_bytes());
    for (n, d) in &c.fields {
        body.extend(0x0001u16.to_be_bytes());
        body.extend(p.utf8(n).to_be_bytes());
        body.extend(p.utf8(d).to_be_bytes());
        body.extend(0u16.to_be_bytes());
    }
    body.extend((c.methods.len() as u16).to_be_bytes());
    for (n, d, ops) in &c.methods {
        body.extend(0x0001u16.to_be_bytes());
        body.extend(p.utf8(n).to_be_bytes());
        body.extend(p.utf8(d).to_be_bytes());
        body.extend(1u16.to_be_bytes());
        let mut code = Vec::new();
        for op in ops {
            match op {
                Op::Aload0 => code.push(0x2a),
                Op::Ldc(s) => {
                    let u = p.utf8(s);
                    let i = p.two(8, u, None);
                    code.push(0x13); // ldc_w
                    code.extend(i.to_be_bytes());
                }
                Op::Call(o, n, d) => {
                    code.push(0xb6);
                    code.extend(p.member(10, o, n, d).to_be_bytes());
                }
                Op::Get(o, n, d) => {
                    code.push(0xb4);
                    code.extend(p.member(9, o, n, d).to_be_bytes());
                }
                Op::Put(o, n, d) => {
                    code.push(0xb3);
                    code.extend(p.member(9, o, n, d).to_be_bytes());
                }
            }
        }
        code.push(0xb1); // return
        body.extend(code_attr.to_be_bytes());
        body.extend((12 + code.len() as u32).to_be_bytes());
        body.extend(8u16.to_be_bytes());
        body.extend(8u16.to_be_bytes());
        body.extend((code.len() as u32).to_be_bytes());
        body.extend(&code);
        body.extend(0u16.to_be_bytes());
        body.extend(0u16.to_be_bytes());
    }
    body.extend(0u16.to_be_bytes()); // class attributes
    let mut out = vec![0xca, 0xfe, 0xba, 0xbe, 0, 0, 0, 52];
    out.extend((p.n + 1).to_be_bytes());
    out.extend(&p.data);
    out.extend(body);
    out
}
