//! Interned strings and the hashers used everywhere.
//!
//! A `Sym` is a `&'static str` that went through the global interner, so two
//! syms are equal iff they point at the same bytes: comparing and hashing is
//! one machine word. Ordering is by string content (same as Python's sort).
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::{Mutex, OnceLock};

#[derive(Clone, Copy)]
pub struct Sym(&'static str);

impl Sym {
    #[inline]
    pub fn as_str(self) -> &'static str {
        self.0
    }
}

impl PartialEq for Sym {
    #[inline]
    fn eq(&self, o: &Self) -> bool {
        std::ptr::eq(self.0.as_ptr(), o.0.as_ptr()) && self.0.len() == o.0.len()
    }
}
impl Eq for Sym {}
impl Hash for Sym {
    #[inline]
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_usize(self.0.as_ptr() as usize);
    }
}
impl Ord for Sym {
    fn cmp(&self, o: &Self) -> Ordering {
        if self == o {
            Ordering::Equal
        } else {
            self.0.cmp(o.0)
        }
    }
}
impl PartialOrd for Sym {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl fmt::Display for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}
impl fmt::Debug for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

const SHARDS: usize = 64;
type Shard = Mutex<HashSet<&'static str, FxBuild>>;

fn shards() -> &'static [Shard] {
    static S: OnceLock<Vec<Shard>> = OnceLock::new();
    S.get_or_init(|| (0..SHARDS).map(|_| Mutex::new(HashSet::default())).collect())
}

/// The interned sym for `s` (allocated once per distinct string, never freed).
pub fn intern(s: &str) -> Sym {
    let mut h = StrHash::new();
    h.str(s);
    let shard = &shards()[(h.finish() as usize) % SHARDS];
    let mut g = shard.lock().unwrap();
    if let Some(&x) = g.get(s) {
        return Sym(x);
    }
    let x: &'static str = Box::leak(s.to_owned().into_boxed_str());
    g.insert(x);
    Sym(x)
}

pub fn empty() -> Sym {
    static E: OnceLock<Sym> = OnceLock::new();
    *E.get_or_init(|| intern(""))
}

/// FxHash-style word hasher with a final avalanche (keys are often pointers
/// whose low bits are zero).
#[derive(Default, Clone, Copy)]
pub struct Fx(u64);

const K: u64 = 0xf135_7aea_2e62_a9c5;

impl Hasher for Fx {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(b));
        }
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.wrapping_add(i)).wrapping_mul(K);
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.write_u64(i as u64)
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.write_u64(i as u64)
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64)
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

pub type FxBuild = BuildHasherDefault<Fx>;
pub type FxMap<K, V> = HashMap<K, V, FxBuild>;
pub type FxSet<K> = HashSet<K, FxBuild>;
pub type IMap<K, V> = indexmap::IndexMap<K, V, FxBuild>;
pub type ISet<K> = indexmap::IndexSet<K, FxBuild>;

/// Streaming 64-bit hash of a byte sequence (FNV-1a + final mix): the hash of
/// a string built from pieces equals the hash of the pieces fed in order, so
/// feature strings never have to be materialized. Also records whether a '?'
/// was written (the "exact signature" test).
#[derive(Clone, Copy)]
pub struct StrHash {
    h: u64,
    pub q: bool,
}

impl StrHash {
    #[inline]
    pub fn new() -> Self {
        StrHash { h: 0xcbf2_9ce4_8422_2325, q: false }
    }
    #[inline]
    pub fn bytes(&mut self, b: &[u8]) {
        for &c in b {
            self.h ^= c as u64;
            self.h = self.h.wrapping_mul(0x100_0000_01b3);
            self.q |= c == b'?';
        }
    }
    #[inline]
    pub fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes())
    }
    #[inline]
    pub fn byte(&mut self, c: u8) {
        self.bytes(&[c])
    }
    #[inline]
    pub fn finish(&self) -> u64 {
        let mut x = self.h;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }
}

impl Default for StrHash {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interning() {
        let a = intern("abc");
        let b = intern(&String::from("abc"));
        assert_eq!(a, b);
        assert_ne!(a, intern("abd"));
        assert!(intern("a") < intern("b"));
        let mut h1 = StrHash::new();
        h1.str("ab");
        h1.str("c?");
        let mut h2 = StrHash::new();
        h2.str("abc?");
        assert_eq!(h1.finish(), h2.finish());
        assert!(h1.q);
    }
}
