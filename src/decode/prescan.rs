//! Pre-scan: class every export expression row as proof or not, in
//! one reverse pass over a seekable lean4export file.
//!
//! The result is a hint, never an input validation result: the
//! main pass alone decides input errors, and it verifies the hint as it
//! decodes. Any line shape this scanner does not recognise, an I/O failure,
//! sparse or out-of-order row ids, or more rows than the storage limit admits
//! stops the scan, and the run uses streaming mode.
//!
//! Classification: a row's class is final when the reverse pass reaches it,
//! because every referrer comes later in the file.
//! - A theorem's value root confers proof; every other declaration root
//!   (types, definition and opaque values, inductive, quotient and recursor
//!   fields) confers permanent.
//! - A permanent row makes its children permanent; an unreached row confers
//!   nothing; a proof row makes its children proof at once.
//! - A proof child below the first row of its parent's block is permanent.
//!   The block's first row is known only when the reverse pass reaches the
//!   previous declaration record, so proof parents' children are recorded and
//!   upgraded then, before any row of an earlier block is reached.
//!
//! The file is read backwards in windows; each window is parsed forwards, so
//! the parser finds line ends itself, and its records are then classified in
//! reverse. Common layouts are matched byte for byte on a window followed by
//! zero padding; any other line goes through `serde_json`.
use crate::syntax::expressions::Hint;
use serde_json::Value;
use std::fs::File;
use std::os::unix::fs::FileExt;

const NONE: u32 = u32::MAX;
const DECL: u32 = u32::MAX - 1;
/// A row whose id was not converted; its id is the expected next id.
const SKIPPED: u32 = u32::MAX - 2;
const WINDOW: usize = 8 << 20;
const MAX_LINE: usize = crate::resource::profile::RECORD_BYTES;
/// Bytes a fast layout may read past its line start; also the zero padding
/// kept after each window's data.
const READ_LIMIT: usize = 256;
const PERMANENT: u8 = 2;
const PROOF: u8 = 1;
/// More rows than the storage limit admits at 16 bytes per row cannot be
/// checked; the scan stops before allocating for them.
const MAX_ROWS: usize = (crate::resource::profile::MANAGED_LIVE_BYTES / 16) as usize;
/// The input limit the main pass enforces; a longer file is not scanned.
const MAX_INPUT: u64 = crate::resource::profile::INPUT_BYTES;
/// Children of proof rows awaiting their block's start: one block's worth.
/// A block that needs more stops the scan (64 MiB of scratch).
const MAX_PROOF_KIDS: usize = 1 << 24;

/// Push without aborting on allocation failure.
#[inline(always)]
fn try_push<T>(values: &mut Vec<T>, value: T) -> Option<()> {
    if values.len() == values.capacity() {
        values.try_reserve(values.capacity().max(64)).ok()?;
    }
    values.push(value);
    Some(())
}

/// Scan `file` from its end. None selects streaming mode.
pub(crate) fn scan(file: &File) -> Option<Hint> {
    pack(Scan::run(file)?)
}

fn pack(scan: Scan) -> Option<Hint> {
    let rows = u32::try_from(scan.total).ok()?;
    let mut words = Vec::new();
    words.try_reserve_exact(scan.total.div_ceil(64)).ok()?;
    // Class bytes are 0, 1 (proof) or 2 (permanent). Gather the
    // low bits of eight little-endian bytes into one output byte. The
    // fixed-size full-word case has no tail checks in its inner loop.
    let (groups, tail) = scan.bits.as_chunks::<64>();
    for group in groups {
        let mut word = 0u64;
        for (index, bytes) in group.as_chunks::<8>().0.iter().enumerate() {
            let low_bits = u64::from_le_bytes(*bytes) & 0x0101_0101_0101_0101;
            let byte = low_bits.wrapping_mul(0x0102_0408_1020_4080) >> 56;
            word |= byte << (index * 8);
        }
        words.push(word);
    }
    if !tail.is_empty() {
        let mut word = 0;
        for (index, &class) in tail.iter().enumerate() {
            word |= u64::from(class == PROOF) << index;
        }
        words.push(word);
    }
    Some(Hint { words, rows })
}

/// `n` zero bytes from the allocator's zeroed path (fresh pages for large
/// requests, so nothing is written up front). None when allocation fails.
fn zeroed(n: usize) -> Option<Vec<u8>> {
    if n == 0 {
        return Some(Vec::new());
    }
    let layout = std::alloc::Layout::array::<u8>(n).ok()?;
    // SAFETY: the layout has a nonzero size.
    let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
    if ptr.is_null() {
        return None;
    }
    // SAFETY: allocated by the global allocator with the layout of n bytes,
    // all initialized to zero; the Vec takes ownership of that allocation.
    Some(unsafe { Vec::from_raw_parts(ptr, n, n) })
}

/// One parsed line: an expression row (`id`, children) or, with `id == DECL`,
/// a declaration whose roots are `roots[kids[0]..kids[1]]`.
#[derive(Clone, Copy)]
struct Rec {
    id: u32,
    kids: [u32; 3],
}

enum Line {
    Row(Rec),
    Skip,
    Decl,
}

/// Little-endian word of up to eight literal bytes.
const fn word(b: &[u8]) -> u64 {
    let mut w = 0u64;
    let mut k = 0;
    while k < b.len() {
        w |= (b[k] as u64) << (8 * k);
        k += 1;
    }
    w
}
const fn low(n: usize) -> u64 {
    if n >= 8 {
        u64::MAX
    } else {
        (1u64 << (8 * n)) - 1
    }
}

/// A cursor over a line followed by at least READ_LIMIT bytes (zero padding
/// included). Reads are bounds-checked; a layout that would read past the
/// slice fails the match instead.
struct C<'a> {
    s: &'a [u8],
    i: usize,
}
impl C<'_> {
    #[inline(always)]
    fn ld8(&self, k: usize) -> Option<u64> {
        let at = self.i.checked_add(k)?;
        let bytes = self.s.get(at..at.checked_add(8)?)?;
        Some(u64::from_le_bytes(bytes.try_into().ok()?))
    }
    #[inline(always)]
    fn byte(&self, k: usize) -> Option<u8> {
        self.s.get(self.i.checked_add(k)?).copied()
    }
    /// Whether the next `lit.len() <= 8` bytes equal `lit`; advance past them.
    #[inline(always)]
    fn is(&mut self, lit: &[u8]) -> Option<()> {
        debug_assert!(lit.len() <= 8);
        (self.ld8(0)? & low(lit.len()) == word(lit)).then(|| self.i += lit.len())
    }
    /// A literal of any length.
    #[inline(always)]
    fn lit(&mut self, lit: &[u8]) -> Option<()> {
        let at = self.i;
        (self.s.get(at..at.checked_add(lit.len())?)? == lit).then(|| self.i += lit.len())
    }
    /// A decimal number of 1 to 10 digits below SKIPPED. Eight bytes are
    /// classified and converted at once.
    #[inline(always)]
    fn num(&mut self) -> Option<u32> {
        let w = self.ld8(0)?;
        let len = nondigit(w) as usize;
        if len == 0 {
            return None;
        }
        let mut v = (w & 0x0F0F_0F0F_0F0F_0F0F) << (64 - 8 * len as u32);
        v = (v.wrapping_mul(10) + (v >> 8)) & 0x00FF_00FF_00FF_00FF;
        v = (v.wrapping_mul(100) + (v >> 16)) & 0x0000_FFFF_0000_FFFF;
        v = (v.wrapping_mul(10000) + (v >> 32)) & 0xFFFF_FFFF;
        self.i += len;
        if len < 8 {
            return Some(v as u32);
        }
        let mut n = v;
        let mut extra = 0;
        while let Some(d) = self
            .byte(0)
            .map(|b| b.wrapping_sub(b'0'))
            .filter(|d| *d < 10)
        {
            n = n * 10 + u64::from(d);
            self.i += 1;
            extra += 1;
            if extra > 2 {
                return None;
            }
        }
        (n < u64::from(SKIPPED)).then_some(n as u32)
    }
    /// Skip a decimal number of 1 to 10 digits without converting it.
    #[inline(always)]
    fn digits(&mut self) -> Option<()> {
        let len = nondigit(self.ld8(0)?) as usize;
        if len == 0 {
            return None;
        }
        self.i += len;
        let mut total = len;
        while self.byte(0)?.is_ascii_digit() {
            self.i += 1;
            total += 1;
            if total > 10 {
                return None;
            }
        }
        Some(())
    }
    /// A binder-info value and its closing quote.
    #[inline(always)]
    fn binder_word(&mut self) -> Option<()> {
        let n = match (self.byte(0)?, self.byte(1)?) {
            (b'd', _) => 7,
            (b'i', b'm') => 8,
            (b'i', b'n') => 12,
            (b's', _) => 14,
            _ => return None,
        };
        (self.byte(n)? == b'"').then(|| self.i += n + 1)
    }
    /// `,"body":B,"name":N,"type":T`: (body, type).
    #[inline(always)]
    fn binder_tail(&mut self) -> Option<[u32; 3]> {
        self.is(b",\"body\":")?;
        let body = self.num()?;
        self.is(b",\"name\":")?;
        self.digits()?;
        self.is(b",\"type\":")?;
        let ty = self.num()?;
        Some([body, ty, NONE])
    }
    /// The line must end here; returns the index of its newline.
    #[inline(always)]
    fn eol(&self) -> Option<usize> {
        (self.byte(0)? == b'\n').then_some(self.i)
    }
}

#[inline(always)]
fn nondigit(w: u64) -> u32 {
    let high = |x: u64| (x & 0xF0F0_F0F0_F0F0_F0F0) ^ 0x3030_3030_3030_3030;
    (high(w) | high(w.wrapping_add(0x0606_0606_0606_0606))).trailing_zeros() / 8
}

/// The index of the first newline in `s`, eight bytes at a time.
#[inline(always)]
fn newline(s: &[u8]) -> Option<usize> {
    let mut i = 0;
    while let Some(bytes) = s.get(i..i + 8) {
        let w = u64::from_le_bytes(bytes.try_into().ok()?);
        let x = w ^ 0x0A0A_0A0A_0A0A_0A0A;
        let z = x.wrapping_sub(0x0101_0101_0101_0101) & !x & 0x8080_8080_8080_8080;
        if z != 0 {
            return Some(i + z.trailing_zeros() as usize / 8);
        }
        i += 8;
    }
    s[i..].iter().position(|&b| b == b'\n').map(|k| i + k)
}

/// The dominant layouts (applications, binders, constants and name or level
/// records), parsed by unchecked reads. Returns the record (None for a
/// skipped line) and the start of the next line; None overall sends the
/// line to the checked paths.
///
/// Safety contract, checked by `lines`: `data[i..]` holds at least
/// READ_LIMIT bytes, and a newline ends every line before the padding. Each
/// layout reads fewer than READ_LIMIT bytes past `i` (the longest, a
/// constant with twelve universe arguments, reads under 180), except the
/// name and level scan, which reads eight bytes at a time and stops at the
/// word holding the line's newline.
/// Unchecked reads for `tight` (see its safety contract).
#[derive(Clone, Copy)]
struct Tight(*const u8);
impl Tight {
    #[inline(always)]
    fn ld8(self, k: usize) -> u64 {
        // SAFETY: within tight's read bound.
        unsafe { (self.0.add(k) as *const u64).read_unaligned() }.to_le()
    }
    #[inline(always)]
    fn at(self, k: usize) -> u8 {
        // SAFETY: within tight's read bound.
        unsafe { *self.0.add(k) }
    }
    #[inline(always)]
    fn is(self, k: usize, lit: &[u8]) -> bool {
        self.ld8(k) & low(lit.len()) == word(lit)
    }
    /// A decimal number of 1 to 10 digits below SKIPPED, and its length.
    #[inline(always)]
    fn num(self, k: usize) -> Option<(u32, usize)> {
        let w = self.ld8(k);
        let len = nondigit(w) as usize;
        if len == 0 {
            return None;
        }
        let mut v = (w & 0x0F0F_0F0F_0F0F_0F0F) << (64 - 8 * len as u32);
        v = (v.wrapping_mul(10) + (v >> 8)) & 0x00FF_00FF_00FF_00FF;
        v = (v.wrapping_mul(100) + (v >> 16)) & 0x0000_FFFF_0000_FFFF;
        v = (v.wrapping_mul(10000) + (v >> 32)) & 0xFFFF_FFFF;
        if len < 8 {
            return Some((v as u32, len));
        }
        let mut n = v;
        let mut j = 8;
        while j < 11 {
            let d = self.at(k + j).wrapping_sub(b'0');
            if d >= 10 {
                break;
            }
            n = n * 10 + u64::from(d);
            j += 1;
        }
        (j <= 10 && n < u64::from(SKIPPED)).then_some((n as u32, j))
    }
    /// The length of the digit run at k (1 to 10).
    #[inline(always)]
    fn digits(self, k: usize) -> Option<usize> {
        let len = nondigit(self.ld8(k)) as usize;
        if len == 0 {
            return None;
        }
        let mut j = len;
        while j < 11 && self.at(k + j).is_ascii_digit() {
            j += 1;
        }
        (j <= 10).then_some(j)
    }
    /// A binder-info value and its closing quote: its length.
    #[inline(always)]
    fn binder_word(self, k: usize) -> Option<usize> {
        let n = match (self.at(k), self.at(k + 1)) {
            (b'd', _) => 7,
            (b'i', b'm') => 8,
            (b'i', b'n') => 12,
            (b's', _) => 14,
            _ => return None,
        };
        (self.at(k + n) == b'"').then_some(n + 1)
    }
    /// `,"body":B,"name":N,"type":T` at k: (body, type, end).
    #[inline(always)]
    fn binder_tail(self, k: usize) -> Option<(u32, u32, usize)> {
        if !self.is(k, b",\"body\":") {
            return None;
        }
        let (b, n) = self.num(k + 8)?;
        let k = k + 8 + n;
        if !self.is(k, b",\"name\":") {
            return None;
        }
        let k = k + 8 + self.digits(k + 8)?;
        if !self.is(k, b",\"type\":") {
            return None;
        }
        let (t, n) = self.num(k + 8)?;
        Some((b, t, k + 8 + n))
    }
}

#[inline(always)]
fn tight(data: &[u8], i: usize) -> Option<(Option<Rec>, usize)> {
    debug_assert!(i + READ_LIMIT <= data.len());
    let p = Tight(data.as_ptr());
    let row = |a: u32, b: u32| {
        Some(Rec {
            id: SKIPPED,
            kids: [a, b, NONE],
        })
    };
    let h = p.ld8(i);
    if h == word(b"{\"app\":{") {
        if !p.is(i + 8, b"\"arg\":") {
            return None;
        }
        let (a, n) = p.num(i + 14)?;
        let q = i + 14 + n;
        if !p.is(q, b",\"fn\":") {
            return None;
        }
        let (f, n) = p.num(q + 6)?;
        let q = q + 6 + n;
        if !p.is(q, b"},\"ie\":") {
            return None;
        }
        let q = q + 7 + p.digits(q + 7)?;
        if !p.is(q, b"}\n") {
            return None;
        }
        return Some((row(a, f), q + 2));
    }
    if p.is(i, b"{\"ie\":") {
        let q = i + 6 + p.digits(i + 6)?;
        if !(p.is(q, b",\"lam\":{") && p.is(q + 8, b"\"binderI") && p.is(q + 16, b"nfo\":\"")) {
            return None;
        }
        let q = q + 22;
        let q = q + p.binder_word(q)?;
        let (b, t, q) = p.binder_tail(q)?;
        if !p.is(q, b"}}\n") {
            return None;
        }
        return Some((row(b, t), q + 3));
    }
    if h == word(b"{\"forall") {
        if !(p.is(i + 8, b"E\":{\"bin") && p.is(i + 16, b"derInfo\"") && p.is(i + 24, b":\"")) {
            return None;
        }
        let q = i + 26;
        let q = q + p.binder_word(q)?;
        let (b, t, q) = p.binder_tail(q)?;
        if !p.is(q, b"},\"ie\":") {
            return None;
        }
        let q = q + 7 + p.digits(q + 7)?;
        if !p.is(q, b"}\n") {
            return None;
        }
        return Some((row(b, t), q + 2));
    }
    if h & low(6) == word(b"{\"in\":") || h & low(6) == word(b"{\"il\":") {
        // Name and level records carry no expression references.
        let mut q = i + 6;
        loop {
            let x = p.ld8(q) ^ 0x0A0A_0A0A_0A0A_0A0A;
            let z = x.wrapping_sub(0x0101_0101_0101_0101) & !x & 0x8080_8080_8080_8080;
            if z != 0 {
                return Some((None, q + z.trailing_zeros() as usize / 8 + 1));
            }
            q += 8;
        }
    }
    if h == word(b"{\"const\"") {
        if !(p.is(i + 8, b":{\"name\"") && p.is(i + 16, b":")) {
            return None;
        }
        let mut q = i + 17;
        q += p.digits(q)?;
        if !p.is(q, b",\"us\":[") {
            return None;
        }
        q += 7;
        let mut k = 0;
        while p.at(q) != b']' {
            if k == 12 {
                return None;
            }
            q += p.digits(q)?;
            if p.at(q) == b',' {
                q += 1;
            }
            k += 1;
        }
        if !p.is(q, b"]},\"ie\":") {
            return None;
        }
        let q = q + 8 + p.digits(q + 8)?;
        if !p.is(q, b"}\n") {
            return None;
        }
        return Some((
            Some(Rec {
                id: SKIPPED,
                kids: [NONE; 3],
            }),
            q + 2,
        ));
    }
    None
}

/// The number ending just before `end`, with `key` before it.
fn num_back(s: &[u8], end: usize, key: &[u8]) -> Option<(u32, usize)> {
    let mut i = end;
    while i > 0 && s.get(i - 1)?.is_ascii_digit() {
        i -= 1;
    }
    if i == end || end - i > 10 || i < key.len() || s.get(i - key.len()..i)? != key {
        return None;
    }
    let mut n: u64 = 0;
    for &b in s.get(i..end)? {
        n = n * 10 + u64::from(b - b'0');
    }
    (n < u64::from(DECL)).then_some((n as u32, i - key.len()))
}

/// The dominant layouts. Returns what the line is and the index of its
/// newline; None sends the line to the general path. `s` starts at the line
/// and is followed by the window's padding.
#[inline(always)]
fn fast(s: &[u8], roots: &mut Vec<(u32, u8)>) -> Option<(Line, usize)> {
    let mut c = C { s, i: 0 };
    let row = |id, kids| Line::Row(Rec { id, kids });
    let head = c.ld8(0)?;
    if head == word(b"{\"app\":{") {
        // `{"app":{"arg":A,"fn":F},"ie":I}`: the row id is implied by the
        // reverse pass's dense order and is not converted.
        c.i = 8;
        c.is(b"\"arg\":")?;
        let a = c.num()?;
        c.is(b",\"fn\":")?;
        let f = c.num()?;
        c.is(b"},\"ie\":")?;
        c.digits()?;
        c.is(b"}")?;
        return Some((row(SKIPPED, [a, f, NONE]), c.eol()?));
    }
    if head == word(b"{\"forall") {
        c.lit(b"{\"forallE\":{\"binderInfo\":\"")?;
        c.binder_word()?;
        let kids = c.binder_tail()?;
        c.is(b"},\"ie\":")?;
        c.digits()?;
        c.is(b"}")?;
        return Some((row(SKIPPED, kids), c.eol()?));
    }
    if head & low(6) == word(b"{\"in\":") || head & low(6) == word(b"{\"il\":") {
        // Name and level records carry no expression references.
        return Some((Line::Skip, newline(s)?));
    }
    if head == word(b"{\"const\"") {
        c.lit(b"{\"const\":{\"name\":")?;
        c.digits()?;
        c.is(b",\"us\":[")?;
        while c.byte(0)? != b']' {
            if c.i > READ_LIMIT - 64 {
                return None;
            }
            c.digits()?;
            if c.byte(0)? == b',' {
                c.i += 1;
            }
        }
        c.is(b"]},\"ie\":")?;
        c.digits()?;
        c.is(b"}")?;
        return Some((row(SKIPPED, [NONE; 3]), c.eol()?));
    }
    if head & low(6) == word(b"{\"ie\":") {
        c.i = 6;
        let id = c.num()?;
        c.is(b",\"")?;
        let kids = match (c.byte(0)?, c.byte(1)?) {
            (b'l', b'a') => {
                c.lit(b"lam\":{\"binderInfo\":\"")?;
                c.binder_word()?;
                let kids = c.binder_tail()?;
                c.is(b"}}")?;
                kids
            }
            (b'l', _) => {
                c.lit(b"letE\":{\"body\":")?;
                let body = c.num()?;
                c.is(b",\"name\":")?;
                c.digits()?;
                c.lit(b",\"nondep\":")?;
                c.lit(b"false").or_else(|| c.lit(b"true"))?;
                c.is(b",\"type\":")?;
                let ty = c.num()?;
                c.lit(b",\"value\":")?;
                let value = c.num()?;
                c.is(b"}}")?;
                [body, ty, value]
            }
            (b'p', _) => {
                c.lit(b"proj\":{\"idx\":")?;
                c.digits()?;
                c.lit(b",\"struct\":")?;
                let target = c.num()?;
                c.lit(b",\"typeName\":")?;
                c.digits()?;
                c.is(b"}}")?;
                [target, NONE, NONE]
            }
            (b's', b'o') => {
                c.lit(b"sort\":")?;
                c.digits()?;
                c.is(b"}")?;
                [NONE; 3]
            }
            // Literal payloads are leaves; their contents are not needed.
            (b'n', _) | (b's', _) => return Some((row(id, [NONE; 3]), newline(s)?)),
            _ => return None,
        };
        return Some((row(id, kids), c.eol()?));
    }
    if head == word(b"{\"bvar\":") {
        c.i = 8;
        c.digits()?;
        c.is(b",\"ie\":")?;
        let id = c.num()?;
        c.is(b"}")?;
        return Some((row(id, [NONE; 3]), c.eol()?));
    }
    // thm, def, opaque: `...,"type":T,"value":V}}`; axiom: `...,"type":T}}`.
    let thm = s.starts_with(b"{\"thm\":{");
    let valued = thm || s.starts_with(b"{\"def\":{") || s.starts_with(b"{\"opaque\":{");
    if !valued && !s.starts_with(b"{\"axiom\":{") {
        return None;
    }
    let e = newline(s)?;
    let n = e.checked_sub(2)?;
    (s.get(n..e)? == b"}}").then_some(())?;
    if valued {
        let (value, at) = num_back(s, n, b"\"value\":")?;
        (s.get(at.checked_sub(1)?) == Some(&b',')).then_some(())?;
        let (ty, _) = num_back(s, at - 1, b"\"type\":")?;
        try_push(roots, (ty, PERMANENT))?;
        try_push(roots, (value, if thm { PROOF } else { PERMANENT }))?;
    } else {
        let (ty, _) = num_back(s, n, b"\"type\":")?;
        try_push(roots, (ty, PERMANENT))?;
    }
    Some((Line::Decl, e))
}

fn number(v: &Value) -> Option<u32> {
    v.as_u64()
        .and_then(|x| u32::try_from(x).ok())
        .filter(|&x| x < DECL)
}
fn all_roots(v: &Value, out: &mut Vec<(u32, u8)>) -> Option<()> {
    match v {
        Value::Object(m) => {
            for (k, v) in m {
                if matches!(k.as_str(), "type" | "value" | "rhs") && v.is_number() {
                    try_push(out, (number(v)?, PERMANENT))?
                } else {
                    all_roots(v, out)?
                }
            }
        }
        Value::Array(a) => {
            for v in a {
                all_roots(v, out)?
            }
        }
        _ => (),
    }
    Some(())
}
/// Longest line the general path parses. `serde_json` allocates its value
/// tree infallibly, so its input is bounded; a longer line stops the scan.
const SLOW_LINE: usize = 1 << 20;

/// The general path, for any line the fast layouts do not match.
fn slow(line: &[u8], roots: &mut Vec<(u32, u8)>) -> Option<Line> {
    if line.is_empty() {
        return Some(Line::Skip);
    }
    if line.len() > SLOW_LINE {
        return None;
    }
    let v: Value = serde_json::from_slice(line).ok()?;
    if let Some(id) = v.get("ie") {
        let mut kids = [NONE; 3];
        let mut known = false;
        for (kind, fields) in [
            ("app", &["fn", "arg"][..]),
            ("lam", &["type", "body"]),
            ("forallE", &["type", "body"]),
            ("letE", &["type", "value", "body"]),
            ("proj", &["struct"]),
            ("mdata", &["expr"]),
        ] {
            if let Some(r) = v.get(kind) {
                for (i, k) in fields.iter().enumerate() {
                    kids[i] = number(r.get(*k)?)?;
                }
                known = true;
                break;
            }
        }
        if !known
            && !["sort", "const", "natVal", "strVal", "byteArrayVal", "bvar"]
                .iter()
                .any(|k| v.get(k).is_some())
        {
            return None;
        }
        return Some(Line::Row(Rec {
            id: number(id)?,
            kids,
        }));
    }
    if ["il", "in", "meta"].iter().any(|k| v.get(k).is_some()) {
        return Some(Line::Skip);
    }
    if let Some(body) = v.get("thm") {
        try_push(roots, (number(body.get("type")?)?, PERMANENT))?;
        try_push(roots, (number(body.get("value")?)?, PROOF))?;
    } else if ["def", "opaque", "axiom", "inductive", "quot", "quotient"]
        .iter()
        .any(|k| v.get(k).is_some())
    {
        all_roots(&v, roots)?
    } else {
        return None;
    }
    Some(Line::Decl)
}

#[derive(Default)]
struct Scan {
    /// One class byte per row (0 unreached, PROOF, PERMANENT).
    bits: Vec<u8>,
    total: usize,
    /// The next row id the reverse pass expects.
    next: Option<u32>,
    /// Children of proof rows in the current block, to upgrade at its start.
    proof_kids: Vec<u32>,
    recs: Vec<Rec>,
    roots: Vec<(u32, u8)>,
}

impl Scan {
    fn run(file: &File) -> Option<Self> {
        let mut s = Scan::default();
        let mut pos = file.metadata().ok()?.len();
        if pos > MAX_INPUT {
            return None;
        }
        s.size_rows(file, pos)?;
        // A window, then the partial line carried from the window after it;
        // sized to the file, and grown only for a line longer than a window.
        let mut buf = zeroed(pos.min(WINDOW as u64) as usize + 1 + READ_LIMIT)?;
        let mut carry = 0usize;
        // The file's last line may lack a newline.
        if pos != 0 {
            let mut last = [0u8; 1];
            file.read_exact_at(&mut last, pos - 1).ok()?;
            if last[0] != b'\n' {
                buf[0] = b'\n';
                carry = 1;
            }
        }
        while pos != 0 {
            let n = pos.min(WINDOW as u64) as usize;
            pos -= n as u64;
            let needed = n + carry + 1 + READ_LIMIT;
            if buf.len() < needed {
                buf.try_reserve_exact(needed - buf.len()).ok()?;
                buf.resize(needed, 0);
            }
            buf.copy_within(0..carry, n);
            file.read_exact_at(&mut buf[..n], pos).ok()?;
            let end = n + carry;
            let start = if pos == 0 {
                0
            } else {
                newline(&buf[..end]).map_or(end, |k| k + 1)
            };
            if start != end {
                buf[end..end + READ_LIMIT].fill(0);
                s.lines(&buf[start..end + READ_LIMIT], end - start)?;
            }
            carry = start;
            if carry > MAX_LINE {
                return None;
            }
        }
        s.close_block()?;
        if s.next.is_some() || s.total == 0 {
            return None;
        }
        Some(s)
    }

    #[inline(always)]
    fn mark(&mut self, id: u32, class: u8) -> Option<()> {
        let b = self.bits.get_mut(id as usize)?;
        if *b < class {
            *b = class;
        }
        Some(())
    }
    #[inline(always)]
    fn row(&mut self, mut r: Rec) -> Option<()> {
        if r.id == SKIPPED {
            r.id = self.next?;
        }
        if self.next != Some(r.id) {
            return None;
        }
        self.next = r.id.checked_sub(1);
        let class = *self.bits.get(r.id as usize)?;
        if class == 0 {
            return Some(());
        }
        for c in r.kids {
            if c != NONE {
                if c >= r.id {
                    return None;
                }
                self.mark(c, class)?;
                if class == PROOF {
                    if self.proof_kids.len() >= MAX_PROOF_KIDS {
                        return None;
                    }
                    try_push(&mut self.proof_kids, c)?;
                }
            }
        }
        Some(())
    }
    /// Size the row table from the last expression row in the file, so rows
    /// whose id the fast path skips are numbered from the start.
    fn size_rows(&mut self, file: &File, len: u64) -> Option<()> {
        let n = len.min(1 << 20) as usize;
        let mut tail = zeroed(n)?;
        file.read_exact_at(&mut tail, len - n as u64).ok()?;
        let mut roots = Vec::new();
        for line in tail.rsplit(|&b| b == b'\n') {
            // Skip empty lines and, unless the tail is the whole file, its
            // partial first line.
            if line.is_empty() || line.as_ptr() == tail.as_ptr() && n as u64 != len {
                continue;
            }
            if let Some(Line::Row(r)) = slow(line, &mut roots) {
                self.total = r.id as usize + 1;
                if self.total > MAX_ROWS {
                    return None;
                }
                self.bits = zeroed(self.total)?;
                self.next = Some(r.id);
                return Some(());
            }
        }
        None
    }
    /// Upgrade recorded proof children that lie before the block that starts
    /// at `next + 1`.
    fn close_block(&mut self) -> Option<()> {
        let first = self.next.map_or(0, |n| n + 1);
        for c in std::mem::take(&mut self.proof_kids) {
            if c < first {
                self.mark(c, PERMANENT)?;
            }
        }
        Some(())
    }
    /// A declaration record: the block after it (already scanned) is closed;
    /// then its own roots open the block before it.
    fn decl(&mut self, roots: std::ops::Range<usize>) -> Option<()> {
        self.close_block()?;
        let first = self.next.map_or(0, |n| n + 1);
        for k in roots {
            let (id, class) = *self.roots.get(k)?;
            // A root must be an existing row before this record.
            if id >= first {
                return None;
            }
            self.root(id, class)?;
        }
        Some(())
    }
    #[inline(always)]
    fn root(&mut self, id: u32, class: u8) -> Option<()> {
        self.mark(id, class)?;
        if class == PROOF {
            if self.proof_kids.len() >= MAX_PROOF_KIDS {
                return None;
            }
            try_push(&mut self.proof_kids, id)?;
        }
        Some(())
    }
    /// Parse `data[..len]` (complete lines, each ending in a newline; zero
    /// padding of READ_LIMIT bytes follows) forwards, then classify its
    /// records in reverse.
    fn lines(&mut self, data: &[u8], len: usize) -> Option<()> {
        self.parse(data, len)?;
        self.classify()
    }

    fn parse(&mut self, data: &[u8], len: usize) -> Option<()> {
        self.recs.clear();
        self.roots.clear();
        // tight's contract: READ_LIMIT bytes follow every line start, and the
        // last line ends with a newline.
        if data.len() < len + READ_LIMIT || len == 0 || data[len - 1] != b'\n' {
            return None;
        }
        let mut i = 0;
        while i < len {
            if let Some((rec, next)) = tight(data, i) {
                if let Some(rec) = rec {
                    try_push(&mut self.recs, rec)?;
                }
                i = next;
                continue;
            }
            let s = data.get(i..)?;
            let had = self.roots.len();
            let (line, e) = match fast(s, &mut self.roots) {
                Some(x) => x,
                None => {
                    self.roots.truncate(had);
                    let e = newline(s.get(..len - i)?)?;
                    (slow(&s[..e], &mut self.roots)?, e)
                }
            };
            match line {
                Line::Row(r) => try_push(&mut self.recs, r)?,
                Line::Skip => {}
                Line::Decl => try_push(
                    &mut self.recs,
                    Rec {
                        id: DECL,
                        kids: [had as u32, self.roots.len() as u32, NONE],
                    },
                )?,
            }
            i += e + 1;
        }
        Some(())
    }

    fn classify(&mut self) -> Option<()> {
        let recs = std::mem::take(&mut self.recs);
        for r in recs.iter().rev() {
            if r.id == DECL {
                self.decl(r.kids[0] as usize..r.kids[1] as usize)?;
            } else {
                self.row(*r)?;
            }
        }
        self.recs = recs;
        Some(())
    }
}
