//! Exact BigUint arithmetic with coarse size-dependent admission.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operation {
    Add,
    Mul,
    Pow,
    Sub,
    Div,
    Mod,
    Gcd,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

#[derive(Clone, Copy)]
enum Action {
    Zero,
    One,
    Left,
    Right,
    Add,
    Mul,
    Pow(u32),
    Sub,
    Div(u32),
    Mod(u32),
    GeneralDiv,
    GeneralMod,
    Gcd,
    Land,
    Lor,
    Xor,
    ShiftLeft(usize),
    ShiftRight(usize),
}

/// Both operands are bounded before planning. The pinned borrowed division
/// backend uses normalized digit division; its quotient, remainder reuse and
/// clone/grow/shrink overlaps fit the reviewed additional envelope.
/// Zero is intercepted by the caller before this plan or any backend call.
fn general_division_plan(op: Operation, ab: u64, bb: u64) -> Result<(Action, u64, u64), Error> {
    let size = plans::add(&[ab.div_ceil(32), bb.div_ceil(32), 4])?;
    // Normalized division scans at most a divisor and
    // constant slack per quotient position, including correction.
    let span = size.min(4 * (bb.div_ceil(32) + 4));
    Ok((
        if op == Operation::Div {
            Action::GeneralDiv
        } else {
            Action::GeneralMod
        },
        plans::mul(&[128, size])?,
        plans::mul(&[128, size, span])?,
    ))
}

fn parse_plan(len: usize) -> Result<(u64, u64), Error> {
    let d = u64::try_from(len).map_err(|_| ResourceError::Counter)?;
    if d == 0 {
        return Err(ResourceError::Invariant.into());
    }
    plans::parse(d)
}

fn operation_plan<T: Operand>(op: Operation, a: &T, b: &T) -> Result<(Action, u64, u64), Error> {
    let (ab, bb) = (a.bits(), b.bits());
    let bounded_left = || {
        let m = ab.div_ceil(32);
        Ok((
            Action::Left,
            plans::mul(&[24, plans::add(&[m, 1])?])?,
            plans::mul(&[32, plans::add(&[m, 2])?])?,
        ))
    };
    match op {
        Operation::Gcd => {
            if bb == 0 {
                return bounded_left();
            }
            if ab == 0 {
                let m = bb.div_ceil(32);
                return Ok((
                    Action::Right,
                    plans::mul(&[24, plans::add(&[m, 1])?])?,
                    plans::mul(&[32, plans::add(&[m, 2])?])?,
                ));
            }
            // Reserve for the whole loop. Charge the input copies here and
            // each remainder just before computing it, at its actual widths.
            // Include working clones beside the audited borrowed remainder's
            // normalized division vectors; no recursive gcd or new dependency.
            let n = plans::add(&[ab.div_ceil(32), bb.div_ceil(32), 4])?;
            Ok((Action::Gcd, plans::mul(&[192, n])?, plans::mul(&[64, n])?))
        }
        Operation::Land | Operation::Lor | Operation::Xor => {
            let n = plans::add(&[ab.max(bb).div_ceil(32), 1])?;
            let action = match op {
                Operation::Land => Action::Land,
                Operation::Lor => Action::Lor,
                _ => Action::Xor,
            };
            Ok((action, plans::mul(&[48, n])?, plans::mul(&[64, n])?))
        }
        Operation::ShiftLeft | Operation::ShiftRight => {
            if ab == 0 {
                return Ok((Action::Zero, 32, 32));
            }
            let count = b.small();
            if op == Operation::ShiftRight && count.is_none_or(|n| n >= ab) {
                return Ok((Action::Zero, 32, 32));
            }
            let count = count.ok_or(Error::Unsupported)?;
            shift_plan(ab, count, op == Operation::ShiftLeft)
        }
        Operation::Add => {
            let m = ab.max(bb).div_ceil(32);
            Ok((
                Action::Add,
                plans::mul(&[24, plans::add(&[m, 1])?])?,
                plans::mul(&[32, plans::add(&[m, 2])?])?,
            ))
        }
        Operation::Mul => {
            if ab == 0 || bb == 0 {
                return Ok((Action::Zero, 32, 32));
            }
            if ab.checked_add(bb).ok_or(ResourceError::Counter)? > SCALAR_FORMAT_BITS + 1 {
                let (bytes, work) = plans::multiply_operands(ab.div_ceil(32), bb.div_ceil(32))?;
                return Ok((Action::Mul, bytes, work));
            }
            // The shorter operand has <=1008 bits, hence <=32 limbs even
            // with 32-bit BigDigits. The backend therefore uses schoolbook or
            // scalar multiplication, never its recursive multiplication paths.
            let (ma, mb) = (ab.div_ceil(32), bb.div_ceil(32));
            Ok((
                Action::Mul,
                32 * (ma.max(mb) + 1),
                64 * (ma + mb + 1).pow(2),
            ))
        }
        Operation::Sub => {
            // Truncating subtraction: a - b = 0 whenever a <= b. The result is at
            // most a, so a's bit length bounds its storage and formatting.
            if a.le(b) {
                return Ok((Action::Zero, 32, 32));
            }
            let m = ab.div_ceil(32);
            Ok((
                Action::Sub,
                plans::mul(&[24, plans::add(&[m, 1])?])?,
                plans::mul(&[32, plans::add(&[m, 2])?])?,
            ))
        }
        Operation::Pow => {
            // Ordering matters: 0^0=1. A huge exponent need not fit a host
            // integer for these exact constant results; parsing is still bounded.
            if bb == 0 || ab == 1 {
                return Ok((Action::One, 32, 32));
            }
            if ab == 0 {
                return Ok((Action::Zero, 32, 32));
            }
            let exponent = b
                .small()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or(Error::Unsupported)?;
            if exponent == 1 {
                return bounded_left();
            }
            let bits = ab
                .checked_mul(u64::from(exponent))
                .ok_or(ResourceError::Counter)?;
            if bits > SCALAR_FORMAT_BITS {
                if ab > 32 {
                    let (bytes, work) = plans::wide_base_power(ab, exponent)?;
                    return Ok((Action::Pow(exponent), bytes, work));
                }
                let n = plans::add(&[bits.div_ceil(32), 1])?;
                let (bytes, work) = plans::multiply(n)?;
                let products = 2 * u64::from(u32::BITS - exponent.leading_zeros()) + 1;
                return Ok((
                    Action::Pow(exponent),
                    plans::add(&[plans::mul(&[96, n])?, bytes])?,
                    plans::add(&[
                        plans::mul(&[products, work])?,
                        plans::mul(&[64, plans::add(&[n, 1])?, plans::add(&[n, 1])?, products])?,
                    ])?,
                ));
            }
            // Each intermediate denotes a power whose exponent is <=exponent;
            // each multiplication's factor bit lengths sum to <=bits. Thus the
            // same <=32-shorter-limb bound holds throughout the library loop.
            let m = bits.div_ceil(32);
            let width = u64::from(u32::BITS - exponent.leading_zeros());
            Ok((
                Action::Pow(exponent),
                96 * (m + 1),
                64 * (m + 2).pow(2) * (2 * width + 1),
            ))
        }
        Operation::Div => {
            // Lean's Nat.div returns zero at a zero divisor. The crate panics
            // there, so this branch must precede every backend division call.
            if bb == 0 || ab == 0 {
                return Ok((Action::Zero, 32, 32));
            }
            let Some(divisor) = b.small().and_then(|n| u32::try_from(n).ok()) else {
                return general_division_plan(op, ab, bb);
            };
            if divisor == 1 {
                return bounded_left();
            }
            let m = ab.div_ceil(32);
            // num-bigint's owning BigUint / u32 mutates one cloned digit vector
            // in place. The 24-byte-per-limb envelope exceeds both digit widths.
            Ok((
                Action::Div(divisor),
                plans::mul(&[24, plans::add(&[m, 1])?])?,
                plans::mul(&[64, plans::add(&[m, 2])?])?,
            ))
        }
        Operation::Mod => {
            // The exported recurrence returns the dividend at divisor zero.
            // Guard this before num-bigint's scalar remainder, which panics on
            // zero. A returned dividend still needs the formatter's bound.
            if bb == 0 {
                return bounded_left();
            }
            let Some(divisor) = b.small().and_then(|n| u32::try_from(n).ok()) else {
                return general_division_plan(op, ab, bb);
            };
            if divisor == 1 || ab == 0 {
                return Ok((Action::Zero, 32, 32));
            }
            let m = ab.div_ceil(32);
            // Borrowed-digit remainder scans the admitted digits and returns a
            // scalar. This exceeds its work and one-limb result reservation.
            Ok((
                Action::Mod(divisor),
                plans::mul(&[24, plans::add(&[m, 1])?])?,
                plans::mul(&[64, plans::add(&[m, 2])?])?,
            ))
        }
    }
}

fn shift_plan(bits: u64, count: u64, left: bool) -> Result<(Action, u64, u64), Error> {
    let result_bits = if left {
        bits.checked_add(count).ok_or(Error::Unsupported)?
    } else {
        bits - count
    };
    let shift = usize::try_from(count).map_err(|_| Error::Unsupported)?;
    let n = bits
        .div_ceil(32)
        .checked_add(result_bits.div_ceil(32))
        .and_then(|n| n.checked_add(4))
        .ok_or(Error::Unsupported)?;
    // A pure optional plan's representability failure is unsupported.
    let bytes = n.checked_mul(48).ok_or(Error::Unsupported)?;
    let work = n.checked_mul(64).ok_or(Error::Unsupported)?;
    let action = if left {
        Action::ShiftLeft(shift)
    } else {
        Action::ShiftRight(shift)
    };
    Ok((action, bytes, work))
}

fn reserve_more(bytes: u64, reserved: &mut u64, b: &mut Budget) -> Result<(), ResourceError> {
    let total = reserved.checked_add(bytes).ok_or(ResourceError::Counter)?;
    b.reserve(bytes)?;
    *reserved = total;
    Ok(())
}

/// Inputs are canonical decimal payloads from Expressions. The caller already
/// established exact committed operation authority and checked Nat operands.
/// No backend miss is a negative comparison. Every result retains the complete
/// precharged reservation until append/caller retirement, as successor does.
pub(crate) fn arithmetic(
    op: Operation,
    left: &[u8],
    right: &[u8],
    b: &mut Budget,
) -> Result<Digits, Error> {
    let (left_bytes, left_work) = parse_plan(left.len())?;
    let (right_bytes, right_work) = parse_plan(right.len())?;
    let mut reserved = 0;
    b.charge_work(plans::add(&[left_work, right_work])?)?;
    reserve_more(plans::add(&[left_bytes, right_bytes])?, &mut reserved, b)?;
    let result = (|| {
        let a = BigUint::parse_bytes(left, 10).ok_or(ResourceError::Invariant)?;
        let z = BigUint::parse_bytes(right, 10).ok_or(ResourceError::Invariant)?;
        let (action, bytes, work) = operation_plan(op, &a, &z)?;
        b.charge_work(work)?;
        reserve_more(bytes, &mut reserved, b)?;
        let value = apply(action, &a, &z, b)?;
        let bits = value.bits();
        let (bytes, work) = plans::format(bits)?;
        b.charge_work(work)?;
        reserve_more(bytes, &mut reserved, b)?;
        Ok(value.to_str_radix(10))
    })();
    // All parsed/working BigUints have dropped before releasing their capacity.
    match result {
        Ok(text) => Ok(Digits { text, reserved }),
        Err(error) => {
            b.release(reserved)?;
            Err(error)
        }
    }
}

fn apply(action: Action, a: &BigUint, z: &BigUint, b: &mut Budget) -> Result<BigUint, Error> {
    Ok(match action {
        Action::Zero => BigUint::ZERO,
        Action::One => BigUint::from(1u32),
        Action::Left => a.clone(),
        Action::Right => z.clone(),
        Action::Add => a + z,
        Action::Mul => a * z,
        Action::Pow(exponent) => a.pow(exponent),
        Action::Sub => a - z,
        Action::Div(divisor) => a.clone() / divisor,
        Action::Mod(divisor) => a % divisor,
        Action::GeneralDiv => a / z,
        Action::GeneralMod => a % z,
        Action::Gcd => {
            let (mut x, mut y) = (a.clone(), z.clone());
            while y != BigUint::ZERO {
                // A nonzero divisor and a strictly smaller remainder keep
                // both widths within the initial joint storage envelope.
                let (_, _, work) = general_division_plan(Operation::Mod, x.bits(), y.bits())?;
                b.charge_work(work)?;
                let next = &x % &y;
                x = y;
                y = next;
            }
            x
        }
        Action::Land => a & z,
        Action::Lor => a | z,
        Action::Xor => a ^ z,
        Action::ShiftLeft(n) => a << n,
        Action::ShiftRight(n) => a >> n,
    })
}

/// Planning view shared by decoded `BigUint` operands and retained values.
trait Operand {
    fn bits(&self) -> u64;
    /// The value when it fits in 64 bits.
    fn small(&self) -> Option<u64>;
    fn le(&self, other: &Self) -> bool;
}

impl Operand for BigUint {
    fn bits(&self) -> u64 {
        BigUint::bits(self)
    }
    fn small(&self) -> Option<u64> {
        u64::try_from(self).ok()
    }
    fn le(&self, other: &Self) -> bool {
        self <= other
    }
}

// A value in a single value-kernel graph. All wide values are normalized
// magnitudes greater than u64::MAX, so a mixed pair cannot compare equal.
#[derive(Clone)]
pub(crate) struct BinaryNat(Magnitude);

/// "Owned limbs for wide natural values".
///
/// Invariant: `Wide` holds little-endian 64-bit limbs with at least two limbs
/// and a nonzero top limb, so it never denotes a value that fits `Small`.
/// Its capacity is at most `2 * len + 3` limbs, which `keep_limbs` charges.
#[derive(Clone)]
enum Magnitude {
    Small(u64),
    Wide(Vec<u64>),
}

impl Operand for BinaryNat {
    fn bits(&self) -> u64 {
        bits_of(self.limbs())
    }
    fn small(&self) -> Option<u64> {
        self.as_small()
    }
    fn le(&self, other: &Self) -> bool {
        compare_limbs(self.limbs(), other.limbs()).is_le()
    }
}

impl BinaryNat {
    pub(crate) fn small(value: u64) -> Self {
        Self(Magnitude::Small(value))
    }
    pub(crate) fn as_small(&self) -> Option<u64> {
        match self.0 {
            Magnitude::Small(n) => Some(n),
            _ => None,
        }
    }

    /// Little-endian limbs; zero is the single limb `0`.
    fn limbs(&self) -> &[u64] {
        match &self.0 {
            Magnitude::Small(n) => std::slice::from_ref(n),
            Magnitude::Wide(limbs) => limbs,
        }
    }

    fn wide_len(&self) -> u64 {
        match &self.0 {
            Magnitude::Small(_) => 0,
            Magnitude::Wide(limbs) => limbs.len() as u64,
        }
    }

    /// A backend operand. The caller reserves `conversion_bytes` first.
    fn to_biguint(&self) -> Result<BigUint, Error> {
        let limbs = match &self.0 {
            Magnitude::Small(n) => return Ok(BigUint::from(*n)),
            Magnitude::Wide(limbs) => limbs,
        };
        let mut digits = Vec::new();
        digits
            .try_reserve_exact(2 * limbs.len())
            .map_err(|_| ResourceError::Allocation)?;
        for limb in limbs {
            digits.push(*limb as u32);
            digits.push((*limb >> 32) as u32);
        }
        Ok(BigUint::new(digits))
    }

    pub(crate) fn compare(
        &self,
        rhs: &Self,
        budget: &mut Budget,
    ) -> Result<std::cmp::Ordering, ResourceError> {
        use std::cmp::Ordering;
        match (&self.0, &rhs.0) {
            (Magnitude::Small(a), Magnitude::Small(b)) => return Ok(a.cmp(b)),
            (Magnitude::Small(_), _) => return Ok(Ordering::Less),
            (_, Magnitude::Small(_)) => return Ok(Ordering::Greater),
            _ => {}
        }
        budget.charge_work(self.bits().min(rhs.bits()).div_ceil(32) + 1)?;
        Ok(compare_limbs(self.limbs(), rhs.limbs()))
    }
}

fn trimmed(limbs: &[u64]) -> &[u64] {
    let len = limbs.iter().rposition(|&l| l != 0).map_or(0, |i| i + 1);
    &limbs[..len]
}

fn bits_of(limbs: &[u64]) -> u64 {
    match trimmed(limbs) {
        [] => 0,
        l => 64 * (l.len() as u64 - 1) + u64::from(64 - l[l.len() - 1].leading_zeros()),
    }
}

// Quote the odd power and final shift together before either allocation.
// width * exponent bounds the odd result's bit length. Any representability
// failure leaves the dense operation and its original error policy intact.
fn shifted_power_quote(
    width: u64,
    zeros: u64,
    exponent: u32,
    budget: &Budget,
) -> Option<(usize, u64, u64)> {
    let n = u64::from(exponent);
    let (power_space, power_work) = plans::wide_scalar_power(width, exponent).ok()?;
    let (Action::ShiftLeft(shift), shift_space, shift_work) =
        shift_plan(width.checked_mul(n)?, zeros.checked_mul(n)?, true).ok()?
    else {
        return None;
    };
    let scratch = power_space.checked_add(shift_space)?;
    let work = power_work.checked_add(shift_work)?;
    // keep_big copies the result while the scratch reservation is live.
    // Include that copy in both admission tests before spending either.
    let digits = width.checked_add(zeros)?.checked_mul(n)?.div_ceil(32);
    let copy = digits.checked_add(4)?.checked_mul(8)?;
    (budget.has_storage_headroom(scratch.checked_add(copy)?)
        && budget.has_work_headroom(work.checked_add(digits)?.checked_add(1)?))
    .then_some((shift, scratch, work))
}

/// Index of the lowest set bit, or `None` for zero.
fn trailing_zeros(limbs: &[u64]) -> Option<u64> {
    let i = limbs.iter().position(|&l| l != 0)?;
    Some(64 * i as u64 + u64::from(limbs[i].trailing_zeros()))
}

fn compare_limbs(a: &[u64], b: &[u64]) -> std::cmp::Ordering {
    let (a, b) = (trimmed(a), trimmed(b));
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

/// Bytes held while a wide value also exists as a backend `BigUint`: the
/// 32-bit digit vector handed to `BigUint::new` and the backend's own digits.
fn conversion_bytes(value: &BinaryNat) -> Result<u64, Error> {
    plans::mul(&[16, value.wide_len()])
}

/// A zeroed output buffer of exactly `len` limbs. The caller's operation
/// plan has already reserved at least `8 * len` bytes for it.
fn output(len: usize) -> Result<Vec<u64>, Error> {
    let mut out = Vec::new();
    out.try_reserve_exact(len)
        .map_err(|_| ResourceError::Allocation)?;
    out.resize(len, 0);
    Ok(out)
}

/// `out[k] = f(x[k], y[k])` over equal-length slices, four limbs per step.
/// The fixed-width body gives the compiler straight-line lanes to vectorize
/// without relying on loop trip-count estimates, which a profile-guided build
/// derives from training and can mark cold.
#[inline(always)]
fn combine(out: &mut [u64], x: &[u64], y: &[u64], f: impl Fn(u64, u64) -> u64) {
    debug_assert!(out.len() == x.len() && x.len() == y.len());
    let (out4, out_tail) = out.as_chunks_mut::<4>();
    let (x4, x_tail) = x.as_chunks::<4>();
    let (y4, y_tail) = y.as_chunks::<4>();
    for ((o, a), b) in out4.iter_mut().zip(x4).zip(y4) {
        *o = [f(a[0], b[0]), f(a[1], b[1]), f(a[2], b[2]), f(a[3], b[3])];
    }
    for ((o, &a), &b) in out_tail.iter_mut().zip(x_tail).zip(y_tail) {
        *o = f(a, b);
    }
}

/// `out[k] = f(out[k], x[k], y[k])` in place, four limbs per step, for the
/// same profile-independence reason as `combine`.
#[inline(always)]
fn merge(out: &mut [u64], x: &[u64], y: &[u64], f: impl Fn(u64, u64, u64) -> u64) {
    debug_assert!(out.len() == x.len() && x.len() == y.len());
    let (out4, out_tail) = out.as_chunks_mut::<4>();
    let (x4, x_tail) = x.as_chunks::<4>();
    let (y4, y_tail) = y.as_chunks::<4>();
    for ((o, a), b) in out4.iter_mut().zip(x4).zip(y4) {
        *o = [
            f(o[0], a[0], b[0]),
            f(o[1], a[1], b[1]),
            f(o[2], a[2], b[2]),
            f(o[3], a[3], b[3]),
        ];
    }
    for ((o, &a), &b) in out_tail.iter_mut().zip(x_tail).zip(y_tail) {
        *o = f(*o, a, b);
    }
}

/// The index of the first nonzero limb at or after `from`, testing four
/// limbs per step so the scan does not depend on profile trip counts.
#[inline(always)]
fn next_nonzero(limbs: &[u64], from: usize) -> Option<usize> {
    let rest = &limbs[from..];
    let (rest4, tail) = rest.as_chunks::<4>();
    for (k, c) in rest4.iter().enumerate() {
        if c[0] | c[1] | c[2] | c[3] != 0 {
            let lane = c.iter().position(|&limb| limb != 0)?;
            return Some(from + 4 * k + lane);
        }
    }
    let at = tail.iter().position(|&limb| limb != 0)?;
    Some(from + 4 * rest4.len() + at)
}

/// One limb of an addition: the low word, with the carry updated.
#[inline(always)]
fn add_with_carry(x: u64, y: u64, carry: &mut u64) -> u64 {
    let sum = u128::from(x) + u128::from(y) + u128::from(*carry);
    *carry = (sum >> 64) as u64;
    sum as u64
}

/// Linear operations computed in one pass over the limbs; `None` sends the
/// action to the backend. Operands are normalized or `Small`.
fn native(action: Action, a: &[u64], z: &[u64]) -> Result<Option<Vec<u64>>, Error> {
    let (a, z) = (trimmed(a), trimmed(z));
    Ok(Some(match action {
        Action::Zero => Vec::new(),
        Action::One => vec![1],
        Action::Left => copy(a)?,
        Action::Right => copy(z)?,
        Action::Add => {
            let (long, short) = if a.len() >= z.len() { (a, z) } else { (z, a) };
            add_limbs(long, short)?
        }
        Action::Sub => sub_limbs(a, z)?,
        Action::Land => {
            let n = a.len().min(z.len());
            let mut out = output(n)?;
            combine(&mut out, &a[..n], &z[..n], |x, y| x & y);
            out
        }
        Action::Lor | Action::Xor => {
            let (long, short) = if a.len() >= z.len() { (a, z) } else { (z, a) };
            let mut out = copy(long)?;
            let n = short.len();
            if matches!(action, Action::Lor) {
                combine(&mut out[..n], &long[..n], short, |x, y| x | y);
            } else {
                combine(&mut out[..n], &long[..n], short, |x, y| x ^ y);
            }
            out
        }
        Action::ShiftLeft(n) => {
            let (words, shift) = (n / 64, (n % 64) as u32);
            let mut out = output(a.len() + words + 1)?;
            if a.is_empty() {
                return Ok(Some(out));
            }
            if shift == 0 {
                out[words..words + a.len()].copy_from_slice(a);
            } else {
                // out[words + i] = a[i] << s | a[i - 1] >> (64 - s), with the
                // two ends handled separately so the body is two slices.
                let len = a.len();
                out[words] = a[0] << shift;
                combine(
                    &mut out[words + 1..words + len],
                    &a[1..],
                    &a[..len - 1],
                    |x, y| x << shift | y >> (64 - shift),
                );
                out[words + len] = a[len - 1] >> (64 - shift);
            }
            out
        }
        Action::ShiftRight(n) => {
            let (words, shift) = (n / 64, (n % 64) as u32);
            if words >= a.len() {
                return Ok(Some(Vec::new()));
            }
            let src = &a[words..];
            let mut out = output(src.len())?;
            if shift == 0 {
                out.copy_from_slice(src);
            } else {
                // out[i] = src[i] >> s | src[i + 1] << (64 - s); the top limb
                // has no successor.
                let last = src.len() - 1;
                combine(&mut out[..last], &src[..last], &src[1..], |x, y| {
                    x >> shift | y << (64 - shift)
                });
                out[last] = src[last] >> shift;
            }
            out
        }
        Action::Mul
        | Action::Pow(_)
        | Action::Div(_)
        | Action::Mod(_)
        | Action::GeneralDiv
        | Action::GeneralMod
        | Action::Gcd => return Ok(None),
    }))
}

/// `long + short` with `long.len() >= short.len()`. The output is sized up
/// front and written through four-limb chunks, so neither the carry chain
/// nor buffer growth depends on profile trip counts; the zero
/// fill costs less than the per-limb capacity checks it replaces. Out of
/// line so the carry chain keeps its own registers.
#[inline(never)]
fn add_limbs(long: &[u64], short: &[u64]) -> Result<Vec<u64>, Error> {
    let n = short.len();
    let mut out = output(long.len() + 1)?;
    let mut carry = 0u64;
    let (out4, out_tail) = out[..n].as_chunks_mut::<4>();
    let (long4, long_tail) = long[..n].as_chunks::<4>();
    let (short4, short_tail) = short.as_chunks::<4>();
    for ((o, x), y) in out4.iter_mut().zip(long4).zip(short4) {
        *o = [
            add_with_carry(x[0], y[0], &mut carry),
            add_with_carry(x[1], y[1], &mut carry),
            add_with_carry(x[2], y[2], &mut carry),
            add_with_carry(x[3], y[3], &mut carry),
        ];
    }
    for ((o, &x), &y) in out_tail.iter_mut().zip(long_tail).zip(short_tail) {
        *o = add_with_carry(x, y, &mut carry);
    }
    let mut k = n;
    while carry != 0 && k < long.len() {
        let (sum, overflow) = long[k].overflowing_add(1);
        out[k] = sum;
        carry = u64::from(overflow);
        k += 1;
    }
    out[k..long.len()].copy_from_slice(&long[k..]);
    out[long.len()] = carry;
    Ok(out)
}

/// `a - z` for `a > z`, written without a zero fill.
#[inline(never)]
fn sub_limbs(a: &[u64], z: &[u64]) -> Result<Vec<u64>, Error> {
    if z.len() > a.len() {
        return Err(ResourceError::Invariant.into());
    }
    let mut out = Vec::new();
    out.try_reserve_exact(a.len())
        .map_err(|_| ResourceError::Allocation)?;
    let mut borrow = 0u64;
    out.extend(a.iter().zip(z).map(|(&x, &y)| {
        let diff = u128::from(x)
            .wrapping_sub(u128::from(y))
            .wrapping_sub(u128::from(borrow));
        borrow = (diff >> 127) as u64;
        diff as u64
    }));
    let mut tail = a[z.len()..].iter();
    while borrow != 0 {
        let Some(&x) = tail.next() else { break };
        let (diff, underflow) = x.overflowing_sub(1);
        out.push(diff);
        borrow = u64::from(underflow);
    }
    if borrow != 0 {
        return Err(ResourceError::Invariant.into());
    }
    out.extend_from_slice(tail.as_slice());
    Ok(out)
}

fn copy(limbs: &[u64]) -> Result<Vec<u64>, Error> {
    let mut out = Vec::new();
    out.try_reserve_exact(limbs.len())
        .map_err(|_| ResourceError::Allocation)?;
    out.extend_from_slice(limbs);
    Ok(out)
}

/// Retains a native result with `keep_binary`'s charges. Trailing zero limbs
/// are dropped in place. A buffer whose capacity exceeds the charged
/// `2 * len + 3` limbs after cancellation is copied once to its exact length,
/// after the retained reservation covers the copy.
fn keep_limbs(mut limbs: Vec<u64>, b: &mut Budget, retained: &mut u64) -> Result<BinaryNat, Error> {
    let len = trimmed(&limbs).len();
    limbs.truncate(len);
    if len <= 1 {
        return Ok(BinaryNat::small(limbs.first().copied().unwrap_or(0)));
    }
    let limbs32 = bits_of(&limbs).div_ceil(32);
    b.charge_work(limbs32 + 1)?;
    reserve_more(plans::mul(&[8, limbs32 + 4])?, retained, b)?;
    if limbs.capacity() > 2 * len + 3 {
        limbs = copy(&limbs)?;
    }
    Ok(BinaryNat(Magnitude::Wide(limbs)))
}

/// Retains a backend result: its exact-length limbs are collected after the
/// retained reservation, the same charges as `keep_binary` always used.
fn keep_big(result: &BigUint, b: &mut Budget, retained: &mut u64) -> Result<BinaryNat, Error> {
    if let Ok(small) = u64::try_from(result) {
        return Ok(BinaryNat::small(small));
    }
    let limbs32 = result.bits().div_ceil(32);
    b.charge_work(limbs32 + 1)?;
    reserve_more(plans::mul(&[8, limbs32 + 4])?, retained, b)?;
    let digits = result.iter_u64_digits();
    let mut limbs = Vec::new();
    limbs
        .try_reserve_exact(digits.len())
        .map_err(|_| ResourceError::Allocation)?;
    limbs.extend(digits);
    Ok(BinaryNat(Magnitude::Wide(limbs)))
}

pub(crate) fn parse_binary(
    bytes: &[u8],
    b: &mut Budget,
    retained: &mut u64,
) -> Result<BinaryNat, Error> {
    let (space, work) = parse_plan(bytes.len())?;
    b.charge_work(work)?;
    b.reserve(space)?;
    let result = BigUint::parse_bytes(bytes, 10)
        .ok_or(ResourceError::Invariant.into())
        .and_then(|n| keep_big(&n, b, retained));
    b.release(space)?;
    result
}

pub(crate) fn binary_arithmetic(
    op: Operation,
    left: &BinaryNat,
    right: &BinaryNat,
    b: &mut Budget,
    retained: &mut u64,
) -> Result<BinaryNat, Error> {
    binary_arithmetic_in(op, left, right, b, retained, false)?
        .ok_or(ResourceError::Invariant.into())
}

fn accumulate(out: &mut [u64], add: &[u64]) -> Result<(), Error> {
    let add = trimmed(add);
    if out.len() < add.len() {
        return Err(ResourceError::Invariant.into());
    }
    let mut c = 0u128;
    for (dst, &src) in out.iter_mut().zip(add) {
        c += *dst as u128 + src as u128;
        *dst = c as u64;
        c >>= 64;
    }
    for x in &mut out[add.len()..] {
        if c == 0 {
            return Ok(());
        }
        c += *x as u128;
        *x = c as u64;
        c >>= 64;
    }
    if c != 0 {
        return Err(ResourceError::Invariant.into());
    }
    Ok(())
}
fn limb_sum(x: &[u64], y: &[u64]) -> Result<Vec<u64>, Error> {
    let mut out = output(x.len().max(y.len()) + 1)?;
    out[..x.len()].copy_from_slice(x);
    accumulate(&mut out, y)?;
    Ok(out)
}
fn deduct(out: &mut [u64], y: &[u64]) -> Result<(), Error> {
    let y = trimmed(y);
    if out.len() < y.len() {
        return Err(ResourceError::Invariant.into());
    }
    let mut borrow = false;
    for (dst, &v) in out.iter_mut().zip(y) {
        (*dst, borrow) = dst.borrowing_sub(v, borrow);
    }
    for x in &mut out[y.len()..] {
        if !borrow {
            break;
        }
        (*x, borrow) = x.overflowing_sub(1);
    }
    if borrow {
        return Err(ResourceError::Invariant.into());
    }
    Ok(())
}
/// Little-endian product. Each schoolbook column fits u128 because
/// (2^64-1)^2 + 2(2^64-1) = 2^128-1. The caller reserves the full
/// scratch space before entry.
///
/// None means the enclosing power schedule or small subtree has
/// already prepaid all remaining work. No result escapes a failed child.
fn multiply_limbs(x: &[u64], y: &[u64], mut meter: Option<&mut Budget>) -> Result<Vec<u64>, Error> {
    let (x, y) = (trimmed(x), trimmed(y));
    let (x, y) = if x.len() < y.len() { (y, x) } else { (x, y) };
    if y.is_empty() {
        return Ok(Vec::new());
    }
    if let Some(b) = meter.as_deref_mut() {
        let (m, n) = (x.len() as u64, y.len() as u64);
        if n <= 256 {
            b.charge_work(product_price(64 * m, 64 * n))?;
            meter = None;
        } else {
            // All child trims and this level's sums, differences and
            // carry windows are linear in the parent operand lengths.
            b.charge_work(split_work(m, n))?;
        }
    }
    let mut out = output(x.len() + y.len())?;
    if y.len() >= 96 {
        if x.len() >= 2 * y.len() {
            for (i, chunk) in x.chunks(y.len()).enumerate() {
                accumulate(
                    &mut out[i * y.len()..],
                    &multiply_limbs(chunk, y, meter.as_deref_mut())?,
                )?;
            }
            return Ok(out);
        }
        let h = x.len() / 2;
        let (xl, xh) = x.split_at(h);
        let (yl, yh) = y.split_at(h);
        let low = multiply_limbs(xl, yl, meter.as_deref_mut())?;
        let high = multiply_limbs(xh, yh, meter.as_deref_mut())?;
        let mut mid = multiply_limbs(&limb_sum(xl, xh)?, &limb_sum(yl, yh)?, meter)?;
        // The two subtractions leave xl*yh + xh*yl, always nonnegative.
        deduct(&mut mid, &low)?;
        deduct(&mut mid, &high)?;
        out[..low.len()].copy_from_slice(&low);
        out[2 * h..2 * h + high.len()].copy_from_slice(&high);
        accumulate(&mut out[h..], &mid)?;
        return Ok(out);
    }
    for (i, &v) in y.iter().enumerate() {
        if v == 0 {
            continue;
        }
        let mut carry = 0u128;
        for (dst, &u) in out[i..i + x.len()].iter_mut().zip(x) {
            let w = u as u128 * v as u128 + *dst as u128 + carry;
            *dst = w as u64;
            carry = w >> 64;
        }
        out[i + x.len()] = carry as u64;
    }
    Ok(out)
}
// At most 2^26 combined bits on the direct route. Both this
// linear term and the prepaid product bound fit comfortably in u64.
fn split_work(m: u64, n: u64) -> u64 {
    1024 * (m + n + 16)
}
fn product_price(x: u64, y: u64) -> u64 {
    let (m, n) = (x.div_ceil(64), y.div_ceil(64));
    128 * (m + 2) * (n + 2) + split_work(m, n)
}
/// None only withholds an unaffordable optional power before execution.
pub(crate) fn binary_arithmetic_in(
    op: Operation,
    left: &BinaryNat,
    right: &BinaryNat,
    b: &mut Budget,
    retained: &mut u64,
    argument_probe: bool,
) -> Result<Option<BinaryNat>, Error> {
    // Both potential u64-to-BigUint temporaries remain covered until drop.
    let mut scratch = 0;
    reserve_more(64, &mut scratch, b)?;
    let result = (|| {
        let (ab, bb) = (left.bits(), right.bits());
        let product_bits = ab.checked_mul(right.small().unwrap_or(u64::MAX));
        let wide_exponent = if op == Operation::Pow
            && ab > 1
            && product_bits.is_some_and(|n| n > SCALAR_FORMAT_BITS)
        {
            right
                .small()
                .and_then(|n| u32::try_from(n).ok())
                .filter(|&exponent| exponent > 1)
        } else {
            None
        };
        let mut wide_scalar_power = None;
        if let Some(exponent) = wide_exponent {
            let power_of_two = if ab <= 32 {
                let factor = left
                    .small()
                    .and_then(|n| u32::try_from(n).ok())
                    .ok_or(ResourceError::Invariant)?;
                wide_scalar_power = Some((factor, exponent));
                factor.is_power_of_two()
            } else {
                b.charge_work(plans::mul(&[64, ab.div_ceil(32) + 4])?)?;
                let zeros = trailing_zeros(left.limbs()).ok_or(ResourceError::Invariant)?;
                let width = ab - zeros;
                if (2..=32).contains(&width)
                    && let Some((shift, space, work)) =
                        shifted_power_quote(width, zeros, exponent, b)
                {
                    // The low set bit starts a suffix of at most 32 significant
                    // bits. It may straddle a limb. The scan was prepaid above.
                    let i = (zeros / 64) as usize;
                    let lo = left.limbs()[i];
                    let hi = left.limbs().get(i + 1).copied().unwrap_or(0);
                    let pair = (u128::from(hi) << 64) | u128::from(lo);
                    let odd = (pair >> (zeros % 64)) as u32;
                    b.charge_work(work)?;
                    reserve_more(space, &mut scratch, b)?;
                    let result = square_power(odd, exponent) << shift;
                    return keep_big(&result, b, retained).map(Some);
                }
                width == 1
            };
            if power_of_two {
                // (2^(ab-1))^e is the exact shift 1 << (ab-1)*e.
                let count = plans::mul(&[ab - 1, u64::from(exponent)])?;
                let (shift, space, work) = shift_plan(1, count, true)?;
                b.charge_work(work)?;
                reserve_more(space, &mut scratch, b)?;
                let value = native(shift, &[1], &[])?.ok_or(ResourceError::Invariant)?;
                return keep_limbs(value, b, retained).map(Some);
            }
        }
        if op == Operation::Mul && ab.min(bb) > 0 && ab.max(bb) > SCALAR_FORMAT_BITS {
            let portable_digits = ab.div_ceil(32) + bb.div_ceil(32);
            b.charge_work(plans::mul(&[64, portable_digits + 4])?)?;
            // The bit length establishes the top bit. Only a zero suffix
            // through all lower positions makes this operand a power of two.
            let shift = if trailing_zeros(right.limbs()) == Some(bb - 1) {
                Some((left, bb - 1))
            } else if trailing_zeros(left.limbs()) == Some(ab - 1) {
                Some((right, ab - 1))
            } else {
                None
            };
            if let Some((value, count)) = shift {
                let (shift, space, work) = shift_plan(value.bits(), count, true)?;
                b.charge_work(work)?;
                reserve_more(space, &mut scratch, b)?;
                let product = native(shift, value.limbs(), &[])?.ok_or(ResourceError::Invariant)?;
                return keep_limbs(product, b, retained).map(Some);
            }
        }
        if let Some((factor, exponent)) = wide_scalar_power {
            // Compare complete quotes before executing any product.
            // Pricing each square at the final width can exhaust a run of
            // individually affordable powers. Keep the general plan on ties.
            let fits = |space, work| b.has_work_headroom(work) && b.has_storage_headroom(space);
            let general = operation_plan(op, left, right)
                .ok()
                .filter(|&(_, space, work)| fits(space, work));
            if let Ok((space, work)) = plans::wide_scalar_power(ab, exponent)
                && fits(space, work)
                && general.as_ref().is_none_or(|&(_, _, cost)| work < cost)
            {
                b.charge_work(work)?;
                reserve_more(space, &mut scratch, b)?;
                return keep_big(&square_power(factor, exponent), b, retained).map(Some);
            }
            if general.is_none() {
                // The final width dominates each scalar step and the bounded
                // planning pass. No square from the refused plan was run.
                let limbs = (ab * u64::from(exponent)).div_ceil(32);
                b.charge_work(plans::mul(&[64, limbs + 4, u64::from(exponent) + 1])?)?;
                reserve_more(plans::mul(&[64, limbs + 4])?, &mut scratch, b)?;
                return keep_big(&scalar_power(factor as usize, exponent), b, retained).map(Some);
            }
        }
        const MAX_DIRECT_PRODUCT: u64 = 1 << 26;
        if op == Operation::Mul && ab.min(bb) > 1024 && ab.saturating_add(bb) <= MAX_DIRECT_PRODUCT
        {
            reserve_more(
                576 * (ab.div_ceil(64) + bb.div_ceil(64) + 16),
                &mut scratch,
                b,
            )?;
            return keep_limbs(
                multiply_limbs(left.limbs(), right.limbs(), Some(b))?,
                b,
                retained,
            )
            .map(Some);
        }
        if let Some(e) = wide_exponent
            && ab > 32
            && let Some(bits) = product_bits
            && bits <= MAX_DIRECT_PRODUCT
        {
            // An optional comparison may withdraw before the first product.
            // Mandatory arithmetic can meter recursive calls as reached.
            // At most 40 products (ab >= 33, e < 2^21), each with
            // at most 2^20 + 1 combined limbs. The quote fits u64.
            if argument_probe {
                let mut work = 0;
                let mut width = ab;
                for k in (0..e.ilog2()).rev() {
                    work += product_price(width, width);
                    width *= 2;
                    if e >> k & 1 != 0 {
                        work += product_price(width, ab);
                        width += ab;
                    }
                }
                if !b.work_quote_fits(work)? {
                    return Ok(None);
                }
                b.charge_work(work)?;
            }
            reserve_more(576 * (bits.div_ceil(64) + 16), &mut scratch, b)?;
            let base = trimmed(left.limbs());
            let mut v = copy(base)?;
            // Only a probe has already paid for every child. Keep
            // partial results local until the final multiplication succeeds.
            let mut meter = if argument_probe { None } else { Some(&mut *b) };
            for k in (0..e.ilog2()).rev() {
                v = multiply_limbs(&v, &v, meter.as_deref_mut())?;
                if e >> k & 1 != 0 {
                    v = multiply_limbs(&v, base, meter.as_deref_mut())?;
                }
            }
            return keep_limbs(v, b, retained).map(Some);
        }
        let asymmetric = op == Operation::Mul
            && ab.min(bb) > 0
            && ab.min(bb) <= 1024
            && ab.max(bb) > SCALAR_FORMAT_BITS;
        let (action, space, work) = if asymmetric {
            // The shorter operand has at most 32 portable digits. This
            // selects a schoolbook leaf even for an asymmetric wide pair.
            let s = plans::add(&[ab.div_ceil(32), bb.div_ceil(32)])?;
            let work = plans::add(&[
                plans::mul(&[128, ab.min(bb).div_ceil(32) + 2, s + 4])?,
                plans::mul(&[1024, s + 16])?,
            ])?;
            (Action::Mul, plans::mul(&[576, s + 16])?, work)
        } else {
            operation_plan(op, left, right)?
        };
        // The affordable shift and scalar alternatives have already
        // run. Withhold only before admission. A real charging error
        // must still propagate, even during a speculative comparison.
        if argument_probe
            && ab > SCALAR_FORMAT_BITS
            && wide_exponent.is_some()
            && !b.work_quote_fits(work)?
        {
            return Ok(None);
        }
        // The plan's space covers every native output buffer before it is
        // allocated: at most the longer operand plus one limb, or the exact
        // shifted or separated width.
        b.charge_work(work)?;
        reserve_more(space, &mut scratch, b)?;
        if asymmetric {
            let (long, short) = if ab >= bb {
                (left, right)
            } else {
                (right, left)
            };
            if let Some(product) = separated_product(long.limbs(), short.limbs(), b)? {
                return keep_limbs(product, b, retained).map(Some);
            }
        }
        if let Some(value) = native(action, left.limbs(), right.limbs())? {
            return keep_limbs(value, b, retained).map(Some);
        }
        // Backend: both limb operands stay alive beside their BigUint copies.
        let both = plans::add(&[conversion_bytes(left)?, conversion_bytes(right)?])?;
        reserve_more(both, &mut scratch, b)?;
        let (a, z) = (left.to_biguint()?, right.to_biguint()?);
        keep_big(&apply(action, &a, &z, b)?, b, retained).map(Some)
    })();
    b.release(scratch)?;
    result
}

/// At the start of each step, the accumulator is the power whose exponent
/// is the already consumed prefix. A bit doubles that exponent and adds
/// one when set, matching the schedule charged by `wide_scalar_power`.
fn square_power(base: u32, exponent: u32) -> BigUint {
    let mut value = BigUint::from(base);
    for bit in (0..exponent.ilog2()).rev() {
        value = &value * &value;
        if exponent & (1 << bit) != 0 {
            value *= base;
        }
    }
    value
}

/// Precondition: the admitted base is at least two and fits in a backend digit.
fn scalar_power(base: usize, exponent: u32) -> BigUint {
    debug_assert!(base >= 2);
    // In the pinned backend, usize multiplication uses a single digit on both
    // supported pointer widths. Every intermediate remains a power of base
    // with exponent at most the original exponent, so the same plan covers it.
    let mut digit = base;
    let mut width = 1;
    while let Some(next) = digit.checked_mul(base) {
        digit = next;
        width += 1;
    }

    let mut value = BigUint::from(base.pow(exponent % width));
    for _ in 0..exponent / width {
        value *= digit;
    }
    value
}

/// Each set bit in `long` contributes one shifted copy of `short`.
/// Disjoint bit ranges add with no carries; overlap abandons this shortcut.
/// The caller has already reserved the full asymmetric multiplication envelope.
#[inline(never)]
fn separated_product(
    long: &[u64],
    short: &[u64],
    b: &mut Budget,
) -> Result<Option<Vec<u64>>, Error> {
    let (long, short) = (trimmed(long), trimmed(short));
    let width = bits_of(short);
    let long_bits = bits_of(long);
    let words = plans::add(&[long_bits, width])?.div_ceil(32);
    // A successful placement advances at least width bits. Charge each
    // placement for initializing its digit iterator, copying and the carry.
    // A late overlap still leaves all backend fallback work prepaid.
    if width == 0 {
        return Ok(Some(Vec::new()));
    }
    let copies = long_bits.div_ceil(width);
    let scan = plans::mul(&[128, words + 4])?;
    let place = plans::mul(&[64, copies, width.div_ceil(32) + 1])?;
    b.charge_work(plans::add(&[scan, place])?)?;
    let length = usize::try_from(plans::add(&[long_bits, width])?.div_ceil(64))
        .map_err(|_| ResourceError::Storage)?;
    let mut out = output(length)?;
    let mut next = 0;
    let mut i = 0;
    while let Some(at) = next_nonzero(long, i) {
        i = at;
        let mut bits = long[i];
        while bits != 0 {
            let pos = 64 * i as u64 + u64::from(bits.trailing_zeros());
            if pos < next {
                return Ok(None);
            }
            next = pos + width;
            let start = (pos / 64) as usize;
            let shift = (pos % 64) as u32;
            let n = short.len().min(out.len() - start);
            let dst = &mut out[start..start + n];
            if shift == 0 {
                merge(dst, &short[..n], &short[..n], |o, s, _| o | s);
            } else {
                // dst[k] |= short[k] << s | short[k - 1] >> (64 - s); the
                // first limb has no predecessor and the last spills over.
                dst[0] |= short[0] << shift;
                merge(&mut dst[1..], &short[1..n], &short[..n - 1], |o, x, y| {
                    o | x << shift | y >> (64 - shift)
                });
                let carry = short[n - 1] >> (64 - shift);
                if carry != 0 {
                    out[start + short.len()] |= carry;
                }
            }
            bits &= bits - 1;
        }
        i += 1;
    }
    Ok(Some(out))
}
