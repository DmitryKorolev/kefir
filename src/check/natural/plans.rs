//! Coarse requested-layout/work envelopes resource ledger.
//! These plan whole backend calls; there is no per-digit budget bookkeeping.
use super::*;

pub(super) fn add(values: &[u64]) -> Result<u64, Error> {
    values.iter().try_fold(0u64, |a, b| {
        a.checked_add(*b).ok_or(ResourceError::Counter.into())
    })
}

pub(super) fn mul(values: &[u64]) -> Result<u64, Error> {
    values.iter().try_fold(1u64, |a, b| {
        a.checked_mul(*b).ok_or(ResourceError::Counter.into())
    })
}

pub(super) fn parse(d: u64) -> Result<(u64, u64), Error> {
    if d == 0 {
        return Err(ResourceError::Invariant.into());
    }
    let m = add(&[mul(&[4, d])?.div_ceil(32), 1])?;
    Ok((
        add(&[d, mul(&[24, m.max(4)])?])?,
        mul(&[32, add(&[d, 1])?, add(&[m, 1])?])?,
    ))
}

pub(super) fn multiply(s: u64) -> Result<(u64, u64), Error> {
    multiply_with_node_cap(s, u64::MAX)
}

pub(super) fn multiply_operands(left: u64, right: u64) -> Result<(u64, u64), Error> {
    let sum = add(&[left, right])?;
    let (space, mut work) = multiply(sum)?;
    let short = left.min(right);
    let long = left.max(right);
    let root = sum + 16;
    if long >= 512 {
        // The large recursion and small-frontier work bound.
        let width = long - 3;
        let local = 3_298_000u64
            .saturating_mul(width)
            .saturating_mul(ceil_sqrt(width));
        let fresh = 576u64.saturating_mul(width).saturating_mul(width);
        let tail = 96u64.saturating_mul(root).saturating_mul(root);
        work = work.min(local.saturating_add(fresh).saturating_add(tail));
    }
    if long / 4 < short {
        return Ok((space, work));
    }
    // Price the leading half-split tree and borrowed root accumulator
    // separately from the smaller, balanced subtrees.
    let balanced = 3 * short + 16;
    let q = (3 * short).saturating_sub(6).max(1);
    let h = 2 * u64::from(u64::BITS - q.leading_zeros()) + 1;
    let asymmetric = add(&[mul(&[384, root, root])?, mul(&[5760, h, balanced, long])?])?;
    Ok((space, work.min(asymmetric)))
}

fn multiply_with_node_cap(s: u64, node_cap: u64) -> Result<(u64, u64), Error> {
    let q = s.saturating_sub(6).max(1);
    let r = add(&[s, 16])?;
    let h = 2 * u64::from(u64::BITS - q.leading_zeros()) + 1;
    // Price each tail at its owning product rather than the outermost output.
    // Bounds fresh product groups by 896*q^2 per parent and the
    // outermost group by 96*r^2. The original node bound still wins for
    // small inputs. A saturated alternative cannot reduce the final charge.
    let nodes = add(&[1, mul(&[5, mul(&[q, q])? / 400])?])?;
    let root_tail = 1024u64
        .saturating_mul(r)
        .saturating_mul(nodes.min(node_cap));
    let owner_tail = (896 * h + 96).saturating_mul(r).saturating_mul(r);
    Ok((
        mul(&[576, r])?,
        add(&[mul(&[1024, h, r, r])?, root_tail.min(owner_tail)])?,
    ))
}

fn ceil_sqrt(value: u64) -> u64 {
    let root = value.isqrt();
    root + u64::from(root * root != value)
}

fn multiply_sized(left: u64, right: u64) -> Result<(u64, u64), Error> {
    // Caps principal nodes for all pairs whose operands fit here.
    let width = left.max(right).saturating_sub(3).max(1);
    let nodes = mul(&[5, width, ceil_sqrt(width)])?.div_ceil(4);
    multiply_with_node_cap(add(&[left, right])?, nodes)
}

/// Price the powers of two and the lower-bit accumulator of the pinned
/// right-to-left backend. Each product contributes exactly one quote.
pub(super) fn wide_base_power(base_bits: u64, exponent: u32) -> Result<(u64, u64), Error> {
    let exponent = u64::from(exponent);
    let width = u64::from(exponent.ilog2()) + 1;
    let digits = |e| Ok::<_, Error>(mul(&[base_bits, e])?.div_ceil(32));
    let n = add(&[digits(exponent)?, 1])?;
    let mut work = mul(&[64, n + 4, width + 4])?;
    for bit in 1..width {
        let weight = 1 << bit;
        let base = digits(weight / 2)?;
        let (_, square) = multiply_sized(base, base)?;
        work = add(&[work, square])?;
        let low_bits = exponent & (weight - 1);
        if exponent & weight != 0 && low_bits != 0 {
            let (_, product) = multiply_sized(digits(low_bits)?, digits(weight)?)?;
            work = add(&[work, product])?;
        }
    }
    // Rounding the two operands can add one digit over rounding their sum.
    // The simultaneous bigint owners and product still fit the old envelope.
    let space = add(&[mul(&[96, n])?, mul(&[576, n + 16])?])?;
    Ok((space, work))
}

/// Quote left-to-right exponentiation of a single-word base.
pub(super) fn wide_scalar_power(base_bits: u64, exponent: u32) -> Result<(u64, u64), Error> {
    let mut prefix = 1;
    let mut work = 64 * u64::from(exponent.ilog2() + 4);
    for bit in (0..exponent.ilog2()).rev() {
        let digits = mul(&[base_bits, prefix])?.div_ceil(32);
        let (_, square) = multiply_sized(digits, digits)?;
        work = add(&[work, square])?;
        prefix *= 2;
        if exponent & (1 << bit) != 0 {
            let digits = mul(&[base_bits, prefix])?.div_ceil(32);
            work = add(&[work, mul(&[64, digits + 4])?])?;
            prefix += 1;
        }
    }
    // The original whole-power workspace bound covers the old power,
    // the square and its scratch, and scalar growth.
    let n = add(&[mul(&[base_bits, prefix])?.div_ceil(32), 1])?;
    let space = add(&[mul(&[96, n])?, mul(&[576, n + 16])?])?;
    Ok((space, work))
}

pub(super) fn format(bits: u64) -> Result<(u64, u64), Error> {
    let n = bits.div_ceil(32);
    if bits <= SCALAR_FORMAT_BITS {
        let digits = add(&[bits.div_ceil(3), 1])?;
        return Ok((
            add(&[mul(&[16, n])?, mul(&[3, digits.max(8)])?])?,
            mul(&[32, add(&[digits, 1])?, add(&[n, 1])?])?,
        ));
    }
    // The general formatter's source-derived composition applies at N>=64.
    let t = n.isqrt();
    let m = add(&[mul(&[2, t])?, 4])?;
    let p = add(&[mul(&[4, t])?, 4])?;
    let digits = add(&[bits, 1])?;
    let square_bound = mul(&[128, add(&[t, 1])?])?;
    let j = u64::from(u64::BITS - square_bound.leading_zeros());
    let denominator = n.div_ceil(2).isqrt() - 1;
    let l = n.div_ceil(denominator);
    let division_size = add(&[n, m, 6])?;
    let (multiply_bytes, multiply_work) = multiply(p)?;
    let bytes = add(&[
        mul(&[8, add(&[n, 2, mul(&[3, m])?])?])?,
        mul(&[3, digits])?,
        multiply_bytes.max(mul(&[128, division_size])?),
    ])?;
    let v = add(&[
        mul(&[add(&[n, 4])?, add(&[mul(&[64, m])?, 128])?])?,
        mul(&[256, division_size])?,
        256,
    ])?;
    let work = add(&[
        mul(&[j, multiply_work])?,
        mul(&[l, v])?,
        mul(&[32, add(&[digits, 1])?, add(&[n, 1])?])?,
        mul(&[256, add(&[digits, n, m, 64])?])?,
    ])?;
    Ok((bytes, work))
}
