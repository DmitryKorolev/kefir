//! Exact closed-decision reference. Never set the legacy execution frontier.
use super::group::list;
use super::rc_rows::{DECIDE, DECLARATIONS as ROWS, EQUALITY, FIN, FORALL};
use super::*;
use crate::decode::primitive_decode::inductives::Request as Group;
type ResultOf<T> = Result<T, ResourceError>;
fn seq(i: u32) -> ResultOf<&'static [u32]> {
    matching::sequence_in::<true>(i)
}
fn named(i: u32, id: NameId, n: &Names, b: &mut Budget) -> ResultOf<bool> {
    matching::name_in::<true>(i, id, n, b)
}
fn same_names(i: u32, ids: &[NameId], n: &Names, b: &mut Budget) -> ResultOf<bool> {
    let expected = seq(i)?;
    if expected.len() != ids.len() {
        return Ok(false);
    }
    for (&key, &id) in expected.iter().zip(ids) {
        if !named(key, id, n, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn find(actual: NameId, n: &Names, b: &mut Budget) -> ResultOf<Option<usize>> {
    let Some((_, component)) = n.view(actual, b)? else {
        return Ok(None);
    };
    let length = match component {
        Component::String(x) => x.len(),
        Component::Number(x) => x.len(),
    };
    b.charge_work((length as u64 + 1) * 10 + 24)?;
    let (mut lo, mut hi) = (0, ROWS.len());
    while lo < hi {
        let m = lo + (hi - lo) / 2;
        if last::<true>(ROWS[m][0], component)? == Ordering::Less {
            lo = m + 1
        } else {
            hi = m
        }
    }
    while let Some(row) = ROWS.get(lo) {
        b.charge_work(length as u64 + 1)?;
        if last::<true>(row[0], component)? != Ordering::Equal {
            break;
        }
        if named(row[0], actual, n, b)? {
            return Ok(Some(lo));
        }
        lo += 1;
    }
    Ok(None)
}
fn mark(c: &mut Certificate, i: usize) {
    c.masks[i / 192][(i % 192) / 32] |= 1 << (i % 32);
}

pub(super) fn seal(mut c: Certificate, after: usize) -> ResultOf<Certificate> {
    if c.masks
        .iter()
        .flatten()
        .map(|x| x.count_ones())
        .sum::<u32>() as usize
        == ROWS.len()
    {
        c.slots[4] = u32::try_from(after).map_err(|_| ResourceError::Counter)?;
    }
    Ok(c)
}

pub(super) fn ordinary(
    mut c: Certificate,
    r: &Request<'_>,
    n: &Names,
    l: &Levels,
    e: &Expressions,
    b: &mut Budget,
) -> ResultOf<Certificate> {
    let Some(i) = find(r.name, n, b)? else {
        return Ok(c);
    };
    let [_, kind, p, t, v, all, _, extra] = ROWS[i];
    let data = seq(extra)?;
    let header = match (kind, r.kind, r.hint, data) {
        (3, Kind::Definition, Some(Hint::Abbrev), [0])
        | (4, Kind::Theorem, None, [])
        | (5, Kind::Axiom, None, []) => true,
        (3, Kind::Definition, Some(Hint::Regular(x)), [1, a, d]) => {
            matching::bytes_in::<true>(*a, *d)? == x
        }
        _ => false,
    };
    if header
        && r.safety == Safety::Safe
        && same_names(p, r.parameters, n, b)?
        && same_names(all, r.all, n, b)?
        && matching::expression_in::<true>(t, r.ty, e, l, n, b)?
        && match (v, r.value) {
            (0, None) => true,
            (1.., Some(id)) => matching::expression_in::<true>(v, id, e, l, n, b)?,
            _ => false,
        }
    {
        match i {
            DECIDE => c.slots[0] = r.name.0,
            FORALL => c.slots[1] = r.name.0,
            EQUALITY => c.slots[2] = r.name.0,
            _ => {}
        }
        mark(&mut c, i)
    } else {
        // No other committed declaration can supply this exact name.
        // Stop probing subsequent rows without setting a usable frontier.
        c.slots[4] = u32::MAX;
    }
    Ok(c)
}

pub(super) fn group(
    mut c: Certificate,
    g: &Group<'_>,
    n: &Names,
    l: &Levels,
    e: &Expressions,
    b: &mut Budget,
) -> ResultOf<Certificate> {
    let ([f], [r]) = (g.types, g.recursors) else {
        return Ok(c);
    };
    let Some(i) = find(f.name, n, b)? else {
        return Ok(c);
    };
    let [family, 0, p, t, 0, all, owner, extra] = ROWS[i] else {
        return Ok(c);
    };
    let Some(z) = f.renovation else { return Ok(c) };
    let [params, indices, nested, flags, ctors, rec] = *seq(extra)? else {
        return Err(ResourceError::Invariant);
    };
    let actual = [
        f.is_recursive,
        z.impredicative(),
        z.k(),
        z.projections(),
        z.eta(),
        z.large(),
    ]
    .into_iter()
    .enumerate()
    .fold(0u32, |a, (j, v)| a | (u32::from(v) << j));
    if f.is_unsafe
        || family != owner
        || [params, indices, nested, flags] != [f.num_params, f.num_indices, f.num_nested, actual]
        || !same_names(p, list(g.names, f.parameters)?, n, b)?
        || !same_names(all, list(g.names, f.all)?, n, b)?
        || !same_names(ctors, list(g.names, f.constructors)?, n, b)?
        || seq(ctors)?.len() != g.constructors.len()
        || !matching::expression_in::<true>(t, f.ty, e, l, n, b)?
    {
        return Ok(c);
    }
    let mut next = c;
    for (&ctor, x) in seq(ctors)?.iter().zip(g.constructors) {
        let Some(j) = find(x.name, n, b)? else {
            return Ok(c);
        };
        let [id, 1, ps, ty, 0, _, fam, ex] = ROWS[j] else {
            return Ok(c);
        };
        if x.is_unsafe
            || id != ctor
            || fam != family
            || !named(family, x.inductive, n, b)?
            || seq(ex)? != [x.num_params, x.index, x.num_fields, family]
            || !same_names(ps, list(g.names, x.parameters)?, n, b)?
            || !matching::expression_in::<true>(ty, x.ty, e, l, n, b)?
        {
            return Ok(c);
        }
        mark(&mut next, j);
    }
    let Some(j) = find(r.name, n, b)? else {
        return Ok(c);
    };
    let [id, 2, ps, ty, 0, a, fam, ex] = ROWS[j] else {
        return Ok(c);
    };
    let data = seq(ex)?;
    if r.is_unsafe
        || id != rec
        || fam != family
        || !same_names(ps, list(g.names, r.parameters)?, n, b)?
        || !same_names(a, list(g.names, r.all)?, n, b)?
        || !matching::expression_in::<true>(ty, r.ty, e, l, n, b)?
        || data.get(..5)
            != Some(
                &[
                    r.num_params,
                    r.num_indices,
                    r.num_motives,
                    r.num_minors,
                    u32::from(r.k),
                ][..],
            )
    {
        return Ok(c);
    }
    let rules = list(g.rules, r.rules)?;
    let (triples, rest) = data[5..].as_chunks::<3>();
    if !rest.is_empty() || triples.len() != rules.len() {
        return Ok(c);
    }
    for (&[ctor, count, rhs], x) in triples.iter().zip(rules) {
        if count != x.num_fields
            || !named(ctor, x.constructor, n, b)?
            || !matching::expression_in::<true>(rhs, x.rhs, e, l, n, b)?
        {
            return Ok(c);
        }
    }
    mark(&mut next, j);
    if i == FIN {
        next.slots[3] = f.name.0;
    }
    mark(&mut next, i);
    c = next;
    Ok(c)
}
