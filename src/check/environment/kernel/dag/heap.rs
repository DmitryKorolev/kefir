//! Graph-local structural identities. Only the immutable part of a row
//! participates in interning. A source hit recovers a node, never a judgment.

use super::directory::Directory;
use super::*;

struct Row {
    node: Node,
    info: Info,
}

crate::resource::charged::charged! {
    Node => 20,
    Info => 12,
    Row => 32,
}

const EMPTY: Info = Info {
    inferred: NONE,
    reduction: NONE,
    whnf: NONE,
};

#[derive(Default)]
pub(super) struct Heap {
    rows: Vec<Row>,
    edges: Vec<Id>,
    pub(super) envs: Vec<(u32, Id)>,
    // Only entries strictly below next_local are active. Reuse the
    // high-water allocation across derive/equal returns and graph handoffs.
    pub(super) domains: Vec<Id>,
    index: Directory,
    pub(super) contexts: Contexts,
    pub(super) code: Vec<u32>,
    pub(super) source: Exact,
    pub(super) equal_pairs: [Map<(Id, Id), ()>; 3],
}

impl Stored {
    // Occupied rows and edges only. Capacity padding and secondary
    // tables do not earn a higher retention allowance.
    pub(in super::super) fn payload_bytes(&self) -> u64 {
        self.h.rows.len() as u64 * crate::resource::charged::bytes::<Row>() as u64
            + self.h.edges.len() as u64 * crate::resource::charged::bytes::<Id>() as u64
    }

    // Leave room for the largest single growth while deciding on retention.
    // The actual growth remains independently charged by Directory / map_put.
    pub(in super::super) fn replacement(&self) -> u64 {
        // An arena vector charges the additional logical capacity on
        // doubling. Hash tables charge the whole replacement. Count the
        // next doubling even when there is room in this allocation.
        fn grow<T: crate::resource::charged::Charged>(xs: &[T]) -> u64 {
            logical(xs.len()) as u64 * crate::resource::charged::bytes::<T>() as u64
        }
        let h = &self.h;
        let mut bytes =
            (2 * h.source.slots.len() as u64 * Exact::SLOT as u64).max(h.contexts.replacement());
        for pairs in &h.equal_pairs {
            if !pairs.is_empty() {
                bytes = bytes.max(2 * map_bytes::<(u32, u32), ()>(logical(pairs.len())) as u64);
            }
        }
        // Adjacent applications and bindings have no directory entry.
        // Size the next replacement from the actual slots.
        bytes
            .max(h.index.replacement_bytes())
            .max(grow(&h.rows))
            .max(grow(&h.envs))
            .max(grow(&h.edges))
            .max(grow(&h.code))
            .max(grow(&h.domains))
    }
}

// A single directory serves both stores. It tests the whole hash
// before calling the candidate predicate. The high bit identifies the store.
// Both use one-based entries because zero denotes a vacant bucket.
const ENV: u32 = 1 << 31;

#[derive(Clone, Copy)]
enum Tail<'a> {
    Input(&'a [Id]),
    Span(Args),
}

#[inline]
fn range(a: Args) -> std::ops::Range<usize> {
    // Every stored span ends within the append-only edge array.
    a.start as usize..a.start as usize + a.len as usize
}

// Full application collisions cost a second edge scan. Use the same
// placement on every target so even that extra work is deterministic.
#[inline]
fn fingerprint<const N: usize>(keys: [u32; N]) -> u32 {
    let mut h = 0x243f_6a88u32;
    for x in keys {
        h = (h ^ x).wrapping_mul(0x9e37_79b1).rotate_left(11);
    }
    (h ^ (h >> 16)) & !ENV
}

// Every edge of a new application points backwards. The largest
// operand (including the head) can own its immediate successor.
// Compute the owner with the same fold as the fingerprint so splitting
// the application differently never changes where we look for it.
#[inline]
fn call_key(head: Id, prefix: &[Id], tail: &[Id]) -> (Id, u32) {
    // Run the two contiguous loops in order. Advancing a chained
    // iterator one element at a time tests the transition on every edge.
    let step = |(latest, hash): (Id, u32), &x: &Id| {
        let hash = hash.rotate_left(7).wrapping_mul(0x9e37_79b1) ^ x;
        (latest.max(x), hash)
    };
    let key = prefix.iter().fold((head, head), step);
    let (newest, h) = tail.iter().fold(key, step);
    (newest + 1, h)
}

impl Dag<'_, '_, '_> {
    #[inline]
    pub(super) fn node(&self, x: Id) -> Node {
        self.h.rows[x as usize].node
    }

    #[inline]
    pub(super) fn info(&self, x: Id) -> Info {
        self.h.rows[x as usize].info
    }

    #[inline]
    pub(super) fn info_mut(&mut self, x: Id) -> &mut Info {
        &mut self.h.rows[x as usize].info
    }

    // No in-progress marker. A nested proof can occupy this position
    // while we compare. Preserve that equation and spill the next one.
    #[inline]
    pub(super) fn record_first(&mut self, hi: Id, receipt: u32) -> bool {
        if let Node::App(_, _, first) = &mut self.h.rows[hi as usize].node
            && (*first == NONE || *first == receipt)
        {
            *first = receipt;
            return true;
        }
        false
    }

    #[inline]
    fn publish(&mut self, entry: Option<(u32, usize, u32)>, node: Node) -> R<Id> {
        if self.h.rows.len() >= (TYPED_BIT - 1) as usize {
            return no();
        }
        let id = self.h.rows.len() as Id;
        room(self.k.b, &mut self.reserved, &mut self.h.rows, 1)?;
        if let Some((owner, at, hash)) = entry {
            self.h
                .index
                .insert(owner, at, hash, id + 1, self.k.b, &mut self.reserved)?;
        }
        self.h.rows.push(Row { node, info: EMPTY });
        Ok(id)
    }

    #[inline(always)]
    pub(super) fn mk(&mut self, n: Node) -> R<Id> {
        let (owner, hash) = match n {
            Node::Var(rank, ty) => (ty, fingerprint([0, rank, ty])),
            Node::Sort(l) => (0, fingerprint([1, l.slot()])),
            Node::Const(ci, li) => (0, fingerprint([2, ci, li])),
            Node::Lam(d, s) => (d, fingerprint([3, d, s.body.slot(), s.env, s.li])),
            Node::Pi(d, s) => (d, fingerprint([4, d, s.body.slot(), s.env, s.li])),
            Node::Fun(d, s) => (d, fingerprint([5, d, s.body.slot(), s.env, s.li])),
            Node::Let(t, s) => (t, fingerprint([6, t, s.body.slot(), s.env, s.li])),
            Node::Proj(ci, i, x) => (x, fingerprint([7, ci, i, x])),
            Node::Lit(e) => (0, fingerprint([8, e.slot()])),
            Node::Small(a, b) => (0, fingerprint([11, a, b])),
            Node::Ascribed(ty, x) => (ty.max(x), fingerprint([12, ty, x])),
            // Applications must compare the actual edges, never their offsets.
            Node::App(..) => return no(),
        };
        match self
            .h
            .index
            .probe(owner, hash, |word| self.node(word - 1) == n)
        {
            Probe::Found(word) => Ok(word - 1),
            Probe::Vacant(at) => self.publish(Some((owner, at, hash)), n),
        }
    }

    #[inline]
    pub(super) fn parts(&self, t: Id) -> (Id, Args) {
        match self.node(t) {
            Node::App(head, span, _) => (head, span),
            _ => (t, Args::default()),
        }
    }

    #[inline]
    pub(super) fn slice(&self, a: Args) -> &[Id] {
        &self.h.edges[range(a)]
    }

    #[inline]
    pub(super) fn arg(&self, a: Args, i: u32) -> Id {
        self.slice(a)[i as usize]
    }

    #[inline]
    pub(super) fn apps(&mut self, f: Id, args: &[Id]) -> R<Id> {
        self.join(f, Tail::Input(args))
    }

    #[inline]
    pub(super) fn apps_from(&mut self, f: Id, tail: Args) -> R<Id> {
        self.join(f, Tail::Span(tail))
    }

    #[inline(always)]
    fn join(&mut self, f: Id, tail: Tail<'_>) -> R<Id> {
        let suffix = match tail {
            Tail::Input(args) => args,
            Tail::Span(span) => &self.h.edges[range(span)],
        };
        if suffix.is_empty() {
            return Ok(f);
        }
        let (head, before) = self.parts(f);
        if suffix.len() > (NONE - before.len) as usize {
            return no();
        }
        let len = before.len + suffix.len() as u32;
        self.k.steps_by(u64::from(len) + 1)?;
        let prefix = self.slice(before);
        let next = self.h.rows.len() as Id;
        // A freshly constructed final operand proves absence immediately.
        // No application containing it can have been published already.
        let (adjacent, fold) = if suffix[suffix.len() - 1] + 1 == next {
            (next, 0)
        } else {
            call_key(head, prefix, suffix)
        };
        let entry = if adjacent == next {
            None
        } else {
            let extra = std::cell::Cell::new(0u64);
            let same = |id| {
                let Node::App(g, span, _) = self.node(id) else {
                    return false;
                };
                if g != head || span.len != len {
                    return false;
                }
                let edges = self.slice(span);
                let equal = if prefix.is_empty() {
                    edges == suffix
                } else {
                    let (left, right) = edges.split_at(prefix.len());
                    left == prefix && right == suffix
                };
                if !equal {
                    // Meter every additional edge scan, including a
                    // conflicting successor with the same head and arity.
                    extra.set(extra.get() + u64::from(len));
                }
                equal
            };
            if same(adjacent) {
                return Ok(adjacent);
            }
            let hash = fingerprint([9, fold, len]);
            let probe = self
                .h
                .index
                .probe(adjacent - 1, hash, |word| same(word - 1));
            if extra.get() != 0 {
                self.k.steps_by(extra.get())?;
            }
            match probe {
                Probe::Found(word) => return Ok(word - 1),
                Probe::Vacant(at) => Some((adjacent - 1, at, hash)),
            }
        };
        let span = match tail {
            // Existing spans are immutable. A bare head can directly adopt
            // the span, and physically adjacent spans need no repacking.
            Tail::Span(a) if before.len == 0 => a,
            Tail::Span(a) if before.start + before.len == a.start => Args {
                start: before.start,
                len,
            },
            _ => {
                let edges = &mut self.h.edges;
                // A prefix already ending at the append point stays in
                // place. Its old length is fixed in its own node.
                let reuse = before.len != 0 && range(before).end == edges.len();
                let extra = if reuse { len - before.len } else { len };
                if edges.len() > (NONE - extra) as usize {
                    return no();
                }
                let start = if reuse {
                    before.start
                } else {
                    edges.len() as u32
                };
                let end = edges.len() + extra as usize;
                if end > edges.capacity() || end > logical(edges.len()) {
                    if end > isize::MAX as usize / std::mem::size_of::<Id>() {
                        return no();
                    }
                    room(self.k.b, &mut self.reserved, edges, extra as usize)?;
                }
                if !reuse && before.len != 0 {
                    edges.extend_from_within(range(before));
                }
                match tail {
                    Tail::Span(a) => edges.extend_from_within(range(a)),
                    Tail::Input(xs) => edges.extend_from_slice(xs),
                }
                Args { start, len }
            }
        };
        self.publish(entry, Node::App(head, span, NONE))
    }

    /// Each environment is an interned (parent, value) pair. The empty
    /// environment takes no row, and node zero is an ordinary binding.
    #[inline(always)]
    pub(super) fn push(&mut self, env: u32, x: Id) -> R<u32> {
        debug_assert_ne!(x, NONE);
        // IDs are one-based. The entry at index env would have ID env+1.
        // An extension can never precede its parent. A new edge
        // from the last row is unique and the next row is its slot.
        if let Some(&pair) = self.h.envs.get(env as usize) {
            // A different branch may already occupy this position.
            if pair == (env, x) {
                return Ok(env + 1);
            }
        } else {
            debug_assert_eq!(env as usize, self.h.envs.len());
            if env >= NONE - 1 {
                return no();
            }
            room(self.k.b, &mut self.reserved, &mut self.h.envs, 1)?;
            self.h.envs.push((env, x));
            return Ok(env + 1);
        }
        let hash = fingerprint([10, env, x]) | ENV;
        let at = match self.h.index.probe(env.max(x), hash, |id| {
            self.h.envs[(id - 1) as usize] == (env, x)
        }) {
            Probe::Found(id) => return Ok(id),
            Probe::Vacant(at) => at,
        };
        if self.h.envs.len() >= (NONE - 1) as usize {
            return no();
        }
        let id = self.h.envs.len() as u32 + 1;
        room(self.k.b, &mut self.reserved, &mut self.h.envs, 1)?;
        self.h
            .index
            .insert(env.max(x), at, hash, id, self.k.b, &mut self.reserved)?;
        self.h.envs.push((env, x));
        Ok(id)
    }

    #[inline]
    pub(super) fn outer(&self, env: u32) -> u32 {
        self.h.envs[(env - 1) as usize].0
    }
    #[inline(always)]
    pub(super) fn slot(&mut self, mut env: u32, i: u32) -> R<Id> {
        if i >= env {
            return no();
        }
        self.k.steps_by(u64::from(i) + 1)?;
        // Same immutable environment and an already materialized
        // prefix. The final row may denote the empty parent.
        if i >= 3 && self.display.root == env && (i as usize) <= self.display.depth {
            let at = self.display.start.wrapping_add(i as usize) & (WINDOW - 1);
            let row = self.display.rows[at];
            if row == 0 {
                return no();
            }
            return Ok(self.h.envs[(row - 1) as usize].1);
        }
        // Keep the short walk inline. Longer walks span at least a
        // cache line's worth of binding records, even when adjacent.
        if i >= 8 {
            env = self.displayed(env, i)?;
            if env == 0 {
                return no();
            }
            return Ok(self.h.envs[(env - 1) as usize].1);
        }
        for _ in 0..i {
            env = self.h.envs[(env - 1) as usize].0;
            if env == 0 {
                return no();
            }
        }
        Ok(self.h.envs[(env - 1) as usize].1)
    }

    // Caller charges the full logical distance. The last parent may
    // be zero when skipping a whole capture prefix. No path extends
    // through zero, even if an abandoned sibling was longer.
    #[inline(never)]
    pub(super) fn displayed(&mut self, env: u32, skip: u32) -> R<u32> {
        debug_assert!(env != 0);
        let depth = skip.min(WINDOW as u32 - 1) as usize;
        let mask = WINDOW - 1;
        let d = &mut self.display;
        if d.root != env {
            // Immutable edges make the retained suffix exact. Popping
            // changes only the cursor, and extending may evict one row.
            let second = d.start.wrapping_add(1) & mask;
            if d.root != 0 && d.depth != 0 && d.rows[second] == env {
                d.start = second;
                d.depth -= 1;
            } else {
                let parent = self.h.envs[(env - 1) as usize].0;
                if d.root != 0 && parent == d.root {
                    d.start = d.start.wrapping_sub(1) & mask;
                    d.depth = (d.depth + 1).min(mask);
                } else if d.root == 0 || d.depth == 0 || parent != d.rows[second] {
                    d.rows[second] = parent;
                    d.depth = 1;
                }
                // A sibling with the same parent keeps all older rows.
                d.rows[d.start] = env;
            }
            d.root = env;
        }
        // If this path is deeper than any previously requested slot,
        // gather every intermediate binding once, without heap storage.
        if depth > d.depth {
            let mut at = d.start.wrapping_add(d.depth) & mask;
            let mut row = d.rows[at];
            for _ in d.depth..depth {
                if row == 0 {
                    return no();
                }
                row = self.h.envs[(row - 1) as usize].0;
                at = at.wrapping_add(1) & mask;
                d.rows[at] = row;
            }
            d.depth = depth;
        }
        let mut row = d.rows[d.start.wrapping_add(depth) & mask];
        for _ in depth as u32..skip {
            if row == 0 {
                return no();
            }
            row = self.h.envs[(row - 1) as usize].0;
        }
        Ok(row)
    }
}
