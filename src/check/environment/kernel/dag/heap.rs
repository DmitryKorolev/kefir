//! Graph-local structural identities. Only the immutable part of a row
//! participates in interning. A source hit recovers a node, never a judgment.

use super::directory::Directory;
use super::*;
use crate::resource::charged::bytes;

// For N <= len <= 2N the first and last N entries cover every ID.
// Overlap only repeats exact comparisons. The slices need no padding.
#[inline(always)]
fn same_arguments(a: &[Id], b: &[Id]) -> bool {
    #[inline(always)]
    fn ends<const N: usize>(a: &[Id], b: &[Id]) -> bool {
        (a[..N] == b[..N]) & (a[a.len() - N..] == b[b.len() - N..])
    }
    if a.len() != b.len() {
        return false;
    }
    match a.len() {
        0 => true,
        1 => a[0] == b[0],
        2..=3 => ends::<2>(a, b),
        4..=7 => ends::<4>(a, b),
        8..=15 => ends::<8>(a, b),
        _ => a == b,
    }
}

struct Row {
    node: Node,
    info: Info,
}

crate::resource::charged::charged! {
    Node => 20,
    Info => 12,
    Row => 32,
    Vec<Row> => 24,
}

const EMPTY: Info = Info {
    inferred: NONE,
    reduction: NONE,
    whnf: NONE,
};

// A retained graph must fit its rows, their next doubling and a nonempty
// header under the quota. Keep the largest eligible power of two contiguous.
// Only graphs that must retire can enter the segmented suffix. Match the
// source arena's 16 MiB growth unit, or one prefix for smaller quotas.
const FIRST: usize =
    1 << ((crate::resource::MAX_CAPTURE - 1) / (2 * bytes::<Row>() as u64)).ilog2();
const CHUNK: usize = (16 << 20) / bytes::<Row>();
const SPAN: usize = if FIRST < CHUNK { FIRST } else { CHUNK };

#[derive(Default)]
struct Rows {
    first: Vec<Row>,
    spill: Vec<Vec<Row>>,
    len: Id,
    limit: Id,
}

impl Rows {
    #[cold]
    #[inline(never)]
    fn grow(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        debug_assert_eq!(self.len, self.limit);
        if (self.len as usize) >= FIRST {
            return self.add_chunk(b, reserved);
        }
        room(b, reserved, &mut self.first, 1)?;
        self.limit = logical(self.len as usize + 1) as Id;
        Ok(())
    }

    // The contiguous prefix remains indexed by its physical length.
    // Charge each increment exactly once. After spilling only add_chunk
    // grows the graph, and the graph cannot be restored.
    #[cold]
    fn grow_worker(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        debug_assert_eq!(self.len, self.limit);
        let boundary = FIRST;
        let occupied = self.len as usize;
        if occupied >= boundary {
            return self.add_chunk(b, reserved);
        }
        let mut next = logical(occupied + 1);
        if next == boundary && occupied == boundary / 2 {
            next = next.min(occupied + SPAN);
        }
        let increment = next - occupied;
        charge_bytes(b, reserved, increment * bytes::<Row>())?;
        self.first
            .try_reserve_exact(increment)
            .map_err(|_| alloc_failed())?;
        self.limit = next as Id;
        Ok(())
    }

    fn add_chunk(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        room(b, reserved, &mut self.spill, 1)?;
        charge_bytes(b, reserved, SPAN * bytes::<Row>())?;
        let mut next = Vec::new();
        next.try_reserve_exact(SPAN).map_err(|_| alloc_failed())?;
        self.spill.push(next);
        self.limit += SPAN as Id;
        Ok(())
    }

    #[cold]
    fn spilled(&self, x: usize) -> &Row {
        let i = x - self.first.len();
        &self.spill[i / SPAN][i % SPAN]
    }

    #[cold]
    fn spilled_mut(&mut self, x: usize) -> &mut Row {
        let i = x - self.first.len();
        &mut self.spill[i / SPAN][i % SPAN]
    }

    #[inline(always)]
    fn push(&mut self, row: Row) {
        debug_assert!(self.len < self.limit);
        self.spill.last_mut().unwrap_or(&mut self.first).push(row);
        self.len += 1;
    }
}

impl std::ops::Index<usize> for Rows {
    type Output = Row;
    #[inline(always)]
    fn index(&self, x: usize) -> &Row {
        if x < self.first.len() {
            &self.first[x]
        } else {
            self.spilled(x)
        }
    }
}
impl std::ops::IndexMut<usize> for Rows {
    #[inline(always)]
    fn index_mut(&mut self, x: usize) -> &mut Row {
        if x < self.first.len() {
            &mut self.first[x]
        } else {
            self.spilled_mut(x)
        }
    }
}

#[derive(Default)]
pub(super) struct Heap {
    rows: Rows,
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
    pub(in super::super) const SPILL_HEADER: usize = bytes::<Vec<Row>>() + 2 * bytes::<Id>();
    // Occupied rows and edges only. Capacity padding and secondary
    // tables do not earn a higher retention allowance.
    pub(in super::super) fn payload_bytes(&self) -> u64 {
        self.h.rows.len as u64 * crate::resource::charged::bytes::<Row>() as u64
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
        // Spilled graphs outgrew the quota under the doubling policy.
        // Keep that decision even if the smaller actual charge now fits.
        if !h.rows.spill.is_empty() {
            return crate::resource::MAX_CAPTURE;
        }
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
            .max(grow(&h.rows.first))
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CallKey {
    newest: Id,
    hash: u32,
}

impl CallKey {
    #[inline]
    fn new(head: Id) -> Self {
        Self {
            newest: head,
            hash: head,
        }
    }

    #[inline]
    fn feed(&mut self, x: Id) {
        self.newest = self.newest.max(x);
        self.hash = self.hash.wrapping_mul(0x9e37_79b1) ^ x;
    }

    // The two operand slices share one running state. Finalize once,
    // reserving the store bit. Only a full edge comparison can hit.
    #[inline]
    fn bucket_hash(self, arity: u32) -> u32 {
        let mixed = arity ^ self.hash.wrapping_mul(0x9e37_79b1);
        (mixed ^ (mixed >> 16)) & !ENV
    }

    #[inline]
    fn collect(head: Id, prefix: &[Id], tail: &[Id]) -> Self {
        let mut key = Self::new(head);
        for &x in prefix {
            key.feed(x);
        }
        for &x in tail {
            key.feed(x);
        }
        key
    }

    // The latest row has no successor yet. When it is the last argument
    // the directory will not be consulted and the hash is immaterial.
    #[inline]
    fn for_join(next: Id, head: Id, prefix: &[Id], tail: &[Id]) -> Self {
        let last = tail[tail.len() - 1];
        if last + 1 == next {
            Self::new(last)
        } else {
            Self::collect(head, prefix, tail)
        }
    }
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
        let id = self.h.rows.len;
        if id >= TYPED_BIT - 1 {
            return no();
        }
        if id == self.h.rows.limit {
            if self.k.b.large_worker {
                self.h.rows.grow_worker(self.k.b, &mut self.reserved)?;
            } else {
                self.h.rows.grow(self.k.b, &mut self.reserved)?;
            }
        }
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
            // Only closed and range-only binders use the whole environment.
            // A nonempty exact mask uses captured_binder from both constructors.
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

    // A binder reads only its domain and the outer slots selected by
    // its body's mask. Keep an existing environment as a witness for
    // these slots. A compiled binder has only arguments at hand, so
    // materialize its environment on a miss. Both paths compare every
    // captured value, including zero, under the exact origin and instance.
    #[inline(never)]
    pub(super) fn captured_binder(
        &mut self,
        lambda: bool,
        domain: Id,
        mut scope: Scope,
        mask: u32,
        prefix: Option<Args>,
    ) -> R<Id> {
        let node = |s| {
            if lambda {
                Node::Lam(domain, s)
            } else {
                Node::Pi(domain, s)
            }
        };
        if mask == 0 {
            scope.env = 0;
            return self.mk(node(scope));
        }
        let width = (u32::BITS - mask.leading_zeros()) as usize;
        debug_assert!(prefix.is_none_or(|args| width <= args.len as usize));
        self.k.steps_by(width as u64)?;
        let mut values = [0; 31];
        let captures = &mut values[..width];
        let mut env = scope.env;
        let mut fold = 0u32;
        for (i, slot) in captures.iter_mut().enumerate() {
            let x = if let Some(args) = prefix {
                self.arg(args, args.len - 1 - i as u32)
            } else {
                if env == 0 {
                    return no();
                }
                let (parent, x) = self.h.envs[(env - 1) as usize];
                env = parent;
                x
            };
            if (mask >> i) & 1 != 0 {
                *slot = x;
                fold = fold.rotate_left(7).wrapping_mul(0x9e37_79b1) ^ x;
            }
        }

        let kind = if lambda { 3 } else { 4 };
        let hash = fingerprint([kind, domain, scope.body.slot(), fold, scope.li]);
        let extra = std::cell::Cell::new(0u64);
        let probe = self.h.index.probe(domain, hash, |word| {
            let other = match self.node(word - 1) {
                Node::Lam(d, s) if lambda && d == domain => s,
                Node::Pi(d, s) if !lambda && d == domain => s,
                _ => return false,
            };
            if other.body != scope.body || other.li != scope.li {
                return false;
            }
            if prefix.is_none() && scope.env == other.env {
                return true;
            }
            // Charge every additional chain scan, even on a hash collision.
            extra.set(extra.get() + width as u64);
            let mut env = other.env;
            for (i, &expected) in captures.iter().enumerate() {
                if env == 0 {
                    return false;
                }
                let (parent, x) = self.h.envs[(env - 1) as usize];
                if (mask >> i) & 1 != 0 && x != expected {
                    return false;
                }
                env = parent;
            }
            true
        });
        if extra.get() != 0 {
            self.k.steps_by(extra.get())?;
        }
        let mut at = match probe {
            Probe::Found(word) => return Ok(word - 1),
            Probe::Vacant(at) => at,
        };
        if prefix.is_some() {
            self.k.steps_by(width as u64)?;
            let mut env = 0;
            for &value in captures.iter().rev() {
                env = self.push(env, value)?;
            }
            scope.env = env;
            at = self.h.index.vacancy(domain, hash);
        }
        self.publish(Some((domain, at, hash)), node(scope))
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

    // The short syntax walk already visits the arguments in order. Fold
    // their graph IDs there, avoiding a second traversal. A substituted
    // head may itself be an application, in which case its *operands*
    // have to participate in the key instead of its ID.
    #[inline(always)]
    pub(super) fn read_call<const SRC: bool>(
        &mut self,
        f: Id,
        ids: &mut [Id],
        env: u32,
        li: u32,
    ) -> R<Id> {
        debug_assert!((1..=MAX_ARITY).contains(&ids.len()));
        let mut key = CallKey::new(f);
        for x in ids.iter_mut() {
            *x = self.read::<SRC>(ExprId::from_stored_original(*x), env, li)?;
            key.feed(*x);
        }
        let head = self.node(f);
        match head {
            Node::Lam(_, scope) if !SRC => self.template_call(scope, ids),
            Node::App(head, before, _) => self.join(head, before, Tail::Input(ids)),
            _ => self.flat_call(f, ids, key),
        }
    }

    #[inline]
    pub(super) fn apps(&mut self, f: Id, args: &[Id]) -> R<Id> {
        if args.is_empty() {
            return Ok(f);
        }
        let (head, before) = self.parts(f);
        if before.len == 0 && args.len() <= MAX_ARITY {
            return self.flat_call(
                head,
                args,
                CallKey::for_join(self.h.rows.len, head, &[], args),
            );
        }
        self.join(head, before, Tail::Input(args))
    }

    #[inline]
    pub(super) fn apps_from(&mut self, f: Id, tail: Args) -> R<Id> {
        if tail.len == 0 {
            return Ok(f);
        }
        let (head, before) = self.parts(f);
        self.join(head, before, Tail::Span(tail))
    }

    // Keep one copy of each specialization. The flat one neither reads
    // nor copies an old prefix and cannot borrow an existing edge span.
    #[inline(never)]
    fn flat_call(&mut self, head: Id, args: &[Id], key: CallKey) -> R<Id> {
        debug_assert!(
            key == CallKey::collect(head, &[], args)
                || (key.newest + 1 == self.h.rows.len && args.last() == Some(&key.newest))
        );
        self.intern_call(head, Args::default(), Tail::Input(args), Some(key))
    }

    #[inline(never)]
    fn join(&mut self, head: Id, before: Args, tail: Tail<'_>) -> R<Id> {
        self.intern_call(head, before, tail, None)
    }

    #[inline(always)]
    fn intern_call(
        &mut self,
        head: Id,
        before: Args,
        tail: Tail<'_>,
        key: Option<CallKey>,
    ) -> R<Id> {
        let suffix = match tail {
            Tail::Input(args) => args,
            Tail::Span(span) => &self.h.edges[range(span)],
        };
        debug_assert!(!suffix.is_empty());
        if suffix.len() > (NONE - before.len) as usize {
            return no();
        }
        let len = before.len + suffix.len() as u32;
        self.k.steps_by(u64::from(len) + 1)?;
        let prefix = self.slice(before);
        let next = self.h.rows.len;
        let key = key.unwrap_or_else(|| CallKey::for_join(next, head, prefix, suffix));
        let adjacent = key.newest + 1;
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
                    same_arguments(edges, suffix)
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
            let hash = key.bucket_hash(len);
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
                // This is the only edge append path. Outstanding credit names
                // physical, charged and representable slots beyond the current
                // length. Borrowed spans above consume none of those slots.
                if self.edge_spare < extra {
                    if edges.len() > (NONE - extra) as usize {
                        return no();
                    }
                    let end = edges.len() + extra as usize;
                    if end > isize::MAX as usize / std::mem::size_of::<Id>() {
                        return no();
                    }
                    room(self.k.b, &mut self.reserved, edges, extra as usize)?;
                    let bound = logical(end).min(edges.capacity()).min(NONE as usize);
                    self.edge_spare = (bound - edges.len()) as u32;
                }
                self.edge_spare -= extra;
                let start = if reuse {
                    before.start
                } else {
                    edges.len() as u32
                };
                if !reuse && before.len != 0 {
                    edges.extend_from_within(range(before));
                }
                match tail {
                    Tail::Span(a) => edges.extend_from_within(range(a)),
                    Tail::Input(xs) => match xs.len() {
                        1 => edges.push(xs[0]),
                        2 => edges.extend_from_slice(&xs[..2]),
                        3 => edges.extend_from_slice(&xs[..3]),
                        4 => edges.extend_from_slice(&xs[..4]),
                        _ => edges.extend_from_slice(xs),
                    },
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
        if self.display.root == env && (i as usize) <= self.display.depth {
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
