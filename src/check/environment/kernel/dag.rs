//! Check a scoped declaration as a graph of immutable values.
//!
//! Before entry the caller checked both original roots, including
//! the arguments of discarded redexes and the bodies of delayed binders.
//! Universe parameters in an original are names, not ordinal positions.
//! With coverage established for each declaration, unrelated formals need not
//! distinguish the same source under the same local bindings. Templates
//! retain their exact substitution and never authorize original syntax.
//!
//! Workers keep IDs private. Each graph travels with the constant and
//! universe stores those IDs address. A stopped search leaves the whole
//! declaration to the ordinary checker. Completed children can survive
//! only if that checker succeeds and normal publication follows.
//!
//! See heap for structural identity, typing for the two inference modes,
//! reduce for head reduction and compare for exact conversion receipts.
use super::defeq::Compared;
use super::*;

mod compare;
mod directory;
mod heap;
mod program;
mod reduce;
mod typing;

// Zero is a value ID. NONE is reserved throughout the kernel.
type Id = u32;
// The source walker delegates longer spines to wide().
const MAX_ARITY: usize = 15;

#[derive(Clone, Copy, Eq, PartialEq)]
struct Scope {
    body: ExprId,
    env: u32,
    // NONE for an original occurrence. Otherwise a substitution index,
    // including zero for the identity substitution.
    li: u32,
}

#[derive(Clone, Copy, Eq, PartialEq, Default)]
struct Args {
    start: u32,
    len: u32,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Node {
    Var(u32, Id), // Rank among variables with exactly this domain.
    Sort(LevelId),
    Const(u32, u32), // Constant and universe instance.
    // Head and operands are immutable. Only the unused fourth
    // payload word may change, independently of structural identity.
    App(Id, Args, u32),
    Lam(Id, Scope),
    Pi(Id, Scope),
    // The Pi inferred for a lambda. Its codomain is the type of the body.
    Fun(Id, Scope),
    // Declared type and body closure, with the value in the innermost slot.
    Let(Id, Scope),
    Proj(u32, u32, Id),
    Ascribed(Id, Id), // A substitution that preserves a declared type.
    Small(u32, u32),  // Low and high halves of a machine natural.
    Lit(ExprId),
}

// These annotations are separate from the immutable identity. A type
// computed during conversion remains provisional until verification.
#[derive(Clone, Copy)]
struct Info {
    inferred: Id,
    reduction: Id,
    // Read through normal(). The high bit is private to program.
    whnf: u32,
}

const TYPED_BIT: u32 = 1 << 31;
// publish() reserves this value. It marks a lambda whose domain
// and body are verified but whose synthetic Pi was never demanded.
const CHECKED_LAMBDA: Id = TYPED_BIT - 1;
impl Info {
    // A definition or Pi can carry a substitution program until it has a WHNF.
    // No program offset can be read as a term or an equation.
    #[inline(always)]
    fn normal(self) -> Id {
        if self.whnf < TYPED_BIT {
            self.whnf
        } else {
            NONE
        }
    }

    #[inline]
    fn ty(self) -> Id {
        if self.inferred < CHECKED_LAMBDA {
            self.inferred
        } else {
            NONE
        }
    }
    #[inline]
    fn known(self) -> Id {
        let t = self.inferred & !TYPED_BIT;
        if t < CHECKED_LAMBDA { t } else { NONE }
    }
    #[inline]
    fn remember(&mut self, ty: Id) {
        debug_assert!(ty < TYPED_BIT - 1);
        if self.inferred == NONE {
            self.inferred = TYPED_BIT | ty;
        }
    }
    #[inline]
    fn verify(&mut self, ty: Id) {
        debug_assert!(ty <= CHECKED_LAMBDA);
        self.inferred = ty;
    }

    // Only a previously confirmed self-core may store its delta.
    #[inline]
    fn core(self, id: Id) -> Id {
        if self.reduction == NONE || self.reduction < TYPED_BIT {
            self.reduction
        } else {
            id
        }
    }
    #[inline]
    fn delta(self) -> Id {
        if self.reduction != NONE && self.reduction >= TYPED_BIT {
            self.reduction ^ TYPED_BIT
        } else {
            NONE
        }
    }
}
// The arena identities, eigenvariable counter and payload charge are one
// ownership unit. No borrowed context, lexical cursor or pending check survives.
#[derive(Default)]
pub(super) struct Stored {
    h: heap::Heap,
    reserved: u64,
    next_local: u32,
    edge_spare: u32,
}
crate::resource::charged::charged! { Stored => 400 + Stored::SPILL_HEADER }

// A direct context entry is the entire input triple and a graph handle.
// The upper/lower halves of pair never truncate a source or capture. In
// particular NONE and zero are distinct instances, and graph ID zero is
// valid. The hash only chooses a row. Use the same placement across targets
// since replacement changes the amount of work and the resource trace.
#[derive(Clone, Copy)]
struct ContextRow {
    pair: u64,
    instance: u32,
    result: Id,
}
crate::resource::charged::charged! { ContextRow => 16 }
const VACANT: ContextRow = ContextRow {
    pair: 0,
    instance: 0,
    result: NONE,
};
const CONTEXTS: usize = 1 << 18;

#[derive(Default)]
struct Contexts {
    rows: Vec<ContextRow>,
    occupied: usize,
}

impl Contexts {
    #[inline(always)]
    fn address(pair: u64, li: u32) -> usize {
        // For fixed bindings and universes, consecutive syntax rows
        // occupy consecutive buckets, wrapping at the table boundary.
        // Only placement wraps. A hit still requires the full key.
        let slot = pair as u32;
        let capture = (pair >> 32) as u32;
        let instance = if li == NONE { 0 } else { li };
        slot.wrapping_add(capture.wrapping_mul(0x6659_fd93))
            .wrapping_add(instance.wrapping_mul(0x85eb_ca6b)) as usize
    }

    #[inline(always)]
    fn find(&self, pair: u64, li: u32, address: usize) -> Id {
        self.probe::<false>(pair, li, address)
    }

    // A checked template may observe the original syntax of an identity
    // substitution. Only originals preserve every premise of an application.
    // The reverse direction would lose arguments discarded by beta or zeta.
    #[inline(always)]
    fn probe<const TEMPLATE: bool>(&self, pair: u64, li: u32, address: usize) -> Id {
        if self.rows.is_empty() {
            return NONE;
        }
        let row = self.rows[address & (self.rows.len() - 1)];
        if row.pair == pair && (row.instance == li || (TEMPLATE && li == 0 && row.instance == NONE))
        {
            row.result
        } else {
            NONE
        }
    }

    // The low bits of the address stay fixed. On doubling a row can only
    // remain in its old slot or move to its unique upper-half partner.
    #[cold]
    fn grow(&mut self, budget: &mut Budget, reserved: &mut u64) -> R<()> {
        let old = self.rows.len();
        let new = (2 * old).max(LOSSY_START);
        room(budget, reserved, &mut self.rows, new - old)?;
        self.rows.resize(new, VACANT);
        for i in 0..old {
            let row = self.rows[i];
            if row.result != NONE && Self::address(row.pair, row.instance) & old != 0 {
                self.rows[i + old] = row;
                self.rows[i] = VACANT;
            }
        }
        Ok(())
    }

    // Recompute the masked address after recursion. A child can grow the table or replace this very bucket.
    #[inline]
    fn publish(
        &mut self,
        row: ContextRow,
        address: usize,
        budget: &mut Budget,
        reserved: &mut u64,
    ) -> R<bool> {
        if self.needs_room() {
            self.grow(budget, reserved)?;
        }
        Ok(self.install(row, address))
    }

    fn needs_room(&self) -> bool {
        self.rows.len() < CONTEXTS && self.occupied * 2 >= self.rows.len()
    }

    #[inline]
    fn install(&mut self, row: ContextRow, address: usize) -> bool {
        debug_assert_ne!(row.result, NONE);
        debug_assert!(!self.needs_room());
        let size = self.rows.len();
        let slot = &mut self.rows[address & (size - 1)];
        let displaced = slot.result != NONE;
        *slot = row;
        self.occupied += usize::from(!displaced);
        displaced
    }

    fn replacement(&self) -> u64 {
        if self.rows.len() == CONTEXTS {
            return 0;
        }
        ((2 * self.rows.len()).max(LOSSY_START) * crate::resource::charged::bytes::<ContextRow>())
            as u64
    }
}

// A lazy lexical display. Each position stores the exact environment
// at one de Bruijn depth. It is a stack-local view of one append-only
// graph, never moved into Stored and never a source of proof evidence.
// Keep two 32-position binding spans in 256 bytes of environment IDs.
const WINDOW: usize = 2 * u32::BITS as usize;

struct Display {
    root: u32,
    start: usize,
    depth: usize,
    rows: [u32; WINDOW],
}

impl Default for Display {
    fn default() -> Self {
        Self {
            root: 0,
            start: 0,
            depth: 0,
            rows: [0; WINDOW],
        }
    }
}

struct Dag<'k, 'e, 'w> {
    k: &'k mut Kernel<'e, 'w>,
    h: heap::Heap,
    reserved: u64,
    next_local: u32,
    edge_spare: u32,
    conflict_work: u64,
    display: Display,
    // An unfinished congruence can justify one more attempt at the
    // equation that would otherwise restart an entire declaration.
    uncertain: bool,
    finishing: bool,

    misses: Map<(Id, Id), u32>,
    scratch_bytes: u64,
}
pub(super) fn run(k: &mut Kernel<'_, '_>, scoped: ScopedRequest<'_, '_>, formed: bool) -> R<bool> {
    let depth = k.depth;
    let mut dag = Dag::new(k);
    let result = dag.resume().and_then(|()| {
        let mark = dag.next_local;
        let checked = dag.declaration(scoped, formed);
        if dag.next_local != mark {
            return Err(ResourceError::Invariant.into());
        }
        checked
    });
    dag.finish(result, depth)
}

impl<'k, 'e, 'w> Dag<'k, 'e, 'w> {
    fn new(k: &'k mut Kernel<'e, 'w>) -> Self {
        Self {
            k,
            h: heap::Heap::default(),
            reserved: 0,
            next_local: 0,
            edge_spare: 0,
            conflict_work: 0,
            display: Display::default(),
            uncertain: false,
            finishing: false,

            misses: Map::default(),
            scratch_bytes: 0,
        }
    }

    // Move the payload reservation without releasing it to the allocator.
    fn resume(&mut self) -> R<()> {
        self.k.reserved = self
            .k
            .reserved
            .checked_sub(self.k.dag_graph.reserved)
            .ok_or(ResourceError::Invariant)?;
        let state = std::mem::take(&mut self.k.dag_graph);
        self.h = state.h;
        self.reserved = state.reserved;
        self.next_local = state.next_local;
        self.edge_spare = state.edge_spare;
        self.conflict_work = 0;
        self.display.root = 0;
        self.display.depth = 0;
        Ok(())
    }

    fn finish(&mut self, mut result: R<()>, depth: u32) -> R<bool> {
        drop(std::mem::take(&mut self.misses));
        self.k.b.release(std::mem::take(&mut self.scratch_bytes))?;
        if self.k.depth != depth {
            result = Err(ResourceError::Invariant.into());
        }
        let state = Stored {
            h: std::mem::take(&mut self.h),
            reserved: std::mem::take(&mut self.reserved),
            next_local: std::mem::take(&mut self.next_local),
            edge_spare: std::mem::take(&mut self.edge_spare),
        };
        // Even a stopped attempt can own completed subderivations. They
        // can be retained only after the ordinary evaluator proves the
        // entire declaration. No in-progress obligation is ever published.
        let error = match result {
            Ok(()) | Err(KErr::Unsupported) => {
                if let Some(total) = self.k.reserved.checked_add(state.reserved) {
                    self.k.reserved = total;
                    self.k.dag_graph = state;
                    return Ok(result.is_ok());
                }
                ResourceError::Counter.into()
            }
            Err(error) => error,
        };
        let bytes = state.reserved;
        drop(state);
        self.k.b.release(bytes)?;
        Err(error)
    }

    // next_local is the sole cursor into domains. Both derive and equal
    // restore it on every return, including errors and failed speculation.
    // An unrelated binder leaves this local's graph identity unchanged.
    // At greater depths the absolute slot has a disjoint tag and needs
    // no scan. All DAG entries exclude formation and checked contexts.
    #[inline]
    fn fresh(&mut self, ty: Id) -> R<Id> {
        const DEPTH_KEY: u32 = 1 << 31;
        let depth = self.next_local;
        let rank = if depth <= 128 {
            self.k.b.charge_work(u64::from(depth))?;
            let domains = &mut self.h.domains;
            let i = depth as usize;
            if i == domains.len() {
                room(self.k.b, &mut self.reserved, domains, 1)?;
                domains.push(ty);
            } else {
                domains[i] = ty;
            }
            super::values::binder_rank(&domains[..i], ty)
        } else if depth < DEPTH_KEY {
            DEPTH_KEY | depth
        } else {
            return no();
        };
        let x = self.mk(Node::Var(rank, ty))?;
        self.next_local = depth + 1;
        Ok(x)
    }

    #[inline]
    fn binder(&mut self, lambda: bool, domain: Id, body: ExprId, env: u32, li: u32) -> R<Id> {
        let n = self.k.exprs.get(body, self.k.b)?;
        let li = if li != NONE && !n.has_param() && !n.has_free() {
            0
        } else {
            li
        };
        let scope = Scope { body, env, li };
        match n.plain_binding_mask() {
            Some(mask) => self.captured_binder(lambda, domain, scope, mask >> 1, None),
            // A range records no gaps. Use the whole environment as before.
            None => self.mk(if lambda {
                Node::Lam(domain, scope)
            } else {
                Node::Pi(domain, scope)
            }),
        }
    }

    #[inline]
    fn extend_for_body(&mut self, env: u32, x: Id, n: Expression<'w>) -> R<u32> {
        match n.plain_binding_mask() {
            Some(0) => Ok(0),
            Some(mask) if mask & 1 == 0 => self.push(env, 0),
            _ => self.push(env, x),
        }
    }
    #[inline]
    fn body(&mut self, s: Scope, arg: Id) -> R<Id> {
        let row = self.k.exprs.get(s.body, self.k.b)?;
        self.open_body(s, row, arg)
    }
    #[inline]
    fn open_body(&mut self, s: Scope, row: Expression<'w>, arg: Id) -> R<Id> {
        if s.li == NONE && s.body.slot() as usize >= self.k.expression_end {
            return no();
        }
        if let Some(i) = row.bound_index() {
            return if i == 0 {
                Ok(arg)
            } else {
                self.slot(s.env, i - 1)
            };
        }
        debug_assert_ne!(arg, NONE);
        if s.li == NONE {
            self.read_scoped::<true>(row, s.env, NONE, arg)
        } else {
            self.read_scoped::<false>(row, s.env, s.li, arg)
        }
    }
    #[inline]
    fn inst(&mut self, binder: Id, arg: Id) -> R<Id> {
        match self.node(binder) {
            Node::Lam(_, s) | Node::Pi(_, s) => self.body(s, arg),
            Node::Let(_, s) => self.body(
                Scope {
                    env: self.outer(s.env),
                    ..s
                },
                arg,
            ),
            Node::Fun(domain, s) => {
                let arg = if self.info(arg).known() == domain {
                    arg
                } else {
                    self.mk(Node::Ascribed(domain, arg))?
                };
                let body = self.body(s, arg)?;
                self.known(body)
            }
            _ => no(),
        }
    }
    // li==NONE is reserved for original occurrences only. A typed template
    // with no universe substitution must not satisfy a source-use check.
    #[inline]
    fn eval(&mut self, e: ExprId, env: u32, li: u32) -> R<Id> {
        if li == NONE {
            self.read::<true>(e, env, NONE)
        } else {
            self.read::<false>(e, env, li)
        }
    }
    // Select the origin once per tree. Nested application operands share
    // it, including operands that occur only under a discarded redex.
    #[inline(always)]
    fn read<const SRC: bool>(&mut self, e: ExprId, env: u32, li: u32) -> R<Id> {
        let li = if SRC { NONE } else { li };
        if li == NONE && e.slot() as usize >= self.k.expression_end {
            return no();
        }
        let n = self.k.exprs.get(e, self.k.b)?;
        self.read_row::<SRC>(n, env, li)
    }
    #[inline(always)]
    fn read_row<const SRC: bool>(&mut self, n: Expression<'w>, env: u32, li: u32) -> R<Id> {
        if let Some(i) = n.bound_index() {
            return self.slot(env, i);
        }
        self.read_scoped::<SRC>(n, env, li, NONE)
    }

    // The caller charges the entire skipped distance, including any
    // pending slot. Keep the same short walk for both mask encodings.
    #[inline(always)]
    fn ancestor(&mut self, mut env: u32, skip: u32) -> R<u32> {
        // Neither the current row nor its immediate parent needs a
        // display lookup. Skipping the entire prefix may yield zero.
        if skip == 0 {
            return Ok(env);
        }
        if env == 0 {
            return no();
        }
        if skip == 1 {
            return Ok(self.outer(env));
        }
        if self.display.root == env && skip as usize <= self.display.depth {
            return Ok(self.display.rows[(self.display.start + skip as usize) & (WINDOW - 1)]);
        }
        if skip >= 8 {
            return self.displayed(env, skip);
        }
        for _ in 0..skip {
            if env == 0 {
                return no();
            }
            env = self.outer(env);
        }
        Ok(env)
    }

    // Only the cache key drops the unused prefix. A miss still evaluates
    // the expression at its original de Bruijn indices.
    #[inline(never)]
    fn range_key(&mut self, n: Expression<'w>, env: u32) -> R<u32> {
        let Some((skip, end)) = n.wide_interval() else {
            return Ok(env);
        };
        // Beyond the lexical display, even a warm lookup would have
        // to walk the tail again. Keep the constant-time full key there.
        if skip >= WINDOW as u32 {
            return Ok(env);
        }
        if skip + 1 == end {
            return self.slot(env, skip);
        }
        self.k.steps_by(u64::from(skip))?;
        self.ancestor(env, skip)
    }
    // A binder can leave its newest slot pending until a context miss.
    // The key is either one captured value, an ancestor environment, or
    // the whole environment. Only the last case needs the extension to
    // probe. An ordinary read has no pending slot and compiles as before.
    #[inline(always)]
    fn read_scoped<const SRC: bool>(
        &mut self,
        n: Expression<'w>,
        mut env: u32,
        li: u32,
        mut pending: Id,
    ) -> R<Id> {
        let e = n.id();
        // Both a range of zero and an empty mask ignore all bindings.
        // No need to decode the representation or flags in this case.
        let capture = if !n.has_loose_bvars() {
            env = 0;
            pending = NONE;
            0
        } else {
            let mask = n.plain_binding_mask();
            if pending != NONE {
                let absent = mask.is_some_and(|m| m & 1 == 0);
                if absent {
                    // Keep the existing canonical placeholder on a miss.
                    pending = 0;
                } else if mask != Some(1) {
                    env = self.push(env, pending)?;
                    pending = NONE;
                }
            }
            match mask {
                Some(mask) if mask.is_power_of_two() => {
                    let i = mask.trailing_zeros();
                    if pending == NONE {
                        self.slot(env, i)?
                    } else {
                        self.k.step()?; // logical read of the pending slot
                        if i == 0 {
                            pending
                        } else {
                            self.slot(env, i - 1)?
                        }
                    }
                }
                Some(mask) if mask & 1 == 0 => {
                    let skip = mask.trailing_zeros();
                    self.k.steps_by(u64::from(skip))?;
                    let skip = skip - u32::from(pending != NONE);
                    self.ancestor(env, skip)?
                }
                None => self.range_key(n, env)?,
                _ => env,
            }
        };
        let li = if li != NONE && !n.has_param() && !n.has_free() {
            0
        } else {
            li
        };
        let pair = u64::from(e.slot()) | (u64::from(capture) << 32);
        let address = Contexts::address(pair, li);
        let id = if SRC {
            self.h.contexts.find(pair, li, address)
        } else {
            self.h.contexts.probe::<true>(pair, li, address)
        };
        if id != NONE {
            return Ok(id);
        }
        if pending != NONE {
            env = self.push(env, pending)?;
        }
        self.eval_new::<SRC>(n, env, li, pair, address)
    }

    #[inline(never)]
    fn eval_new<const SRC: bool>(
        &mut self,
        n: Expression<'w>,
        env: u32,
        li: u32,
        pair: u64,
        address: usize,
    ) -> R<Id> {
        // Repeatedly colliding parents of a shared DAG can amplify work
        // exponentially in an unguarded direct cache. When conflicting
        // writes cost a table's worth of steps in this attempt, resolve
        // further misses exactly. The existing meter includes the children,
        // so wide rows consume this allowance faster than cheap leaves.
        if self.conflict_work >= CONTEXTS as u64 {
            return self.eval_protected(n, env, li, pair, address);
        }
        let before = self.k.steps;
        let prior = self.conflict_work;
        self.k.enter()?;
        let result = self.build::<SRC>(n, env, li);
        self.k.leave();
        let id = result?;
        let row = ContextRow {
            pair,
            instance: li,
            result: id,
        };
        if self
            .h
            .contexts
            .publish(row, address, self.k.b, &mut self.reserved)?
        {
            // Charge the union of conflicting subtrees to the heuristic.
            // The parent interval already covers any displaced children.
            // The actual step and storage ledgers are unchanged.
            self.conflict_work = prior.saturating_add(self.k.steps - before);
        }
        Ok(id)
    }

    // Existing exact directory, only used to break conflict amplification.
    // A direct insertion pending in an older frame cannot evict these rows.
    #[cold]
    fn eval_protected(
        &mut self,
        n: Expression<'w>,
        env: u32,
        li: u32,
        pair: u64,
        address: usize,
    ) -> R<Id> {
        let capture = (pair >> 32) as u32;
        let vacancy = match self.h.source.dag_source(n.id().slot(), capture, li) {
            MemoProbe::Hit(id) => {
                // Retain the exact entry so a colliding ancestor stays protected.
                // Only the same source, capture and instance may use this value.
                // A repeat never allocates, even before the first direct insert.
                if !self.h.contexts.needs_room() {
                    self.h.contexts.install(
                        ContextRow {
                            pair,
                            instance: li,
                            result: id,
                        },
                        address,
                    );
                }
                return Ok(id);
            }
            MemoProbe::Miss(place) => place,
        };
        let id = self.evaluate_source(n, env, li)?;
        self.h
            .source
            .insert_probed(id, vacancy, self.k.b, &mut self.reserved)?;
        Ok(id)
    }

    #[inline]
    fn evaluate_source(&mut self, n: Expression<'w>, env: u32, li: u32) -> R<Id> {
        self.k.enter()?;
        let r = if li == NONE {
            self.build::<true>(n, env, li)
        } else {
            self.build::<false>(n, env, li)
        };
        self.k.leave();
        r
    }
    // Do not repeatedly flatten a growing prefix on wide input. Borrow
    // the scratch allocator already charged to this kernel attempt.
    #[cold]
    fn wide(&mut self, mut head: ExprId, suffix: &[u32], env: u32, li: u32) -> R<Id> {
        let mut args = self.k.scratch.pop().unwrap_or_default();
        args.clear();
        let r = (|| {
            self.k.scratch_room(&mut args, suffix.len())?;
            args.extend(suffix.iter().rev().copied());
            loop {
                let node = self.k.exprs.get(head, self.k.b)?;
                let Some((f, a)) = node.application_operands(self.k.b) else {
                    break;
                };
                self.k.step()?;
                self.k.scratch_room(&mut args, 1)?;
                args.push(a.slot());
                head = f;
            }
            args.reverse();
            let f = self.eval(head, env, li)?;
            for x in args.iter_mut() {
                *x = self.eval(ExprId::from_stored_original(*x), env, li)?;
            }
            self.apps(f, &args)
        })();
        self.k.scratch_finish(r, [args])
    }

    // Only a typed template may reduce on entry. Original
    // applications keep an ordinary ordered node so their checker
    // cannot lose a premise by reducing a redex.
    #[inline(never)]
    fn template_call(&mut self, s: Scope, args: &[Id]) -> R<Id> {
        let (value, used) = self.apply_binders(s, args.len(), |_, i| args[i])?;
        self.apps(value, &args[used..])
    }

    // Consume the literal lambda prefix before evaluating its body. Graph
    // arguments are read by index: evaluation can grow the edge array.
    #[inline]
    fn apply_binders(
        &mut self,
        mut s: Scope,
        count: usize,
        arg: impl Fn(&Self, usize) -> Id,
    ) -> R<(Id, usize)> {
        let mut used = 0;
        while used < count {
            self.k.application_span(1)?;
            let row = self.k.exprs.get(s.body, self.k.b)?;
            let value = arg(self, used);
            used += 1;
            if used < count
                && let Some((_, body)) = row.lambda_operands(self.k.exprs, self.k.b)?
            {
                s.env = self.extend_for_body(s.env, value, row)?;
                s.body = body;
                continue;
            }
            // The last slot can stay pending through the body probe. A
            // bare variable used to read this slot in the final eval.
            self.k.application_span(1)?;
            if row.bound_index().is_some() {
                self.k.step()?;
            }
            return Ok((self.open_body(s, row, value)?, used));
        }
        self.k.application_span(1)?;
        Ok((self.eval(s.body, s.env, s.li)?, used))
    }

    #[inline(always)]
    fn build<const SRC: bool>(&mut self, n: Expression<'w>, env: u32, li: u32) -> R<Id> {
        let src = SRC;
        let li = if SRC { NONE } else { li };
        let inst = if src { 0 } else { li };
        // Use the same checked inline operands as for subsequent spine
        // edges. No argument is dropped even for a syntactic redex.
        if let Some((f, a)) = n.application_operands(self.k.b) {
            let mut ids = [0u32; MAX_ARITY + 1];
            let mut i = ids.len() - 1;
            ids[i] = a.slot();
            let mut head = f;
            let fun = loop {
                if i == 0 {
                    return self.wide(head, &ids, env, li);
                }
                let node = self.k.exprs.get(head, self.k.b)?;
                let Some((fun, arg)) = node.application_operands(self.k.b) else {
                    if src && head.slot() as usize >= self.k.expression_end {
                        return no();
                    }
                    // The spine walk already resolved this source slot.
                    break self.read_row::<SRC>(node, env, li)?;
                };
                i -= 1;
                ids[i] = arg.slot();
                head = fun;
            };
            return self.read_call::<SRC>(fun, &mut ids[i..], env, li);
        }
        let tag = match n.kind(self.k.exprs, self.k.levels, self.k.b)? {
            ExprKind::App(..) => return no(),
            ExprKind::Sort(l) => {
                if src && l.slot() as usize >= self.k.level_end {
                    return no();
                }
                Node::Sort(self.k.canonical_substitution(l, inst)?)
            }
            ExprKind::Constant(name, levels) => {
                // Source coverage has already visited this level list.
                // inference_instance still resolves a visible safe constant
                // and checks exact arity before interning its actual levels.
                let (ci, cli) = self.k.inference_instance(name, levels, inst, false)?;
                if cli == NONE {
                    return no();
                }
                Node::Const(ci, cli)
            }
            ExprKind::Lambda(_, dom, body, _) => {
                let d = self.read::<SRC>(dom, env, li)?;
                return self.binder(true, d, body, env, li);
            }
            ExprKind::Pi(_, dom, body, _) => {
                let d = self.read::<SRC>(dom, env, li)?;
                return self.binder(false, d, body, env, li);
            }
            ExprKind::Projection(name, idx, x) => {
                let sci = self.k.const_info(name)?;
                Node::Proj(sci, idx, self.read::<SRC>(x, env, li)?)
            }
            ExprKind::Let(_, _, v, body, _) if !src => {
                let n = self.k.exprs.get(body, self.k.b)?;
                if !n.has_loose_bvars() {
                    return self.read::<SRC>(body, 0, li);
                }
                let value = self.read::<SRC>(v, env, li)?;
                let bound = self.push(env, value)?;
                return self.read::<SRC>(body, bound, li);
            }
            ExprKind::Let(_, ty, v, body, _) => {
                let ty = self.read::<SRC>(ty, env, li)?;
                let v = self.read::<SRC>(v, env, li)?;
                Node::Let(
                    ty,
                    Scope {
                        body,
                        env: self.push(env, v)?,
                        li,
                    },
                )
            }
            ExprKind::Natural(bytes) => {
                if bytes.len() <= 20 {
                    self.k.steps_by(bytes.len() as u64)?;
                    if let Some(x) = bytes.iter().try_fold(0u64, |n, &d| {
                        n.checked_mul(10)?.checked_add(u64::from(d - b'0'))
                    }) {
                        return self.small(x);
                    }
                }
                Node::Lit(n.id())
            }
            ExprKind::String(_) => Node::Lit(n.id()),
            _ => return no(),
        };
        self.mk(tag)
    }
}
