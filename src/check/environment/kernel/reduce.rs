//! Checked reductions for lets, naturals, quotients and recursors.

use super::*;
mod interval;
mod powers;

/// Probe hooks: no-ops outside introspection builds.
#[inline(always)]
fn probe_fold(_slot: usize) {
    #[cfg(feature = "introspection")]
    super::probe::fold(_slot);
}
#[inline(always)]
fn probe_exit(result: bool, _slot: usize) -> bool {
    #[cfg(feature = "introspection")]
    super::probe::query(_slot);
    result
}

impl<'e, 'w> Kernel<'e, 'w> {
    pub(super) fn let_bit(&self, bit: u64) -> bool {
        self.let_marks
            .get((bit / 64) as usize)
            .is_some_and(|word| word >> (bit % 64) & 1 == 1)
    }
    pub(super) fn set_let_bit(&mut self, bit: u64) -> R<()> {
        let word = (bit / 64) as usize;
        if word >= self.let_marks.len() {
            let extra = word + 1 - self.let_marks.len();
            room(self.b, &mut self.reserved, &mut self.let_marks, extra)?;
            self.let_marks.resize(word + 1, 0);
        }
        self.let_marks[word] |= 1 << (bit % 64);
        Ok(())
    }
    /// Mark a let-bound value that may still need reduction while the
    /// checker is inside its binding. Returns whether this call
    /// set the mark, so the binding can clear exactly what it added with
    /// `unmark_let`: an enclosing binding's mark on a shared value survives.
    pub(super) fn mark_let(&mut self, v: u32) -> R<bool> {
        if matches!(self.vals[v as usize], Val::Delayed { .. } | Val::Ind(_))
            && !self.let_bit(2 * u64::from(v))
        {
            self.set_let_bit(2 * u64::from(v))?;
            return Ok(true);
        }
        Ok(false)
    }
    /// Leave a binding opened by `mark_let`. Values are interned, so the same
    /// thunk outlives the binding (a later comparison evaluates the same
    /// `let` by substitution); it must not stay marked there.
    pub(super) fn unmark_let(&mut self, v: u32, set: bool) {
        if set {
            let bit = 2 * u64::from(v);
            if let Some(word) = self.let_marks.get_mut((bit / 64) as usize) {
                *word &= !(1 << (bit % 64));
            }
        }
    }
    /// Whether `lazy_delta` may reduce `v` to fold it. Values not reached
    /// through a let-bound link, literals and values already reduced always
    /// may. A let-bound value is reduced within `LET_FOLD_BUDGET`, never past
    /// an enclosing allowance: at most half of the room it leaves. If the
    /// full allowance runs out, the link is recorded and not tried again.
    pub(super) fn let_fold_allowed(&mut self, v: u32) -> R<bool> {
        if self.let_marks.is_empty() {
            return Ok(true);
        }
        let mut link = NONE;
        let mut w = v;
        loop {
            if link == NONE && self.let_bit(2 * u64::from(w)) {
                link = w;
            }
            match self.vals[w as usize] {
                Val::Ind(t) => w = t,
                _ => break,
            }
        }
        if link == NONE || matches!(self.vals[w as usize], Val::Nat(_)) {
            return Ok(true);
        }
        // Already reduced by another route: folding costs nothing more.
        if !matches!(self.vals[w as usize], Val::Delayed { .. })
            && self.vals.rows[w as usize].meta.head() != NONE
        {
            return Ok(true);
        }
        if self.let_bit(2 * u64::from(link) + 1) {
            return Ok(false);
        }
        let saved = self.bounds;
        let room = self.limit.saturating_sub(self.steps) / 2;
        if room == 0 {
            return Ok(false);
        }
        let full = room >= LET_FOLD_BUDGET;
        let depth = self.binders.len();
        self.limit_total(self.steps.saturating_add(LET_FOLD_BUDGET.min(room)));
        let r = self.whnf(v);
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        match r {
            Ok(_) => Ok(true),
            // Our own allowance ran out: no fold. An outer allowance
            // propagates.
            Err(KErr::Abort) if self.steps <= self.limit => {
                if full {
                    self.set_let_bit(2 * u64::from(link) + 1)?;
                }
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }
    /// A natural literal for `v`. Inside `lazy_delta` (`lazy`), a let-bound
    /// operand is reduced only within `LET_FOLD_BUDGET`; past it there is no
    /// literal, and lazy delta continues by unfolding.
    /// Returns an append-only literal-store ID; NONE denotes canonical zero.
    /// Hold IDs, never copied digit buffers, across recursive normalization.
    /// Out of line so its locals stay off the whnf/nat_reduce_candidate
    /// recursion's per-level frame.
    #[inline(never)]
    pub(super) fn nat_value_in(&mut self, v: u32, lazy: bool) -> R<Option<u32>> {
        if lazy && !self.let_fold_allowed(v)? {
            probe_fold(2);
            return Ok(None);
        }
        // A symbolic product can recurse once per unit of its multiplier
        // long before the local step allowance runs out.
        if self.nat_fold_nesting >= RECOVERY_NESTING && self.recovering_fold {
            return Err(KErr::Abort);
        }
        // A materialized literal is already its own head. Keep the
        // admission above, and avoid entering the reducer just to find it.
        if let Val::Nat(n) = self.vals[v as usize] {
            return Ok(Some(n));
        }
        let saved = self.nat_fold_nesting;
        self.nat_fold_nesting = saved.saturating_add(1);
        let w = self.whnf(v);
        self.nat_fold_nesting = saved;
        let w = w?;
        match self.vals[w as usize] {
            Val::Nat(n) => Ok(Some(n)),
            Val::Const { ci, spine: 0, .. } => {
                if let Some((_, zero, _)) = self.nat_ctors()?
                    && ci == zero
                {
                    return Ok(Some(NONE));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }
    // Optional-query admission, never a closedness certificate. A reached
    // open case withholds the fold; a visit-cap exit retains the old
    // query on shallow descents or without active binders. No value is forced here and
    // neither Boolean result grants equality, inequality or checkedness.
    pub(super) fn admit_native_query(&mut self, root: u32) -> R<bool> {
        // On shallow descents the inspection cap admits the fold, so it must reach past the type
        // and instance arguments of a power tower: at 128 visits a Mathlib
        // tower over an open exponent was admitted, and reducing it unfolded
        // `Nat.pow` once per unit of that exponent. Reading only the slots a
        // closure's term reads no longer stops early at an unread local, so
        // a deeply buried read local can lie past 1,024 visits: the Arena
        // `short-circuit-and-bad` file needs more than 1,024 and at most
        // 2,048. The worklist lives in this frame only while the query runs;
        // no fold recursion happens under it.
        fn offer(stack: &mut [u32; ADMISSION_VISITS], len: &mut usize, value: u32) -> bool {
            if *len == stack.len() {
                return false;
            }
            stack[*len] = value;
            *len += 1;
            true
        }
        let mut stack = [0; ADMISSION_VISITS];
        stack[0] = root;
        let (mut len, mut visits) = (1, 0);
        while len != 0 {
            if visits == ADMISSION_VISITS {
                return Ok(probe_exit(!self.deep_fold_context(), 3));
            }
            visits += 1;
            self.step()?;
            len -= 1;
            let value = self.vals[stack[len] as usize];
            let (mut env, loose, mut spine, reads) = match value {
                Val::Local { .. } => return Ok(probe_exit(false, 0)),
                Val::Ind(v) | Val::Proj { x: v, .. } => {
                    if !offer(&mut stack, &mut len, v) {
                        return Ok(probe_exit(true, 4));
                    }
                    continue;
                }
                Val::Delayed { e, env, .. } => {
                    let node = self.exprs.get(e, self.b)?;
                    if node.has_free() {
                        return Ok(probe_exit(false, 1));
                    }
                    (env, node.loose_range(), 0, node.binding_mask())
                }
                Val::Lam(c) | Val::Pi(c) | Val::LamTy(c) => {
                    let dom = self.exprs.get(c.dom, self.b)?;
                    let body = self.exprs.get(c.body, self.b)?;
                    if dom.has_free() || body.has_free() {
                        return Ok(probe_exit(false, 1));
                    }
                    let r = dom.loose_range().max(body.loose_range().saturating_sub(1));
                    let reads = dom
                        .binding_mask()
                        .zip(body.binding_mask())
                        .map(|(d, b)| d | (b >> 1));
                    (c.env, r, 0, reads)
                }
                Val::Arrow { dom, cod } => {
                    if !offer(&mut stack, &mut len, dom) || !offer(&mut stack, &mut len, cod) {
                        return Ok(probe_exit(true, 4));
                    }
                    continue;
                }
                Val::Const { spine, .. } => (0, 0, spine, Some(0)),
                Val::Sort(_) | Val::Nat(_) | Val::Str(_) => continue,
            };
            if loose > 128 || self.cells.get(spine).len > 128 {
                return Ok(probe_exit(true, 5));
            }
            self.steps_by(u64::from(loose) + u64::from(self.cells.get(spine).len))?;
            // Inspect only the environment slots the closure's syntax reads
            // (the stored bound-read mask; a wide term keeps only its range).
            // A closure keeps every enclosing binder, so a slot below the
            // loose range may hold a local the term never mentions; reading
            // it as open withheld `Nat.mul 0 t` for a closed `t`, and the
            // unfolded product then recursed once per unit of a literal.
            for slot in 0..loose {
                if env == 0 {
                    return Ok(probe_exit(false, 2));
                }
                let node = self.envs[env as usize];
                if reads.is_none_or(|bits| slot < u32::BITS && bits & (1 << slot) != 0) {
                    if !offer(&mut stack, &mut len, node.val) {
                        return Ok(probe_exit(true, 4));
                    }
                    if matches!(value, Val::LamTy(_))
                        && node.ty() != NONE
                        && !offer(&mut stack, &mut len, node.ty())
                    {
                        return Ok(probe_exit(true, 4));
                    }
                }
                env = node.parent;
            }
            while spine != 0 {
                let cell = self.cells.get(spine);
                if cell.tag == 0 && !offer(&mut stack, &mut len, cell.item) {
                    return Ok(probe_exit(true, 4));
                }
                spine = cell.prev;
            }
        }
        Ok(probe_exit(true, 6))
    }
    pub(super) fn nat_reduce(&mut self, v: u32) -> R<Option<u32>> {
        self.nat_reduce_in(v, false)
    }
    // Keep refusal on the conversion path small. Non-unary/non-binary
    // constants already fail both guards below without a query or charge.
    #[inline(always)]
    pub(super) fn nat_reduce_in(&mut self, v: u32, lazy: bool) -> R<Option<u32>> {
        if self.neutral_head_only {
            return Ok(None);
        }
        let Val::Const { ci, spine, .. } = self.vals[v as usize] else {
            return Ok(None);
        };
        let count = self.cells.get(spine).len;
        if count != 1 && count != 2 {
            return Ok(None);
        }
        self.nat_reduce_candidate(v, lazy, ci, spine)
    }
    #[inline]
    fn deep_fold_context(&self) -> bool {
        // Scheduling only. An empty binder stack is not a closedness proof.
        self.nat_fold_nesting >= DEEP_FOLD_INTERVAL && !self.binders.is_empty()
    }
    #[inline]
    fn deep_fold_checkpoint(&self) -> bool {
        self.deep_fold_context()
            && !self.recovering_fold
            && self.nat_fold_nesting.is_multiple_of(DEEP_FOLD_INTERVAL)
    }
    #[inline(never)]
    fn nat_reduce_candidate(&mut self, v: u32, lazy: bool, ci: u32, spine: u32) -> R<Option<u32>> {
        // `Nat.succ` of a literal is the next literal (Lean's reduce_nat).
        if self.cells.get(spine).len == 1
            && let Some((_, _, succ)) = self.nat_ctors()?
            && ci == succ
        {
            let Some(arg) = self.arg_item(spine) else {
                return Ok(None);
            };
            // Folding x + n can expose succ (x + (n - 1)) once per
            // unit of n. Withholding leaves a constructor in WHNF.
            if (lazy
                || self.nat_fold_nesting == NAT_FOLD_QUERY_NESTING
                || self.deep_fold_checkpoint())
                && !self.admit_native_query(v)?
            {
                probe_fold(1);
                return Ok(None);
            }
            if let Some(x) = self.nat_value_in(arg, lazy)? {
                probe_fold(0);
                self.observe_natural(x, NONE)?;
                let next = match nat_literal(&self.nats, x) {
                    NatLit::Small(n) if *n < u64::MAX => NatLit::Small(n + 1),
                    NatLit::Computed(..) => {
                        return self.adjacent_computed(x, Operation::Add).map(Some);
                    }
                    other => {
                        let d = nat_digits(other)?;
                        match crate::check::natural::successor(d.as_bytes(), self.b) {
                            Ok(d) => {
                                let lit = parse_nat(d.as_bytes(), self.b, &mut self.reserved);
                                d.retire(self.b)?;
                                lit?
                            }
                            Err(crate::check::natural::Error::Resource(e)) => return Err(e.into()),
                            Err(_) => return Ok(None),
                        }
                    }
                };
                return Ok(Some(self.nat(next)?));
            }
            return Ok(None);
        }
        if self.cells.get(spine).len != 2 {
            return Ok(None);
        }
        let info = self.const_view(ci)?;
        // Only two completed negative codes in this epoch can skip both queries.
        if !info.params.is_empty() || (info.natop == 1 && info.natpred == 1) {
            return Ok(None);
        }
        let op = self.natop(ci)?;
        let pred = if op.is_none() {
            self.natpred(ci)?
        } else {
            None
        };
        if pred == Some(true)
            && !lazy
            && self
                .arg_item(spine)
                .is_some_and(|c| matches!(self.vals[c as usize], Val::Local { spine: 0, .. }))
            && self.cells.get(self.cells.get(spine).prev).tag == 0
            && self.const_view(ci)?.delta().is_some()
        {
            let exposed = self.neutral_equality(v)?;
            self.prefer_ordinary |= exposed.is_some();
            return Ok(exposed);
        }
        if op.is_none() && pred.is_none() {
            return Ok(None);
        }
        // Same guard as the successor fold: `x * n` exposes
        // `x * (n - 1) + x`, whose fold would reduce the open product again,
        // one level per unit of `n`. The unfolded application is a valid
        // result without the fold.
        if (lazy
            || self.nat_fold_nesting == NAT_FOLD_QUERY_NESTING
            || (self.deep_fold_checkpoint()
                && !(op == Some(Operation::Add)
                    && self
                        .arg_item(self.cells.get(spine).prev)
                        .is_some_and(|left| visible_sum_head(&self.vals, left, ci)))))
            && !self.admit_native_query(v)?
        {
            // Only the first checkpoint may initiate bounded recovery.
            if lazy
                || self.nat_fold_nesting != NAT_FOLD_QUERY_NESTING
                || self.fold_recovery_left == 0
                || (self.testing_nonzero
                    && op == Some(Operation::Add)
                    && self.known_increment(spine))
            {
                probe_fold(1);
                return Ok(None);
            }
            return self.recover_binary_fold(spine, op, pred);
        }
        let result = self.binary_fold(spine, lazy, op, pred);
        if self.recovering_fold && matches!(result, Ok(Some(_))) {
            // Only a completed nested fold can reset the stall clock.
            // Neither the enclosing limits nor charged work change.
            self.fold_recovery_end = self.steps.saturating_add(self.fold_recovery_left);
        }
        result
    }

    // A rigid right operand rules out a two-numeral equality fold.
    // Demand constructors through ordinary delta/iota only. The result
    // is a reduct, never evidence that the comparison has failed.
    #[inline(never)]
    fn neutral_equality(&mut self, v: u32) -> R<Option<u32>> {
        let saved = self.bounds;
        let depth = self.binders.len();
        self.limit_total(self.steps.saturating_add(ARGS_BUDGET));
        // nat_reduce_in never starts this scope under an existing
        // neutral observation. Only completed delta/WHNF reductions
        // can remain in the same graph, including after local abort.
        debug_assert!(!self.neutral_head_only);
        self.neutral_head_only = true;
        let result = self.unfold_value(v).and_then(|x| self.whnf(x));
        self.neutral_head_only = false;
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        match recovery_result(
            result.map(|w| (w != v).then_some(w)),
            self.steps,
            self.limit,
            self.progress_blocks(),
        ) {
            Err(KErr::Unsupported) => Ok(None),
            other => other,
        }
    }

    // On an already refused open sum, ordinary reduction of a + 1 can
    // expose a successor without normalizing a. Inspect only existing
    // values in this attempt, never force a delayed argument for a hint.
    // A hit merely leaves the ordinary reduction path in charge.
    fn known_increment(&self, spine: u32) -> bool {
        let Some(rhs) = self.arg_item(spine) else {
            return false;
        };
        let rhs = match self.vals[rhs as usize] {
            Val::Ind(v) => v,
            _ => rhs,
        };
        let whnf = self.vals.rows[rhs as usize].meta.head();
        let value = if whnf == NONE { rhs } else { whnf };
        matches!(self.vals[value as usize], Val::Nat(id)
            if matches!(nat_literal(&self.nats, id), NatLit::Small(1)))
    }

    // A reached local can be discarded by reduction. Try only the same
    // validated operation. Operand evaluation increments nat_fold_nesting,
    // so it cannot start a fresh recovery at this checkpoint.
    #[inline(never)]
    fn recover_binary_fold(
        &mut self,
        spine: u32,
        op: Option<Operation>,
        pred: Option<bool>,
    ) -> R<Option<u32>> {
        let saved = self.bounds;
        let depth = self.binders.len();
        let start = self.steps;
        self.fold_recovery_end = start.saturating_add(self.fold_recovery_left);
        self.recovering_fold = true;
        let result = self.binary_fold(spine, false, op, pred);
        self.recovering_fold = false;
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        if !matches!(result, Ok(Some(_))) {
            self.fold_recovery_left = self.fold_recovery_left.saturating_sub(self.steps - start);
        }
        recovery_result(result, self.steps, self.limit, self.progress_blocks())
    }

    fn binary_fold(
        &mut self,
        spine: u32,
        lazy: bool,
        op: Option<Operation>,
        pred: Option<bool>,
    ) -> R<Option<u32>> {
        let tip = self.cells.get(spine);
        debug_assert_eq!(tip.len, 2);
        let (Some(a), Some(c)) = (self.arg_item(tip.prev), self.arg_item(spine)) else {
            return Ok(None);
        };
        // The caller has authenticated this Boolean predicate. Unknown
        // shape or overlapping intervals still require the literal path.
        if let Some(equality) = pred
            && let Some(result) = self.compare_power_terms(a, c, equality, lazy)?
        {
            return self.predicate_answer(result);
        }
        let Some(x) = self.nat_value_in(a, lazy)? else {
            probe_fold(3);
            return Ok(None);
        };
        // natpred returns Some(false) only for the checked ≤ predicate.
        // One ≤ n needs only zero versus successor. This is not a claim
        // about strictness of any intervening operation. Suppress only
        // optional recovery and restore the ambient hint before any exit.
        let rhs = if a == c {
            // This exact value already reduced to an immutable literal.
            Ok(Some(x))
        } else if pred == Some(false) && matches!(nat_literal(&self.nats, x), NatLit::Small(1)) {
            let saved = self.testing_nonzero;
            self.testing_nonzero = true;
            let result = self.nat_value_in(c, lazy);
            self.testing_nonzero = saved;
            result
        } else {
            self.nat_value_in(c, lazy)
        };
        let Some(y) = rhs? else {
            probe_fold(4);
            return Ok(None);
        };
        probe_fold(0);
        // Both recursive observations are complete before borrowing digits.
        // Literal entries are immutable and cannot retire within this attempt.
        self.observe_pair(x, y)?;
        let Some(op) = op else {
            let equality = pred == Some(true);
            let order = compare_naturals(
                nat_literal(&self.nats, x),
                nat_literal(&self.nats, y),
                self.b,
            )?;
            let answer = if equality {
                order.is_eq()
            } else {
                !order.is_gt()
            };
            let Some(name) = self.env.natural_predicate_constructor(answer) else {
                return no();
            };
            let bci = self.const_info(name)?;
            return Ok(Some(self.push(Val::Const {
                reduction: NONE,
                ci: bci,
                li: 0,
                spine: 0,
            })?));
        };
        // At most 129 machine remainders for u64 Euclid, admitted once.
        if op == crate::check::natural::Operation::Gcd {
            self.steps_by(129)?;
        }
        let recipe = Recipe {
            op,
            left: x,
            right: y,
        };
        let (x, y) = (nat_literal(&self.nats, x), nat_literal(&self.nats, y));
        let r = match nat_small(op, x, y) {
            Some(r) => NatLit::Small(r),
            None if use_binary_operation(op, x, y) => {
                return self.store_product(recipe).map(Some);
            }
            None => {
                let (xs, ys) = (nat_digits(x)?, nat_digits(y)?);
                match crate::check::natural::arithmetic(op, xs.as_bytes(), ys.as_bytes(), self.b) {
                    Ok(d) => {
                        let lit = parse_nat(d.as_bytes(), self.b, &mut self.reserved);
                        d.retire(self.b)?;
                        lit?
                    }
                    Err(crate::check::natural::Error::Resource(e)) => return Err(e.into()),
                    Err(crate::check::natural::Error::Unsupported) => {
                        probe_fold(5);
                        return Err(KErr::LiteralArithmetic);
                    }
                }
            }
        };
        Ok(Some(self.nat(r)?))
    }
    /// `Quot.lift f h (Quot.mk r a) ↦ f a` and `Quot.ind() h (Quot.mk r a) ↦ h a`.
    pub(super) fn quot_reduce(&mut self, ci: u32, spine: u32) -> R<Option<u32>> {
        let (major_at, f_at) = match self.const_view(ci)?.quot() {
            Some(QuotientRole::Lift) => (5usize, 3usize),
            Some(QuotientRole::Induction) => (4, 3),
            _ => return Ok(None),
        };
        if (self.cells.get(spine).len as usize) <= major_at {
            return Ok(None);
        }
        let Some(args) = self.spine_args_opt(spine)? else {
            return Ok(None);
        };
        let res = (|| {
            let q = self.whnf(args[major_at])?;
            let Val::Const {
                ci: mk, spine: ms, ..
            } = self.vals[q as usize]
            else {
                return Ok(None);
            };
            if self.const_view(mk)?.quot() != Some(QuotientRole::Constructor)
                || self.cells.get(ms).len != 3
            {
                return Ok(None);
            }
            let Some(a) = self.arg_item(ms) else {
                return Ok(None);
            };
            let mut all = self.scratch.pop().unwrap_or_default();
            all.clear();
            let result = (|| {
                self.scratch_room(&mut all, args.len() - major_at)?;
                all.push(a);
                all.extend_from_slice(&args[major_at + 1..]);
                self.apply_many(args[f_at], &all).map(Some)
            })();
            self.scratch_finish(result, [all])
        })();
        self.scratch_finish(res, [args])
    }
    pub(super) fn iota(&mut self, ci: u32, li: u32, spine: u32) -> R<Option<u32>> {
        let Some(rec) = self.const_view(ci)?.rec() else {
            return Ok(None);
        };
        let major_at = (rec.common + rec.nidx) as usize;
        let n = self.cells.get(spine).len as usize;
        if n <= major_at {
            return Ok(None);
        }
        // Each predecessor reduces length by one. Reaching zero here
        // means we collected all n unforced IDs without a projection.
        let mut small = [0; 8];
        let mut cursor = spine;
        if let Some(dst) = small.get_mut(..n) {
            for arg in dst.iter_mut().rev() {
                let cell = self.cells.get(cursor);
                if cell.tag != 0 {
                    break;
                }
                *arg = cell.item;
                cursor = cell.prev;
            }
        }
        let mut held;
        let args = if cursor == 0 {
            // Match the scratch admission and nested pool occupancy of
            // spine_args, including cleanup on a cold reservation error.
            held = self.scratch.pop().unwrap_or_default();
            held.clear();
            if let Err(error) = self.scratch_room(&mut held, n) {
                return self.scratch_finish(Err(error), [held]);
            }
            &small[..n]
        } else {
            // Reduce below the root-most projection and replay the suffix.
            if let Some(prefix) = self.proj_prefix(spine) {
                return match self.iota(ci, li, prefix)? {
                    Some(r) => Ok(Some(self.replay_from(r, spine, prefix)?)),
                    None => Ok(None),
                };
            }
            held = self.spine_args(spine)?;
            &held[..]
        };
        let r = self.iota_args(ci, li, spine, rec, args, major_at);
        self.scratch_finish(r, [held])
    }
    fn iota_args(
        &mut self,
        ci: u32,
        li: u32,
        spine: u32,
        rec: Rec,
        args: &[u32],
        major_at: usize,
    ) -> R<Option<u32>> {
        // A checked major need not normalize. For eligible structure families,
        // eta exposes the constructor without demanding its fields.
        let renovation = matches!(
            self.levels.profile(),
            crate::check::rules::RuleProfile::LeanExport320
        );
        if renovation && rec.rules.is_empty() {
            return Ok(None);
        }
        let mut ctor = None;
        if rec.eta {
            let original = self.force(args[major_at])?;
            ctor = self.ctor_app(original, rec.family)?;
            if ctor.is_none() {
                // Completed exact-value memos retain the graph's typed context.
                // Reuse an ordinary constructor before allocating eta fields;
                // a miss requests no new normalization and proves nothing.
                if !renovation {
                    for cached in [
                        self.vals.rows[original as usize].meta.head(),
                        self.core_result(original),
                    ] {
                        if cached != NONE {
                            ctor = self.ctor_app(cached, rec.family)?;
                            if ctor.is_some() {
                                break;
                            }
                        }
                    }
                }
                if ctor.is_none() {
                    ctor = self.struct_ctor(original, rec.family)?;
                }
            }
        }
        // K first, on the major as it stands: a proof premise of a K-like
        // family is never reduced when its type already fixes the
        // constructor. `k_ctor` admits the constructor only after
        // its type is definitionally equal to the major's, so trying it
        // before reduction adds no rule; on a refusal reduction continues.
        if ctor.is_none() && rec.k {
            let original = self.force(args[major_at])?;
            ctor = self.ctor_app(original, rec.family)?;
            // Completed results for these exact graph values only: a miss
            // requests no normalization and proves nothing.
            if !renovation {
                for cached in [
                    self.vals.rows[original as usize].meta.head(),
                    self.core_result(original),
                ] {
                    if ctor.is_none() && cached != NONE {
                        ctor = self.ctor_app(cached, rec.family)?;
                    }
                }
            }
            if ctor.is_none() {
                ctor = self.k_ctor(original, rec, li)?;
            }
        }
        if ctor.is_none() {
            let mut major = if renovation && !rec.data_major {
                let original = self.force(args[major_at])?;
                let ty = self.infer_value(original)?.ok_or(KErr::Unsupported)?;
                match self.prop_status(ty)? {
                    Some(true) => original,
                    Some(false) => self.whnf(original)?,
                    None => return Err(KErr::Unsupported),
                }
            } else {
                self.whnf(args[major_at])?
            };
            if let Val::Str(e) = self.vals[major as usize] {
                let x = self.expand_str(e)?;
                major = self.whnf(x)?;
            }
            if let Val::Nat(n) = self.vals[major as usize]
                && let Some((nat, zero, succ)) = self.nat_ctors()?
                && self.const_view(nat)?.canon == rec.family
            {
                self.observe_natural(n, NONE)?;
                major = match &self.nats[n as usize] {
                    NatLit::Small(0) => self.push(Val::Const {
                        ci: zero,
                        li: 0,
                        spine: 0,
                        reduction: NONE,
                    })?,
                    _ => {
                        let pred = self.predecessor_value(n)?;
                        let spine = self.cell(0, pred, 0)?;
                        self.push(Val::Const {
                            ci: succ,
                            li: 0,
                            spine,
                            reduction: NONE,
                        })?
                    }
                };
            }
            ctor = self.ctor_app(major, rec.family)?;
            if ctor.is_none() && rec.k {
                ctor = self.k_ctor(major, rec, li)?;
            }
            if ctor.is_none() && (!renovation || rec.eta) {
                ctor = self.struct_ctor(major, rec.family)?;
            }
        }
        let Some((cci, cspine)) = ctor else {
            return Ok(None);
        };
        let ccanon = self.const_view(cci)?.canon;
        let mut found = None;
        for (i, rule) in rec.rules.rule_slice(self.env)?.iter().enumerate() {
            if self.canon(rule.constructor)? == ccanon {
                found = Some((i as u32, *rule));
                break;
            }
        }
        let Some((index, rule)) = found else {
            return Ok(None);
        };
        let Some(mut cargs) = self.spine_args_opt(cspine)? else {
            return Ok(None);
        };
        if cargs.len() != (rec.cparams + rule.num_fields) as usize {
            self.recycle(cargs)?;
            return Ok(None);
        }
        let res = (|| {
            if let Some(inputs) = rule.inputs
                && inputs.minor.get() < rec.common
                && inputs
                    .self_field
                    .is_none_or(|f| rec.nidx == 0 && f.get() <= rule.num_fields)
            {
                let extra = &args[major_at + 1..];
                let extra_slots = extra
                    .len()
                    .checked_add(usize::from(inputs.self_field.is_some()))
                    .ok_or(ResourceError::Counter)?;
                self.scratch_room(&mut cargs, extra_slots)?;
                if let Some(field) = inputs.self_field {
                    // The outer immutable spine already holds the exact common
                    // arguments. Replace the major by this real constructor
                    // field and leave the recursive call in neutral form.
                    let child = cargs[rec.cparams as usize..][field.get() as usize - 1];
                    self.steps_by(extra.len() as u64 + 1)?;
                    let mut prefix = spine;
                    for _ in 0..=extra.len() {
                        prefix = self.cells.get(prefix).prev;
                    }
                    let ih = self.extend_neutral(
                        values::NeutralHead::Constant(ci, li),
                        prefix,
                        child,
                        0,
                    )?;
                    cargs.push(ih);
                }
                cargs.extend_from_slice(extra);
                let operands = &cargs[rec.cparams as usize..];
                let minor = args[inputs.minor.get() as usize];
                return if operands.is_empty() {
                    self.force(minor)
                } else {
                    self.apply_many(minor, operands)
                }
                .map(Some);
            }
            let key = (ci, li, index);
            let rhs = match self.rule_rhs.get(&key) {
                Some(&v) => v,
                None => {
                    let v = self.eval(rule.rhs, 0, li)?;
                    map_put(self.b, &mut self.reserved, &mut self.rule_rhs, key, v)?;
                    v
                }
            };
            let mut all = self.scratch.pop().unwrap_or_default();
            all.clear();
            let res = (|| {
                self.scratch_room(&mut all, args.len() + cargs.len())?;
                all.extend_from_slice(&args[..rec.common as usize]);
                all.extend_from_slice(&cargs[rec.cparams as usize..]);
                all.extend_from_slice(&args[major_at + 1..]);
                self.apply_many(rhs, &all)
            })();
            self.scratch_finish(res.map(Some), [all])
        })();
        self.scratch_finish(res, [cargs])
    }
    fn ctor_app(&mut self, v: u32, family: u32) -> R<Option<(u32, u32)>> {
        if let Val::Const { ci, spine, .. } = self.vals[v as usize]
            && let Some((fam, _)) = self.const_view(ci)?.ctor()
            && fam == family
        {
            return Ok(Some((ci, spine)));
        }
        Ok(None)
    }
    /// K: a major of the right type is replaced by the unique field-free constructor.
    fn k_ctor(&mut self, major: u32, rec: Rec, _li: u32) -> R<Option<(u32, u32)>> {
        let Some(candidate) = self.k_candidate(major, rec)? else {
            return Ok(None);
        };
        if !self.defeq_types(candidate.constructor_type, candidate.major_type)? {
            return Ok(None);
        }
        Ok(Some((candidate.constructor, candidate.spine)))
    }

    /// Derive the same major and constructor types for either K judgment.
    pub(super) fn k_candidate(&mut self, major: u32, rec: Rec) -> R<Option<KCandidate>> {
        let Some(rule) = rec.rules.rule_slice(self.env)?.first().copied() else {
            return Ok(None);
        };
        if rule.num_fields != 0 {
            return Ok(None);
        }
        let Some(ty) = self.infer_value(major)? else {
            return Ok(None);
        };
        let ty = self.whnf(ty)?;
        let Val::Const {
            ci: ind,
            li: ind_li,
            spine,
            ..
        } = self.vals[ty as usize]
        else {
            return Ok(None);
        };
        let Some(info) = self.const_view(ind)?.ind() else {
            return Ok(None);
        };
        if self.const_view(ind)?.canon != rec.family {
            return Ok(None);
        }
        let Some(args) = self.spine_args_opt(spine)? else {
            return Ok(None);
        };
        if args.len() != (info.nparams + info.nidx) as usize {
            self.recycle(args)?;
            return Ok(None);
        }
        let res = (|| {
            let cci = self.const_info(rule.constructor)?;
            let cli = self.rebind_instance(cci, ind_li)?;
            let c = self.push(Val::Const {
                ci: cci,
                li: cli,
                spine: 0,
                reduction: NONE,
            })?;
            let mut cspine = 0;
            for &p in &args[..info.nparams as usize] {
                cspine = self.cell(cspine, p, 0)?;
            }
            Ok((c, cspine, cci, cli))
        })();
        let (mut c, cspine, cci, cli) = self.scratch_finish(res, [args])?;
        if cspine != 0 {
            c = self.push(Val::Const {
                ci: cci,
                li: cli,
                spine: cspine,
                reduction: NONE,
            })?;
        }
        let Some(cty) = self.infer_value(c)? else {
            return Ok(None);
        };
        Ok(Some(KCandidate {
            constructor: cci,
            spine: cspine,
            constructor_type: cty,
            major_type: ty,
        }))
    }
    /// Structure eta for iota: expand a non-constructor major of a structure type.
    pub(super) fn struct_ctor(&mut self, major: u32, family: u32) -> R<Option<(u32, u32)>> {
        // The caller already has a typed major. In 3.2.0 an outer eta
        // expansion can supply a lazy field to a nested recursor. Its
        // projected type must independently expose this recursor's family
        // and eta permission below. No permission flows from the parent.
        // A projection is already forced. Require a populated type slot
        // so infer_value cannot recurse through uncached parent projections.
        match self.vals[major as usize] {
            Val::Local { .. } | Val::Const { .. } => {}
            Val::Proj { .. }
                if matches!(
                    self.levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                ) && self.cached_type(major) != NONE => {}
            _ => return Ok(None),
        }
        // A warm ineligible family still avoids type observation. A cold
        // metadata slot is not evidence of ineligibility: observing the major's
        // type can itself load its committed family.
        if let Some(&fci) = self.const_by_canon.get(&family)
            && !self
                .const_view(fci)?
                .ind()
                .is_some_and(|info| info.permissions.has_eta())
        {
            return Ok(None);
        }
        let Some(ty) = self.infer_value(major)? else {
            return Ok(None);
        };
        let ty = self.whnf(ty)?;
        let Val::Const {
            ci: ind,
            li: ind_li,
            spine,
            ..
        } = self.vals[ty as usize]
        else {
            return Ok(None);
        };
        // The exposed type supplies both the validated metadata and the family
        // identity. No cache entry or incomplete observation supplies authority.
        let fci = ind;
        if self.const_view(fci)?.canon != family {
            return Ok(None);
        }
        let Some(info) = self.const_view(fci)?.ind() else {
            return Ok(None);
        };
        if !info.permissions.has_eta() {
            return Ok(None);
        }
        let Some(prop) = self.prop_status(ty)? else {
            return Ok(None);
        };
        let Some(params) = self.spine_args_opt(spine)? else {
            return Ok(None);
        };
        if params.len() != info.nparams as usize {
            self.recycle(params)?;
            return Ok(None);
        }
        let result = (|| {
            let rule = info.ctors.rule_slice(self.env)?[0];
            let cci = self.const_info(rule.constructor)?;
            let cli = self.rebind_instance(cci, ind_li)?;
            let mut telescope = self.const_type(cci, cli)?;
            let mut cspine = 0;
            for &p in params.iter() {
                cspine = self.cell(cspine, p, 0)?;
                let binder = self.pi_like(telescope)?;
                telescope = self.instantiate(binder, p)?;
            }
            for i in 0..rule.num_fields {
                let binder = self.pi_like(telescope)?;
                let field_type = self.binder_dom(binder)?;
                if prop && self.prop_status(field_type)? != Some(true) {
                    return Ok(None);
                }
                // Construction invariant: exact validated family/arity and this
                // instantiated constructor telescope justify the projection.
                // Prop projections admit proof fields only. Do not call proj:
                // it would WHNF the very major eta is intended not to demand.
                let field = self.push(Val::Proj {
                    x: major,
                    idx: i,
                    sci: fci,
                    core: NONE,
                })?;
                self.cache_type(field, field_type)?;
                cspine = self.cell(cspine, field, 0)?;
                // Only a later field consumes this instantiated telescope.
                // Committed constructor validation already checks its result family.
                if i + 1 < rule.num_fields {
                    telescope = self.instantiate(binder, field)?;
                }
            }
            Ok(Some((cci, cspine)))
        })();
        self.scratch_finish(result, [params])
    }

    // ---------- inference ----------
}

// A repeated probe on a left-associated sum can make ordinary unfolding
// revisit the same prefix at every step. Inspect only existing values in
// this kernel. A delayed operand could hide a product and must keep the
// probe. Matching the head schedules the normal fold, never certifies a
// literal, a type or equality. In particular the fold must check both operands.
fn visible_sum_head(vals: &Values, mut left: u32, add: u32) -> bool {
    for _ in 0..4 {
        match vals[left as usize] {
            Val::Ind(next) => left = next,
            Val::Const { ci, .. } => return ci == add,
            _ => return false,
        }
    }
    false
}

/// The initial inspection can exhaust its visits before reaching a local.
/// Recheck on deep descents outside bounded recovery.
const NAT_FOLD_QUERY_NESTING: u32 = 16;
const DEEP_FOLD_INTERVAL: u32 = 256;
const RECOVERY_NESTING: u32 = 512;

/// Maximum visits per inspection. Deep open contexts defer on this cap.
pub(super) const ADMISSION_VISITS: usize = 4096;

// A final partial charge block can cross the global cap even when a
// local query succeeds. Only our own timeout may resume ordinary delta.
fn recovery_result(
    result: R<Option<u32>>,
    steps: u64,
    inherited_limit: u64,
    completed: u64,
) -> R<Option<u32>> {
    match result {
        Err(e @ (KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit)) => Err(e),
        Err(KErr::Abort) if steps > inherited_limit => Err(KErr::Abort),
        _ if over_step_cap(steps, completed) => step_limit(),
        Err(KErr::Abort) => Ok(None),
        other => other,
    }
}
