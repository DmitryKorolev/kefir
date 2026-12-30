//! Positive conversion for independently well-typed terms in one immutable DAG.
//! No comparison writes a verified type. Failure leaves the whole declaration
//! to the ordinary checker, including every check of an original argument.

use super::*;

impl<'w> Dag<'_, '_, 'w> {
    // The larger ID owns the first successful comparison. An application
    // has one spare word, enough for a smaller ID and two premise bits.
    // Class three is unused, so no encoded pair equals NONE. Use the
    // owner's range for both lookup and insertion. An empty eligible
    // slot then rules out *all* entries in the table for that owner.
    #[inline]
    fn confirmed(&self, key: (Id, Id), class: usize) -> bool {
        if key.1 < (1 << 30)
            && let Node::App(_, _, first) = self.node(key.1)
        {
            let hit = first == (key.0 << 2 | class as u32);
            if first == NONE || hit {
                return hit;
            }
        }
        self.h.equal_pairs[class].contains_key(&key)
    }

    #[inline]
    fn confirm(&mut self, key: (Id, Id), class: usize) -> R<()> {
        if key.1 < (1 << 30) && self.record_first(key.1, key.0 << 2 | class as u32) {
            return Ok(());
        }
        map_put(
            self.k.b,
            &mut self.reserved,
            &mut self.h.equal_pairs[class],
            key,
            (),
        )
    }

    #[inline]
    pub(super) fn equal(&mut self, a: Id, b: Id, mode: Compared) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        self.k.enter()?;
        // The visible prefix can grow. Prior constants keep their meanings,
        // restored universe IDs and immutable closures keep their identities.
        // Eigenvariables have fresh ranks and their
        // intrinsic types. A receipt proves exactly one symmetric equation
        // under the original comparison premise, never input checkedness.
        let class = match mode {
            Compared::Types => 0,
            Compared::NonProof => 1,
            Compared::Terms => 2,
        };
        let key = (a.min(b), a.max(b));
        if self.confirmed(key, class) {
            self.k.leave();
            return Ok(true);
        }
        // Failed search is a scheduling hint in precisely one declaration.
        // A completed positive receipt always wins. Reusing a failure can
        // only send this obligation to the ordinary complete evaluator.
        let blocked = (
            a | ((class as u32 & 1) << 31),
            b | (((class as u32 >> 1) & 1) << 31),
        );
        if !self.misses.is_empty()
            && let Some(&kind) = self.misses.get(&blocked)
        {
            self.k.leave();
            self.k.step()?;
            return if kind == 1 { Ok(false) } else { no() };
        }
        let mark = self.next_local;
        let result = self.conv_inner(a, b, mode);
        self.next_local = mark;
        self.k.leave();
        // No in-progress or failed entry. A completed child equation remains
        // valid even when a later sibling exhausts its optional allowance.
        if matches!(result, Ok(true)) {
            self.confirm(key, class)?;
        }
        if matches!(result, Ok(false) | Err(KErr::Unsupported)) {
            let kind = if result.is_ok() { 1 } else { 2 };
            map_put(
                self.k.b,
                &mut self.scratch_bytes,
                &mut self.misses,
                blocked,
                kind,
            )?;
        }
        result
    }

    // This hint can only suppress an optional proof-irrelevance attempt.
    // 0 = unexamined, 1 = no exclusion, 2+n = data through n arguments.
    // It is independent of arguments and universes. CInfo travels with
    // its committed signature and a reloaded descriptor starts cold.
    #[inline]
    fn data_result(&mut self, a: Id) -> R<bool> {
        let (head, args) = self.parts(a);
        let Node::Const(ci, _) = self.node(head) else {
            return Ok(false);
        };
        let view = self.k.const_view(ci)?;
        let mut bound = view.data_bound;
        if bound == 0 {
            let ty = view.ty;
            bound = self.result_bound(ty)?;
            self.k.const_view_mut(ci)?.data_bound = bound;
        }
        Ok(bound >= 2 && args.len <= u32::from(bound - 2))
    }

    #[inline(never)]
    fn result_bound(&mut self, ty: Option<ExprId>) -> R<u8> {
        let Some(mut id) = ty else {
            return Ok(1);
        };
        // A literal telescope supplies the domains of bound families.
        let mut domains = [id; 32];
        let mut n = 0;
        loop {
            self.k.step()?;
            let e = self.k.exprs.get(id, self.k.b)?;
            let Some((d, body)) = e.pi_operands(self.k.exprs, self.k.b)? else {
                break;
            };
            if n == domains.len() {
                return Ok(1);
            }
            domains[n] = d;
            n += 1;
            id = body;
        }
        let limit = 2 + n as u8;
        // A sort is never a proof, including Prop itself.
        let mut arity = 0;
        let mut family = loop {
            self.k.step()?;
            let row = self.k.exprs.get(id, self.k.b)?;
            if let Some((f, _)) = row.application_operands(self.k.b) {
                if arity == 32 {
                    return Ok(1);
                }
                arity += 1;
                id = f;
                continue;
            }
            match row.kind(self.k.exprs, self.k.levels, self.k.b)? {
                ExprKind::Sort(_) if arity == 0 => return Ok(limit),
                ExprKind::Bound(i) if (i as usize) < n => break domains[n - 1 - i as usize],
                ExprKind::Constant(name, _) => {
                    let Some(sig) = self.k.env.lookup_visible(
                        name,
                        self.k.before,
                        self.k.formation,
                        self.k.names,
                        self.k.b,
                    )?
                    else {
                        return Ok(1);
                    };
                    let TypeSource::Original(t) = sig.ty else {
                        return Ok(1);
                    };
                    if sig.safety != Safety::Safe {
                        return Ok(1);
                    }
                    break t;
                }
                _ => return Ok(1),
            }
        };
        // Require exact arity, and a sort positive under every level
        // substitution. Partial Pi results preserve that positivity.
        for _ in 0..arity {
            self.k.step()?;
            let e = self.k.exprs.get(family, self.k.b)?;
            let Some((_, body)) = e.pi_operands(self.k.exprs, self.k.b)? else {
                return Ok(1);
            };
            family = body;
        }
        let e = self.k.exprs.get(family, self.k.b)?;
        if let ExprKind::Sort(u) = e.kind(self.k.exprs, self.k.levels, self.k.b)?
            && self.k.levels.get(u, self.k.b)?.positive()
                == crate::syntax::levels::LevelPositive::Proven
        {
            return Ok(limit);
        }
        Ok(1)
    }

    fn conv_inner(&mut self, mut a: Id, mut b: Id, mode: Compared) -> R<bool> {
        let mut proofs = mode == Compared::Terms;
        loop {
            if a == b {
                return Ok(true);
            }
            match (self.node(a), self.node(b)) {
                (Node::Sort(x), Node::Sort(y)) => return self.k.level_eq(x, y),
                (Node::Small(..), Node::Small(..)) => return Ok(false),
                (Node::Lit(x), Node::Lit(y)) => {
                    let (nat, xs) = self.conv_literal(x)?;
                    let (other, ys) = self.conv_literal(y)?;
                    if nat != other || xs.len() != ys.len() {
                        return Ok(false);
                    }
                    self.k.steps_by(xs.len() as u64)?;
                    return Ok(xs == ys);
                }
                (Node::Lam(d, _), Node::Lam(e, _))
                | (Node::Pi(d, _) | Node::Fun(d, _), Node::Pi(e, _) | Node::Fun(e, _)) => {
                    if !self.equal(d, e, Compared::Types)? {
                        return Ok(false);
                    }
                    // A Fun body denotes typeof(body), a Pi body denotes body.
                    // inst preserves this distinction even for identical scopes.
                    let x = self.fresh(d)?;
                    let ax = self.inst(a, x)?;
                    let bx = self.inst(b, x)?;
                    let body_mode = if matches!(self.node(a), Node::Lam(..)) {
                        Compared::Terms
                    } else {
                        Compared::Types
                    };
                    return self.equal(ax, bx, body_mode);
                }
                _ => {}
            }

            // Meet on the raw head before exposing either eliminator's major
            // or entering a definition. A failed probe is never inequality.
            if self.conv_aligned(a, b, proofs)? {
                return Ok(true);
            }
            if proofs {
                proofs = false;
                if !matches!(
                    self.node(a),
                    Node::Sort(_) | Node::Lit(_) | Node::Small(..) | Node::Pi(..) | Node::Fun(..)
                ) && !self.data_result(a)?
                {
                    let ty = self.known(a)?;
                    if self.conv_prop(ty)? {
                        let other = self.known(b)?;
                        return self.equal(ty, other, Compared::Types);
                    }
                }
            }

            let (x, y) = (self.core(a)?, self.core(b)?);
            if a != x || b != y {
                a = x;
                b = y;
            } else {
                let (p, q) = (self.conv_priority(a)?, self.conv_priority(b)?);
                if p.is_none() && q.is_none() {
                    break;
                }
                // Prefer the higher-priority head. Even on a tie the first
                // reduct may be exactly the other, still unopened term.
                if p >= q {
                    let Some(next) = self.delta(a)? else {
                        return no();
                    };
                    a = next;
                    if a == b {
                        return Ok(true);
                    }
                }
                if q >= p {
                    let Some(next) = self.delta(b)? else {
                        return no();
                    };
                    b = next;
                }
            }
            self.k.step()?;
        }
        if mode == Compared::Types {
            return Ok(false);
        }
        match (self.node(a), self.node(b)) {
            (Node::Lam(d, _), _) => self.conv_eta(a, d, b),
            (_, Node::Lam(d, _)) => self.conv_eta(b, d, a),
            (Node::Small(x, y), _) => self.conv_small(x, y, b),
            (_, Node::Small(x, y)) => self.conv_small(x, y, a),
            (Node::Lit(e), _) | (_, Node::Lit(e)) => {
                // build stored every word-sized natural as Small. A remaining
                // literal is a string or too wide for the constructor walk.
                // Preserve the original comparison charge on word overflow.
                let (nat, bytes) = self.conv_literal(e)?;
                if nat && bytes.len() == (u64::MAX.ilog10() + 1) as usize {
                    self.k.steps_by(bytes.len() as u64)?;
                }
                Ok(false)
            }
            _ => self.conv_structure(a, b),
        }
    }

    #[inline]
    fn conv_priority(&mut self, t: Id) -> R<Option<(u8, u32)>> {
        let (f, _) = self.parts(t);
        match self.node(f) {
            Node::Const(ci, _) => Ok(self.k.const_view(ci)?.delta()),
            _ => Ok(None),
        }
    }

    /// A proposition has sort zero. A term whose *type* is Sort 0 is
    /// itself a proposition. Its proofs inhabit that term. Stuck sorts propagate.
    #[inline]
    fn conv_prop(&mut self, ty: Id) -> R<bool> {
        if matches!(self.node(ty), Node::Sort(_)) {
            return Ok(false);
        }
        let tt = self.known(ty)?;
        let u = self.sort_of(tt)?;
        self.k.is_zero(u)
    }

    fn conv_aligned(&mut self, a: Id, b: Id, proofs: bool) -> R<bool> {
        let (f, xs) = self.parts(a);
        let (g, ys) = self.parts(b);
        if xs.len != ys.len {
            return Ok(false);
        }
        let mut projections = None;
        if f != g {
            match (self.node(f), self.node(g)) {
                (Node::Const(i, l), Node::Const(j, m)) if i == j && self.k.same_levels(l, m)? => {}
                (Node::Proj(i, u, x), Node::Proj(j, v, y)) if i == j && u == v => {
                    projections = Some((x, y));
                }
                _ => return Ok(false),
            }
        }
        if projections.is_none() && xs.len == 0 {
            return Ok(true);
        }
        let rigid = match self.node(f) {
            Node::Var(..) => true,
            Node::Const(ci, _) => {
                let view = self.k.const_view(ci)?;
                // A quotient in Prop can eliminate into Type. Erasing
                // the proof-valued major before reducing Quot.lift can
                // equate a stuck lift with one that must compute.
                if view.rec().is_some()
                    || matches!(
                        view.quot(),
                        Some(QuotientRole::Lift | QuotientRole::Induction)
                    )
                {
                    if self.core(a)? != a || self.core(b)? != b {
                        return Ok(false);
                    }
                    false
                } else {
                    view.rec().is_none() && view.quot().is_none() && view.delta().is_none()
                }
            }
            // A shared redex can hide a partially applied Quot.lift.
            // Compare exposed applications before erasing any proof arguments.
            Node::Lam(..) | Node::Let(..) | Node::Ascribed(..) | Node::Proj(..) => {
                if self.core(a)? != a || self.core(b)? != b {
                    return Ok(false);
                }
                false
            }
            _ => false,
        };
        if !proofs && rigid {
            return self.conv_span(xs, ys);
        }

        // Beta, iota, delta, projection or proof irrelevance can discard
        // arbitrarily expensive arguments. Bound the entire positive probe,
        // sharing its deadline with every nested comparison.
        let saved = self.k.bounds;
        let extra = if self.finishing {
            ARGS_BUDGET * 8
        } else {
            ARGS_BUDGET
        };
        self.k.limit_total(self.k.steps.saturating_add(extra));
        let result = (|| {
            if let Some((x, y)) = projections
                && !self.equal(x, y, Compared::Terms)?
            {
                return Ok(false);
            }
            self.conv_span(xs, ys)
        })();
        self.k.restore_bounds(saved);
        match result {
            Err(e @ (KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit)) => Err(e),
            Err(KErr::Abort) if self.k.steps > self.k.limit => Err(KErr::Abort),
            _ if self.k.exhausted()? => step_limit(),
            Err(KErr::Abort) => {
                self.uncertain = true;
                Ok(false)
            }
            Err(KErr::Unsupported) => Ok(false),
            r => r,
        }
    }

    /// The head equation and independent typing of both applications
    /// supply congruence in prefix order. Compare each differing pair
    /// directly, without rebuilding the head's dependent Pi telescope.
    /// Proof erasure here requires identical *verified* intrinsic types.
    /// General conversion checks the actual proposition types itself.
    fn conv_span(&mut self, xs: Args, ys: Args) -> R<bool> {
        if xs == ys {
            return Ok(true);
        }
        debug_assert_eq!(xs.len, ys.len);
        self.k.steps_by(u64::from(xs.len))?;
        for i in 0..xs.len {
            // Conversion can grow the edge array. Retain only immutable IDs.
            let (x, y) = (self.arg(xs, i), self.arg(ys, i));
            if x == y {
                continue;
            }
            let tx = self.info(x).ty();
            let mode = if tx == NONE || self.info(y).ty() != tx {
                Compared::Terms
            } else if matches!(self.node(tx), Node::Sort(_)) {
                Compared::Types
            } else if self.conv_prop(tx)? {
                continue;
            } else {
                Compared::NonProof
            };
            if !self.equal(x, y, mode)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn conv_eta(&mut self, lam: Id, domain: Id, other: Id) -> R<bool> {
        let ty = self.known(other)?;
        let pi = self.whnf(ty)?;
        let (Node::Pi(d, _) | Node::Fun(d, _)) = self.node(pi) else {
            return Ok(false);
        };
        if !self.equal(domain, d, Compared::Types)? {
            return Ok(false);
        }
        let x = self.fresh(domain)?;
        let body = self.inst(lam, x)?;
        let applied = self.apps(other, &[x])?;
        self.equal(body, applied, Compared::Terms)
    }

    fn conv_structure(&mut self, a: Id, b: Id) -> R<bool> {
        let ta = self.known(a)?;
        let record = self.whnf(ta)?;
        let (head, params) = self.parts(record);
        let Node::Const(ci, _) = self.node(head) else {
            return Ok(false);
        };
        let view = self.k.const_view(ci)?;
        let family = view.canon;
        let Some(ind) = view.ind() else {
            return Ok(false);
        };
        if !ind.permissions.has_eta() || ind.nidx != 0 || params.len != ind.nparams {
            return Ok(false);
        }
        let [rule] = ind.ctors.rule_slice(self.k.env)? else {
            return no();
        };
        let count = rule.num_fields;
        let tb = self.known(b)?;
        if !self.equal(record, tb, Compared::Types)? {
            return Ok(false);
        }
        if count == 0 {
            // Even two neutrals at this same field-free structure type.
            return Ok(true);
        }
        if !ind.permissions.has_projections() || self.conv_prop(record)? {
            return Ok(false);
        }
        let ctor = |this: &mut Self, t| -> R<Option<Args>> {
            let (h, args) = this.parts(t);
            if ind.nparams.checked_add(count) == Some(args.len)
                && let Node::Const(c, _) = this.node(h)
                && matches!(this.k.const_view(c)?.ctor(), Some((parent,_)) if parent == family)
            {
                return Ok(Some(args));
            }
            Ok(None)
        };
        // If both are constructors of this family then the aligned-head
        // comparison already tried the same field equations.
        let (fields, x) = match (ctor(self, a)?, ctor(self, b)?) {
            (Some(fields), None) => (fields, b),
            (None, Some(fields)) => (fields, a),
            _ => return Ok(false),
        };
        self.k.steps_by(u64::from(count))?;
        for i in 0..count {
            let value = self.arg(fields, ind.nparams + i);
            let projected = self.mk(Node::Proj(ci, i, x))?;
            if !self.equal(value, projected, Compared::Terms)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn conv_small(&mut self, lo: u32, hi: u32, mut other: Id) -> R<bool> {
        let mut x = lo as u64 | ((hi as u64) << 32);
        let Some((_, zero, succ)) = self.k.nat_ctors()? else {
            return no();
        };
        loop {
            self.k.step()?;
            let (h, args) = self.parts(other);
            match self.node(h) {
                Node::Small(a, b) if args.len == 0 => {
                    return Ok((a as u64 | ((b as u64) << 32)) == x);
                }
                Node::Const(ci, 0) if ci == zero && args.len == 0 => return Ok(x == 0),
                Node::Const(ci, 0) if ci == succ && args.len == 1 && x > 0 => {
                    x -= 1;
                    other = self.whnf(self.arg(args, 0))?;
                }
                _ => return Ok(false),
            }
        }
    }
    fn conv_literal(&mut self, e: ExprId) -> R<(bool, &'w [u8])> {
        let exprs = self.k.exprs;
        match exprs
            .get(e, self.k.b)?
            .kind(exprs, self.k.levels, self.k.b)?
        {
            ExprKind::String(bytes) => Ok((false, bytes)),
            ExprKind::Natural(bytes) => Ok((true, bytes)),
            _ => no(),
        }
    }
}
