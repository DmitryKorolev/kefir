//! Head reduction of immutable, unreduced syntax. Memo fields are never used
//! for type authorization. Successful steps keep every application's raw form.
use super::*;

impl Args {
    #[inline]
    pub(super) fn after(self, n: u32) -> Self {
        debug_assert!(n <= self.len);
        Self {
            start: self.start + n,
            len: self.len - n,
        }
    }
    #[inline]
    pub(super) fn take(self, n: u32) -> Self {
        debug_assert!(n <= self.len);
        Self {
            start: self.start,
            len: n,
        }
    }
}

impl Dag<'_, '_, '_> {
    #[inline]
    pub(super) fn whnf(&mut self, t: Id) -> R<Id> {
        let v = self.info(t).normal();
        if v != NONE {
            return Ok(v);
        }
        self.k.enter()?;
        let r = (|| -> R<Id> {
            let mut cur = t;
            loop {
                let v = self.info(cur).normal();
                if v != NONE {
                    return Ok(v);
                }
                let h = self.core(cur)?;
                let Some(next) = self.delta(h)? else {
                    return Ok(h);
                };
                self.k.step()?;
                if next == cur {
                    return no();
                }
                cur = next;
            }
        })();
        self.k.leave();
        let result = r?;
        self.info_mut(t).whnf = result;
        Ok(result)
    }
    pub(super) fn delta(&mut self, t: Id) -> R<Option<Id>> {
        let old = self.info(t).delta();
        if old != NONE {
            return Ok(Some(old));
        }
        let (h, args) = self.parts(t);
        let Node::Const(ci, li) = self.node(h) else {
            return Ok(None);
        };
        let info = self.k.const_view(ci)?;
        if info.delta().is_none() {
            return Ok(None);
        }
        let Some(body) = info.value() else {
            return Ok(None);
        };
        self.k.step()?;
        // A definition has been independently formed. Expose its
        // literal beta prefix directly, preserving ordered operands.
        let result = if args.len != 0
            && let Some((_, inner)) = self
                .k
                .exprs
                .get(body, self.k.b)?
                .lambda_operands(self.k.exprs, self.k.b)?
        {
            self.k.enter()?;
            let x = self.named_beta(
                h,
                Scope {
                    body: inner,
                    env: 0,
                    li,
                },
                args,
            );
            self.k.leave();
            x?
        } else {
            let value = self.eval(body, 0, li)?;
            self.apps_from(value, args)?
        };
        if result == t {
            return no();
        }
        if self.info(t).reduction == t {
            self.info_mut(t).reduction = TYPED_BIT | result;
        }
        Ok(Some(result))
    }
    #[inline]
    pub(super) fn core(&mut self, t: Id) -> R<Id> {
        let saved = self.info(t).core(t);
        if saved != NONE {
            return Ok(saved);
        }
        self.head_loop(t)
    }
    #[inline(never)]
    fn head_loop(&mut self, t: Id) -> R<Id> {
        self.k.enter()?;
        let r = (|| -> R<Id> {
            let mut cur = t;
            loop {
                let (h, args) = self.parts(cur);
                let next = match self.node(h) {
                    Node::Ascribed(_, x) => self.apps_from(x, args)?,
                    Node::Let(_, s) => {
                        let b = self.eval(s.body, s.env, s.li)?;
                        self.apps_from(b, args)?
                    }
                    Node::Lam(_, s) if args.len != 0 => self.beta(s, args)?,
                    Node::Proj(sci, i, x) => {
                        if let Some(field) = self.select_literal_field(sci, i, x)? {
                            self.apps_from(field, args)?
                        } else {
                            let w = self.whnf(x)?;
                            let (ctor, fields) = self.parts(w);
                            let Node::Const(c, _) = self.node(ctor) else {
                                return Ok(cur);
                            };
                            let Some((family, _)) = self.k.const_view(c)?.ctor() else {
                                return Ok(cur);
                            };
                            let ty = self.k.const_view(sci)?;
                            if ty.canon != family {
                                return Ok(cur);
                            }
                            let Some(ind) = ty.ind() else { return no() };
                            let field = ind.nparams.checked_add(i).ok_or(ResourceError::Counter)?;
                            if field >= fields.len {
                                return no();
                            }
                            self.apps_from(self.arg(fields, field), args)?
                        }
                    }
                    Node::Const(ci, li) if args.len != 0 => {
                        let Some(x) = self.eliminate(ci, li, args)? else {
                            return Ok(cur);
                        };
                        x
                    }
                    _ => return Ok(cur),
                };
                self.k.step()?;
                if next == cur {
                    return no();
                }
                let v = self.info(next).core(next);
                if v != NONE {
                    return Ok(v);
                }
                cur = next;
            }
        })();
        self.k.leave();
        let result = r?;
        self.info_mut(t).reduction = result;
        Ok(result)
    }
    // The caller supplies the typing premise. The definition's body
    // has been checked independently. Never mark the original argument
    // or any of its fields verified from a successful selection.
    #[inline(never)]
    fn select_literal_field(&mut self, family: u32, index: u32, record: Id) -> R<Option<Id>> {
        if self.info(record).normal() != NONE {
            return Ok(None);
        }
        let (head, args) = self.parts(record);
        let Node::Const(ci, li) = self.node(head) else {
            return Ok(None);
        };
        if args.len as usize > MAX_ARITY {
            return Ok(None);
        }
        let def = self.k.const_view(ci)?;
        let Some(mut body) = def.value().filter(|_| def.delta().is_some()) else {
            return Ok(None);
        };
        let target = self.k.const_view(family)?;
        let canon = target.canon;
        let Some(ind) = target.ind() else {
            return Ok(None);
        };
        if ind.nidx != 0 || !ind.permissions.has_projections() {
            return Ok(None);
        }
        let [rule] = ind.ctors.rule_slice(self.k.env)? else {
            return Ok(None);
        };
        let Some(count) = ind.nparams.checked_add(rule.num_fields) else {
            return Ok(None);
        };
        if index >= rule.num_fields || count as usize > MAX_ARITY {
            return Ok(None);
        }
        let ctor = rule.constructor;
        let wanted = ind.nparams + index;
        self.k
            .steps_by(1 + u64::from(args.len) + u64::from(count))?;
        for _ in 0..args.len {
            let row = self.k.exprs.get(body, self.k.b)?;
            let Some((_, inner)) = row.lambda_operands(self.k.exprs, self.k.b)? else {
                return Ok(None);
            };
            body = inner;
        }
        let mut selected = None;
        for position in (0..count).rev() {
            let Some((f, x)) = self
                .k
                .exprs
                .get(body, self.k.b)?
                .application_operands(self.k.b)
            else {
                return Ok(None);
            };
            if position == wanted {
                selected = Some(x);
            }
            body = f;
        }
        let ExprKind::Constant(name, us) =
            self.k
                .exprs
                .get(body, self.k.b)?
                .kind(self.k.exprs, self.k.levels, self.k.b)?
        else {
            return Ok(None);
        };
        let (actual, inst) = self.k.inference_instance(name, us, li, false)?;
        if inst == NONE
            || actual != self.k.const_info(ctor)?
            || !matches!(self.k.const_view(actual)?.ctor(), Some((c,_)) if c==canon)
        {
            return Ok(None);
        }
        let Some(field) = selected else {
            return Ok(None);
        };
        let mut env = 0;
        for j in 0..args.len {
            env = self.push(env, self.arg(args, j))?;
        }
        self.k.enter()?;
        let value = self.eval(field, env, li);
        self.k.leave();
        value.map(Some)
    }

    // Applied lambdas already have well-typed inputs. Evaluate the
    // substituted body once at the end of a syntactic lambda sequence.
    pub(super) fn beta(&mut self, s: Scope, args: Args) -> R<Id> {
        debug_assert_ne!(args.len, 0);
        let (value, used) =
            self.apply_binders(s, args.len as usize, |d, i| d.arg(args, i as u32))?;
        self.apps_from(value, args.after(used as u32))
    }
    // The result is the same flat application as four consecutive
    // appends. No intermediate prefix is checked, reduced or returned.
    // Copy only bounded operands before apps can grow the edge store.
    fn assemble(
        &mut self,
        f: Id,
        first: Args,
        second: Args,
        extra: Option<Id>,
        last: Args,
    ) -> R<Id> {
        let n = u64::from(first.len)
            + u64::from(second.len)
            + u64::from(extra.is_some())
            + u64::from(last.len);
        if n <= MAX_ARITY as u64 {
            if n == u64::from(first.len) {
                return self.apps_from(f, first);
            }
            if n == u64::from(second.len) {
                return self.apps_from(f, second);
            }
            if n == u64::from(last.len) {
                return self.apps_from(f, last);
            }
            let mut ids = [NONE; MAX_ARITY];
            let mut end = 0;
            for part in [
                self.slice(first),
                self.slice(second),
                extra.as_slice(),
                self.slice(last),
            ] {
                ids[end..end + part.len()].copy_from_slice(part);
                end += part.len();
            }
            return self.apps(f, &ids[..end]);
        }
        let f = self.apps_from(f, first)?;
        let f = self.apps_from(f, second)?;
        let f = self.apps(f, extra.as_slice())?;
        self.apps_from(f, last)
    }

    // Only validated constructor matches or the two quotient eliminators
    // may reduce here. All other cases remain stuck, including a neutral
    // major of a K-like family (which may require a separate typed proof).
    fn eliminate(&mut self, ci: u32, li: u32, args: Args) -> R<Option<Id>> {
        if li == 0
            && args.len == 2
            && let Some(x) = self.nat_binary(ci, args)?
        {
            return Ok(Some(x));
        }
        let view = self.k.const_view(ci)?;
        match (view.rec(), view.quot()) {
            (Some(rec), _) => {
                let at = rec
                    .common
                    .checked_add(rec.nidx)
                    .ok_or(ResourceError::Counter)?;
                if at >= args.len {
                    return Ok(None);
                }
                let renovation = matches!(
                    self.k.levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                );
                if renovation && rec.rules.is_empty() {
                    return Ok(None);
                }
                let original = self.arg(args, at);
                let major = if renovation && !rec.data_major {
                    // Never unfold a possible proof, even through a cached head.
                    // A K witness needs every index. Without one a proof recursor
                    // may remain neutral while conversion tries the other side.
                    if rec.k {
                        if let Some(witness) = self.typed_major(original, rec)? {
                            witness
                        } else if self.proof_major(original)? {
                            // A retained neutral head may cost a later retry a
                            // reduction. It never proves mismatch or supplies
                            // a constructor. Failed conversion still replays.
                            return Ok(None);
                        } else {
                            return no();
                        }
                    } else {
                        if !rec.eta || !self.proof_major(original)? {
                            return no();
                        }
                        let Some(witness) = self.typed_major(original, rec)? else {
                            return no();
                        };
                        witness
                    }
                } else {
                    self.recursor_major(original, rec, renovation)?
                };
                if let Node::Small(a, b) = self.node(major) {
                    let Some((nat, z, s)) = self.k.nat_ctors()? else {
                        return no();
                    };
                    if self.k.const_view(nat)?.canon != rec.family
                        || rec.nidx != 0
                        || rec.cparams != 0
                    {
                        return no();
                    }
                    let x = a as u64 | ((b as u64) << 32);
                    let ctor = self.k.const_view(if x == 0 { z } else { s })?.canon;
                    for &rule in rec.rules.rule_slice(self.k.env)? {
                        self.k.step()?;
                        if self.k.canon(rule.constructor)? != ctor {
                            continue;
                        }
                        // Main stores checked equations rather than precomputed
                        // minor slots. Apply the validated RHS to its prefix and
                        // constructor fields, preserving the fork's unary bound.
                        if x >= u64::BITS as u64 || rule.num_fields != u32::from(x != 0) {
                            return no();
                        }
                        let rhs = self.eval(rule.rhs, 0, li)?;
                        let pred = if x == 0 {
                            None
                        } else {
                            Some(self.small(x - 1)?)
                        };
                        return self
                            .assemble(
                                rhs,
                                args.take(rec.common),
                                Args::default(),
                                pred,
                                args.after(at + 1),
                            )
                            .map(Some);
                    }
                    return no();
                }
                let (ctor, xs) = self.parts(major);
                let Node::Const(c, _) = self.node(ctor) else {
                    return Ok(None);
                };
                let c = self.k.const_view(c)?;
                if !matches!(c.ctor(),Some((family,_))if family==rec.family) {
                    return Ok(None);
                }
                let cc = c.canon;
                for &rule in rec.rules.rule_slice(self.k.env)? {
                    self.k.step()?;
                    if self.k.canon(rule.constructor)? != cc {
                        continue;
                    }
                    if !matches!(xs.len.checked_sub(rec.cparams),Some(f) if f==rule.num_fields) {
                        return Ok(None);
                    }
                    // A validated plan denotes exactly the common prefix's
                    // minor applied to the fields and at most one self IH.
                    // Keep the child's recursive call neutral, including its
                    // original universes, and pass trailing arguments last.
                    if let Some(plan) = rule.inputs
                        && plan.minor.get() < rec.common
                        && plan
                            .self_field
                            .is_none_or(|f| rec.nidx == 0 && f.get() <= rule.num_fields)
                    {
                        let minor = self.arg(args, plan.minor.get());
                        let fields = xs.after(rec.cparams);
                        let ih = if let Some(field) = plan.self_field {
                            let child = self.arg(fields, field.get() - 1);
                            let head = self.mk(Node::Const(ci, li))?;
                            Some(self.assemble(
                                head,
                                args.take(rec.common),
                                Args::default(),
                                Some(child),
                                Args::default(),
                            )?)
                        } else {
                            None
                        };
                        return self
                            .assemble(minor, fields, Args::default(), ih, args.after(at + 1))
                            .map(Some);
                    }
                    let rhs = self.eval(rule.rhs, 0, li)?;
                    return self
                        .assemble(
                            rhs,
                            args.take(rec.common),
                            xs.after(rec.cparams),
                            None,
                            args.after(at + 1),
                        )
                        .map(Some);
                }
                Ok(None)
            }
            (_, Some(role)) => {
                let at = match role {
                    QuotientRole::Lift => 5,
                    QuotientRole::Induction => 4,
                    _ => return Ok(None),
                };
                if at >= args.len {
                    return Ok(None);
                }
                let w = self.whnf(self.arg(args, at))?;
                let (m, xs) = self.parts(w);
                let Node::Const(c, _) = self.node(m) else {
                    return Ok(None);
                };
                if xs.len != 3 || self.k.const_view(c)?.quot() != Some(QuotientRole::Constructor) {
                    return Ok(None);
                }
                self.assemble(
                    self.arg(args, 3),
                    Args::default(),
                    Args::default(),
                    Some(self.arg(xs, 2)),
                    args.after(at + 1),
                )
                .map(Some)
            }
            _ => Ok(None),
        }
    }
}

impl Dag<'_, '_, '_> {
    /// The caller is reducing an independently typed recursor application.
    /// A synthesized constructor witnesses this iota step only. In particular,
    /// never install it as the major's head, which could make a projection
    /// of that same major reduce to itself.
    fn recursor_major(&mut self, original: Id, rec: Rec, renovation: bool) -> R<Id> {
        // Try to avoid forcing a possibly enormous proof or record. A
        // completed constructor on this very major is cheapest of all.
        if rec.k || rec.eta {
            let info = self.info(original);
            for t in [original, info.normal(), info.core(original)] {
                if t != NONE && self.major_constructor(t, rec.family)? {
                    return Ok(t);
                }
            }
            if let Some(c) = self.typed_major(original, rec)? {
                return Ok(c);
            }
        }
        let major = self.whnf(original)?;
        if (major == original && (rec.k || rec.eta)) || self.major_constructor(major, rec.family)? {
            return Ok(major);
        }
        // Under 3.2 a restored helper needs its own eta permission.
        if renovation && !rec.k && !rec.eta {
            return Ok(major);
        }
        // Restored recursor helpers can target an earlier family. As in the
        // ordinary evaluator, the exposed family decides eta after reduction.
        if !rec.k
            && !rec.eta
            && let Some(&ci) = self.k.const_by_canon.get(&rec.family)
            && !self
                .k
                .const_view(ci)?
                .ind()
                .is_some_and(|ind| ind.permissions.has_eta())
        {
            return Ok(major);
        }
        Ok(self.typed_major(major, rec)?.unwrap_or(major))
    }

    #[inline]
    fn major_constructor(&mut self, major: Id, family: u32) -> R<bool> {
        let (h, _) = self.parts(major);
        let Node::Const(ci, _) = self.node(h) else {
            return Ok(false);
        };
        Ok(matches!(self.k.const_view(ci)?.ctor(), Some((parent, _)) if parent == family))
    }

    fn proof_major(&mut self, major: Id) -> R<bool> {
        // Check the slot before calling known. Inferring a cold projection
        // here would walk its parents and populate the slot we need to test.
        let ty = if matches!(self.node(major), Node::Proj(..)) {
            let cached = self.info(major).known();
            if cached == NONE {
                return Ok(false);
            }
            cached
        } else {
            self.known(major)?
        };
        let sort = self.known(ty)?;
        let u = self.sort_of(sort)?;
        self.k.is_zero(u)
    }

    fn typed_major(&mut self, major: Id, rec: Rec) -> R<Option<Id>> {
        let (h, _) = self.parts(major);
        if !rec.k
            && !matches!(self.node(h), Node::Var(..) | Node::Const(..))
            && !(h == major
                && matches!(self.node(h), Node::Proj(..))
                && self.info(h).known() != NONE
                && !rec.data_major
                && matches!(
                    self.k.levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                ))
        {
            return Ok(None);
        }
        self.k.enter()?;
        let result = (|| {
            let mt = self.known(major)?;
            let ty = self.whnf(mt)?;
            let (head, args) = self.parts(ty);
            let Node::Const(ci, li) = self.node(head) else {
                return Ok(None);
            };
            let view = self.k.const_view(ci)?;
            if view.canon != rec.family {
                return Ok(None);
            }
            let Some(ind) = view.ind() else {
                return Ok(None);
            };
            if ind.nparams.checked_add(ind.nidx) != Some(args.len) || rec.cparams != ind.nparams {
                return Ok(None);
            }
            let rule = if rec.k {
                let [rule] = rec.rules.rule_slice(self.k.env)? else {
                    return Ok(None);
                };
                if rule.num_fields != 0 {
                    return Ok(None);
                }
                *rule
            } else {
                if !ind.permissions.has_eta() || !ind.permissions.has_projections() || ind.nidx != 0
                {
                    return Ok(None);
                }
                let [rule] = ind.ctors.rule_slice(self.k.env)? else {
                    return Ok(None);
                };
                *rule
            };

            // Rebind the actual family universes to the constructor. Only
            // the family parameters, never its indices, are constructor inputs.
            let cci = self.k.const_info(rule.constructor)?;
            if !matches!(self.k.const_view(cci)?.ctor(), Some((parent,_)) if parent == rec.family) {
                return Ok(None);
            }
            let cli = self.k.rebind_instance(cci, li)?;
            let ctor = self.mk(Node::Const(cci, cli))?;
            let prefix = self.apps_from(ctor, args.take(ind.nparams))?;
            let telescope = self.known(prefix)?;
            if rec.k {
                // A field-free constructor may land at different indices.
                // For Eq a b, refl a works only after proving b convertible to a.
                return Ok(self
                    .equal(telescope, ty, Compared::Types)?
                    .then_some(prefix));
            }

            let sort = self.known(ty)?;
            let level = self.sort_of(sort)?;
            let prop = self.k.is_zero(level)?;
            if rule.num_fields == 0 {
                return Ok(Some(prefix));
            }
            self.eta_major(major, ci, prefix, telescope, rule.num_fields, prop)
        })();
        self.k.leave();
        result
    }

    fn eta_major(
        &mut self,
        major: Id,
        family: u32,
        prefix: Id,
        mut ty: Id,
        count: u32,
        prop: bool,
    ) -> R<Option<Id>> {
        self.k.steps_by(u64::from(count))?;
        let mut fields = self.k.scratch.pop().unwrap_or_default();
        fields.clear();
        let result = (|| {
            self.k.scratch_room(&mut fields, count as usize)?;
            for i in 0..count {
                let pi = match self.node(ty) {
                    Node::Pi(..) | Node::Fun(..) => ty,
                    _ => self.whnf(ty)?,
                };
                let (Node::Pi(domain, _) | Node::Fun(domain, _)) = self.node(pi) else {
                    return Ok(None);
                };
                // Every preceding field has already passed this premise.
                // Check before projecting anything from a proposition.
                if prop {
                    let sort = self.known(domain)?;
                    let level = self.sort_of(sort)?;
                    if !self.k.is_zero(level)? {
                        return Ok(None);
                    }
                }
                let p = self.mk(Node::Proj(family, i, major))?;
                // The instantiated field telescope justifies known-only
                // inference. Original projections must still pass verification.
                let info = self.info_mut(p);
                info.remember(domain);
                fields.push(p);
                if i + 1 < count {
                    ty = self.inst(pi, p)?;
                }
            }
            self.apps(prefix, &fields).map(Some)
        })();
        self.k.scratch_finish(result, [fields])
    }
}

impl Dag<'_, '_, '_> {
    pub(super) fn small(&mut self, x: u64) -> R<Id> {
        self.mk(Node::Small(x as u32, (x >> 32) as u32))
    }
}
impl Dag<'_, '_, '_> {
    fn small_operand(&mut self, x: Id) -> R<Option<u64>> {
        let Some((_, z, s)) = self.k.nat_ctors()? else {
            return Ok(None);
        };
        if let Node::Small(lo, hi) = self.node(x) {
            self.k.step()?;
            return Ok(Some(u64::from(lo) | (u64::from(hi) << 32)));
        }
        let mut v = x;
        let mut n = 0u64;
        loop {
            self.k.step()?;
            let w = self.whnf(v)?;
            let (h, args) = self.parts(w);
            match self.node(h) {
                Node::Small(a, b) if args.len == 0 => {
                    return Ok(n.checked_add(a as u64 | ((b as u64) << 32)));
                }
                Node::Const(ci, 0) if ci == z && args.len == 0 => return Ok(Some(n)),
                Node::Const(ci, 0) if ci == s && args.len == 1 => {
                    v = self.arg(args, 0);
                    n = n.checked_add(1).ok_or(ResourceError::Counter)?;
                }
                _ => return Ok(None),
            }
        }
    }
    fn nat_binary(&mut self, ci: u32, args: Args) -> R<Option<Id>> {
        let op = self.k.natop(ci)?;
        let pred = if op.is_none() {
            self.k.natpred(ci)?
        } else {
            None
        };
        if op.is_none() && pred.is_none() {
            return Ok(None);
        }
        let b = self.arg(args, 1);
        if matches!(self.node(b), Node::Var(..)) {
            return Ok(None);
        }
        let a = self.arg(args, 0);
        let Some(x) = self.small_operand(a)? else {
            return Ok(None);
        };
        let y = if a == b {
            x
        } else if let Some(y) = self.small_operand(b)? {
            y
        } else {
            return Ok(None);
        };
        if let Some(op) = op {
            if op == crate::check::natural::Operation::Gcd {
                self.k.steps_by(129)?
            }
            let Some(result) = nat_small(op, &NatLit::Small(x), &NatLit::Small(y)) else {
                return no();
            };
            self.small(result).map(Some)
        } else {
            let v = if pred == Some(true) { x == y } else { x <= y };
            let Some(name) = self.k.env.natural_predicate_constructor(v) else {
                return no();
            };
            let ci = self.k.const_info(name)?;
            self.mk(Node::Const(ci, 0)).map(Some)
        }
    }
}
