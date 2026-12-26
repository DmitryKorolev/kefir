//! Bidirectional checking of immutable applications. A node's intrinsic type
//! can be discovered in two ways. Only a completed derivation of the original
//! term can fill `ty`. Conversion may synthesize a type under an independent
//! typing premise, but can fill only `known`.

use super::*;

#[derive(Clone, Copy)]
enum Codomain {
    Source(Scope),
    // A synthetic Pi over a lambda body. Instantiation returns the body's
    // type under substitution, never the body itself.
    Inferred(Id),
}

impl Dag<'_, '_, '_> {
    pub(super) fn declaration(&mut self, scoped: ScopedRequest<'_, '_>, formed: bool) -> R<()> {
        let request = scoped.request();
        // Eligibility requires equality at entry. Restoring a retained
        // graph or deriving a type can then append generated levels.
        debug_assert!(self.k.levels.len() >= self.k.level_end);
        debug_assert!(self.k.formation.is_none() && self.k.checked_context.is_none());
        debug_assert!(self.k.mode == Mode::Safe && request.safety == Safety::Safe);
        debug_assert!(matches!(request.kind, Kind::Theorem | Kind::Definition));
        let Some(value) = request.value else {
            return no();
        };
        self.k.steps_by(3 + request.parameters.len() as u64)?;
        // ScopedRequest proves both roots closed. The worker still has
        // to see those roots and the exact same universe parameters.
        if self.k.params != request.parameters
            || request.ty.slot() as usize >= self.k.expression_end
            || value.slot() as usize >= self.k.expression_end
        {
            return no();
        }
        // Only a literal pair of binders can share a frame.
        if let Some(tail) = self.joint(request.ty, value, 0, formed)? {
            if !formed && request.kind == Kind::Theorem && !self.k.is_zero(tail)? {
                return no();
            }
            return Ok(());
        }
        let ty = self.eval(request.ty, 0, NONE)?;
        // A formation donor in the same all-or-nothing batch has the very
        // same statement, parameter list and declaration kind. Its premise
        // includes the theorem's Prop restriction. It says nothing about RHS.
        if !formed {
            let tt = self.infer(ty)?;
            let u = self.sort_of(tt)?;
            if request.kind == Kind::Theorem && !self.k.is_zero(u)? {
                return no();
            }
        }
        let rhs = self.eval(value, 0, NONE)?;
        self.check(rhs, ty)
    }

    // Only the theorem restriction consumes this result. Under a matched
    // Pi and lambda, imax(domain, codomain) is zero exactly when the
    // codomain sort is zero. Return the terminal sort or a placeholder
    // for an already formed statement. Never memoize it as the Pi's sort.
    pub(super) fn joint(
        &mut self,
        mut t: ExprId,
        mut v: ExprId,
        mut env: u32,
        formed: bool,
    ) -> R<Option<LevelId>> {
        let mark = self.next_local;
        let mut entered = 0;
        let result = (|| {
            while let Some((dom, cod)) = self
                .k
                .exprs
                .get(t, self.k.b)?
                .pi_operands(self.k.exprs, self.k.b)?
            {
                let value = self.k.exprs.get(v, self.k.b)?;
                let Some((other, body)) = value.lambda_operands(self.k.exprs, self.k.b)? else {
                    break;
                };
                if dom != other {
                    break;
                }
                // Retain one logical frame per binder, including during
                // the final comparison. An interrupted enter owns no frame.
                self.k.enter()?;
                entered += 1;
                let d = self.eval(dom, env, NONE)?;
                if !formed {
                    let dt = self.infer(d)?;
                    self.sort_of(dt)?;
                }
                let x = self.fresh(d)?;
                env = self.push(env, x)?;
                t = cod;
                v = body;
            }
            if entered == 0 {
                return Ok(None);
            }
            let expected = self.eval(t, env, NONE)?;
            let tail = if formed {
                LevelId::ZERO
            } else {
                let wt = self.infer(expected)?;
                self.sort_of(wt)?
            };
            let value = self.eval(v, env, NONE)?;
            self.check(value, expected)?;
            Ok(Some(tail))
        })();
        self.next_local = mark;
        for _ in 0..entered {
            self.k.leave();
        }
        result
    }

    #[inline]
    pub(super) fn sort_of(&mut self, ty: Id) -> R<LevelId> {
        if let Node::Sort(level) = self.node(ty) {
            return Ok(level);
        }
        let w = self.whnf(ty)?;
        match self.node(w) {
            Node::Sort(level) => Ok(level),
            _ => no(),
        }
    }

    #[inline]
    pub(super) fn infer(&mut self, t: Id) -> R<Id> {
        self.derive::<true>(t, NONE)
    }

    #[inline]
    pub(super) fn known(&mut self, t: Id) -> R<Id> {
        self.derive::<false>(t, NONE)
    }

    /// The expected type must already be formed, either independently or
    /// as the domain of a well-typed function applied to a checked prefix.
    #[inline]
    pub(super) fn check(&mut self, t: Id, expected: Id) -> R<()> {
        if expected == NONE {
            return no();
        }
        self.derive::<true>(t, expected).map(|_| ())
    }

    // Only a successful check against an expectation can return
    // CHECKED_LAMBDA. check discards the result and Let resolves it
    // before recording its own type. Neither the expectation nor the
    // marker may serve as an intrinsic type.
    #[inline]
    fn checked_lambda_type(&mut self, t: Id) -> R<Id> {
        let Node::Lam(domain, scope) = self.node(t) else {
            return no();
        };
        let ty = self.mk(Node::Fun(domain, scope))?;
        self.info_mut(t).verify(ty);
        Ok(ty)
    }

    /// A verified lambda can postpone its intrinsic type until the
    /// next query. No expected type ever populates the type memo.
    /// The verified path ignores every known-only hit.
    #[inline(always)]
    fn derive<const VERIFY: bool>(&mut self, t: Id, expected: Id) -> R<Id> {
        debug_assert!(VERIFY || expected == NONE);
        let info = self.info(t);
        let ty = if VERIFY { info.ty() } else { info.known() };
        if ty == NONE {
            return self.derive_uncached::<VERIFY>(t, expected, info.inferred);
        }
        if VERIFY && expected != NONE && ty != expected {
            self.require_type_equal(ty, expected)?;
        }
        Ok(ty)
    }

    // Set up the recursive checker and save the local frontier only on a miss.
    #[inline(never)]
    fn derive_uncached<const VERIFY: bool>(&mut self, t: Id, expected: Id, prior: Id) -> R<Id> {
        if prior == CHECKED_LAMBDA {
            let ty = self.checked_lambda_type(t)?;
            if VERIFY && expected != NONE && ty != expected {
                self.require_type_equal(ty, expected)?;
            }
            return Ok(ty);
        }
        self.k.enter()?;
        let mark = self.next_local;
        let result = self.derive_miss::<VERIFY>(t, expected);
        self.next_local = mark;
        self.k.leave();
        let ty = result?;
        if VERIFY {
            self.info_mut(t).verify(ty);
        } else {
            self.info_mut(t).remember(ty);
        }
        Ok(ty)
    }

    #[inline]
    fn require_type_equal(&mut self, actual: Id, expected: Id) -> R<()> {
        if actual == expected || self.equal(actual, expected, Compared::Types)? {
            return Ok(());
        }
        // An earlier congruence probe ran out of speculative work.
        // Retry only the equation that would otherwise replay the declaration.
        if self.uncertain && !self.finishing {
            self.finishing = true;
            drop(std::mem::take(&mut self.misses));
            self.k.b.release(std::mem::take(&mut self.scratch_bytes))?;
            let r = self.equal(actual, expected, Compared::Types);
            self.finishing = false;
            if r? {
                return Ok(());
            }
        }
        no()
    }

    fn derive_miss<const VERIFY: bool>(&mut self, t: Id, expected: Id) -> R<Id> {
        self.k.b.observe(crate::resource::Event::Inferences, 1);
        let ty = match self.node(t) {
            Node::Var(_, domain) => domain,
            Node::Sort(level) => {
                let succ = self.k.succ(level)?;
                self.inferred_sort(succ)?
            }
            Node::Const(ci, li) => self.signature_type(ci, li)?,
            Node::Small(..) => {
                let Some((nat, _, _)) = self.k.nat_ctors()? else {
                    return no();
                };
                self.mk(Node::Const(nat, 0))?
            }
            Node::Lit(e) => self.literal_type(e)?,
            Node::App(f, args, _) => self.applied_type::<VERIFY>(f, args)?,
            Node::Pi(domain, scope) => {
                let dt = self.derive::<VERIFY>(domain, NONE)?;
                let u = self.sort_of(dt)?;
                let x = self.fresh(domain)?;
                let body = self.body(scope, x)?;
                let bt = self.derive::<VERIFY>(body, NONE)?;
                let v = self.sort_of(bt)?;
                let level = self.k.imax(u, v)?;
                self.inferred_sort(level)?
            }
            Node::Lam(domain, scope) => {
                if VERIFY {
                    let dt = self.infer(domain)?;
                    self.sort_of(dt)?;
                    if expected != NONE {
                        let (other, range) = self.function_type(expected)?;
                        self.require_type_equal(domain, other)?;
                        let x = self.fresh(domain)?;
                        let codomain = self.open_codomain(range, x)?;
                        let body = self.body(scope, x)?;
                        self.check(body, codomain)?;
                        // A comparison can be the last use. Preserve
                        // any previously established intrinsic identity.
                        return if self.info(t).inferred == NONE {
                            Ok(CHECKED_LAMBDA)
                        } else {
                            self.mk(Node::Fun(domain, scope))
                        };
                    }
                    let x = self.fresh(domain)?;
                    let body = self.body(scope, x)?;
                    self.infer(body)?;
                }
                self.mk(Node::Fun(domain, scope))?
            }
            Node::Fun(domain, _) if !VERIFY => {
                // Sort of Π x : domain, typeof(body[x]).
                let dt = self.known(domain)?;
                let u = self.sort_of(dt)?;
                let x = self.fresh(domain)?;
                let codomain = self.inst(t, x)?;
                let ct = self.known(codomain)?;
                let v = self.sort_of(ct)?;
                let level = self.k.imax(u, v)?;
                self.inferred_sort(level)?
            }
            // A synthetic function type is never an original proof term.
            Node::Fun(..) => return no(),
            Node::Ascribed(annotation, x) => {
                // No value constructed under a known-only premise may
                // authorize an unchecked argument in a source occurrence.
                if VERIFY {
                    let dt = self.infer(annotation)?;
                    self.sort_of(dt)?;
                    self.check(x, annotation)?;
                }
                annotation
            }
            Node::Let(annotation, scope) => {
                if VERIFY {
                    let value = self.slot(scope.env, 0)?;
                    let dt = self.infer(annotation)?;
                    self.sort_of(dt)?;
                    self.check(value, annotation)?;
                }
                // The annotation and RHS remain mandatory even if the body
                // does not read the binding. Use the substituted term only
                // after they pass, or under known's independent premise.
                // The declared type can be convertible but distinct from
                // the RHS type. Keep it for inference. Reduction can
                // expose the original value without changing that fact.
                let value = self.slot(scope.env, 0)?;
                let env = if self.info(value).known() == annotation {
                    scope.env
                } else {
                    let x = self.mk(Node::Ascribed(annotation, value))?;
                    self.push(self.outer(scope.env), x)?
                };
                let body = self.eval(scope.body, env, scope.li)?;
                let ty = self.derive::<VERIFY>(body, expected)?;
                return if ty == CHECKED_LAMBDA {
                    self.checked_lambda_type(body)
                } else {
                    Ok(ty)
                };
            }
            Node::Proj(sci, index, x) => self.projected_type::<VERIFY>(sci, index, x)?,
        };
        if VERIFY && expected != NONE && expected != ty {
            self.require_type_equal(ty, expected)?;
        }
        Ok(ty)
    }

    fn inferred_sort(&mut self, level: LevelId) -> R<Id> {
        let level = self.k.canon_level(level)?;
        self.mk(Node::Sort(level))
    }

    fn signature_type(&mut self, ci: u32, li: u32) -> R<Id> {
        // Caller carries the same approved constant and instance as eval.
        // Rebinding constructor universes must preserve their full arity.
        if li == NONE || li as usize >= self.k.linsts.len() {
            return no();
        }
        let arity = self.k.li_levels(li).len();
        let info = self.k.const_view(ci)?;
        if info.params.len() != arity {
            return no();
        }
        let Some(ty) = info.ty else { return no() };
        let substitution = self.signature_substitution(li)?;
        self.eval(ty, 0, substitution)
    }

    // Keep the constant's full arguments. Only its formed signature
    // can use typed identity (zero), never original syntax (NONE).
    // As in eval_template, duplicate handles and raw imax rebuilding
    // forbid this shortcut even when the parameter names agree.
    #[inline]
    fn signature_substitution(&mut self, li: u32) -> R<u32> {
        if li == 0 || self.k.levels.has_raw_imax_rebuild() {
            return Ok(li);
        }
        let inst = self.k.linsts[li as usize];
        let formals: &[NameId] = match &inst.owner {
            InstanceOwner::Singleton(name) => std::slice::from_ref(name),
            InstanceOwner::Pair(names) => names,
            _ => return Ok(li),
        };
        if self.k.identity_arguments(formals, li)? {
            Ok(0)
        } else {
            Ok(li)
        }
    }

    fn literal_type(&mut self, e: ExprId) -> R<Id> {
        let row = self.k.exprs.get(e, self.k.b)?;
        match row.kind(self.k.exprs, self.k.levels, self.k.b)? {
            ExprKind::Natural(_) => {
                let Some((nat, _, _)) = self.k.nat_ctors()? else {
                    return no();
                };
                self.mk(Node::Const(nat, 0))
            }
            ExprKind::String(_) => {
                let Some(ty) = self.k.env.string_type(
                    self.k.before,
                    self.k.formation,
                    self.k.expression_end,
                    self.k.exprs,
                    self.k.levels,
                    self.k.b,
                )?
                else {
                    return no();
                };
                self.eval(ty, 0, 0)
            }
            _ => no(),
        }
    }

    #[inline]
    fn function_type(&mut self, ty: Id) -> R<(Id, Codomain)> {
        let binder = match self.node(ty) {
            Node::Pi(..) | Node::Fun(..) => ty,
            _ => self.whnf(ty)?,
        };
        match self.node(binder) {
            Node::Pi(d, scope) => Ok((d, Codomain::Source(scope))),
            Node::Fun(d, _) => Ok((d, Codomain::Inferred(binder))),
            _ => no(),
        }
    }

    #[inline]
    fn open_codomain(&mut self, range: Codomain, arg: Id) -> R<Id> {
        match range {
            Codomain::Source(scope) => self.body(scope, arg),
            Codomain::Inferred(binder) => self.inst(binder, arg),
        }
    }

    fn applied_type<const VERIFY: bool>(&mut self, head: Id, args: Args) -> R<Id> {
        self.k.steps_by(1 + u64::from(args.len))?;
        let mut ty = self.derive::<VERIFY>(head, NONE)?;
        if VERIFY {
            let out = self.signature_plan(ty, args)?;
            if let Some(result) = out {
                return Ok(result);
            }
        } else if let Some(result) = self.signature_result(ty, args)? {
            return Ok(result);
        }
        let mut pending = None;
        for i in 0..args.len {
            let (domain, range) = match pending.take() {
                Some(pi) => pi,
                None => self.function_type(ty)?,
            };
            let arg = self.arg(args, i);
            if VERIFY {
                self.check(arg, domain)?;
            }
            // Carry the next literal Pi through the loop without allocating
            // its intermediate node. A synthetic Fun instead computes the
            // intrinsic type of the body and cannot take this shortcut.
            if i + 1 < args.len
                && let Codomain::Source(s) = range
            {
                let row = self.k.exprs.get(s.body, self.k.b)?;
                if let Some((dom, body)) = row.pi_operands(self.k.exprs, self.k.b)? {
                    let env = if !row.has_loose_bvars() {
                        0
                    } else {
                        self.extend_for_body(s.env, arg, row)?
                    };
                    let domain = if VERIFY {
                        self.eval(dom, env, s.li)?
                    } else {
                        NONE
                    };
                    pending = Some((
                        domain,
                        Codomain::Source(Scope {
                            body,
                            env,
                            li: s.li,
                        }),
                    ));
                    continue;
                }
            }
            ty = self.open_codomain(range, arg)?;
        }
        debug_assert!(pending.is_none());
        Ok(ty)
    }

    fn projected_type<const VERIFY: bool>(&mut self, sci: u32, index: u32, x: Id) -> R<Id> {
        let xt = self.derive::<VERIFY>(x, NONE)?;
        let record = self.whnf(xt)?;
        let (head, args) = self.parts(record);
        let Node::Const(ci, li) = self.node(head) else {
            return no();
        };
        if ci != sci {
            return no();
        }
        let Some(ind) = self.k.const_view(ci)?.ind() else {
            return no();
        };
        if !ind.permissions.has_projections() || ind.nidx != 0 || args.len != ind.nparams {
            return no();
        }
        let [rule] = ind.ctors.rule_slice(self.k.env)? else {
            return no();
        };
        if index >= rule.num_fields {
            return no();
        }
        let ctor = rule.constructor;
        self.k
            .steps_by(1 + u64::from(args.len) + u64::from(index))?;
        let from_prop = VERIFY && self.known_prop_sort(record)?;
        let cci = self.k.const_info(ctor)?;
        let cli = self.k.rebind_instance(cci, li)?;
        let mut ty = self.signature_type(cci, cli)?;
        for i in 0..args.len {
            let (_, range) = self.function_type(ty)?;
            ty = self.open_codomain(range, self.arg(args, i))?;
        }
        for j in 0..=index {
            let (domain, range) = self.function_type(ty)?;
            // Require every preceding projection we instantiate, and the
            // requested one, to be a proof when eliminating from Prop.
            if from_prop && !self.known_prop_sort(domain)? {
                return no();
            }
            if j == index {
                return Ok(domain);
            }
            let field = self.mk(Node::Proj(sci, j, x))?;
            ty = self.open_codomain(range, field)?;
        }
        no()
    }

    fn known_prop_sort(&mut self, ty: Id) -> R<bool> {
        let tt = self.known(ty)?;
        let level = self.sort_of(tt)?;
        self.k.is_zero(level)
    }
}
