//! Constant lookup and recognition of checked natural operations.

use super::*;

// The staged environment already contains new signature slots. A checked
// context may read a confirmed original only from the committed prefix,
// never while bootstrapping the quotient package itself.
fn descriptor_scope(staged: bool, context: bool, slot: Option<u32>, committed: usize) -> bool {
    match (staged, context) {
        (false, false) => true,
        (true, true) => slot.is_some_and(|s| (s as usize) < committed),
        _ => false,
    }
}

impl<'e, 'w> Kernel<'e, 'w> {
    /// The name selects a supplier. Only its committed issuer bit, original
    /// source, matching parameters and full lexical comparison authorize reuse.
    pub(super) fn checked_equation_body(&mut self, theorem: NameId) -> R<Option<(ExprId, ExprId)>> {
        let Some(parent) = self.names.prefix_with_string(theorem, "eq_1", self.b)? else {
            return Ok(None);
        };
        let Some(sig) = self.env.lookup(parent, self.before, self.names, self.b)? else {
            return Ok(None);
        };
        let (Some(slot), Some(root)) = (sig.slot, sig.value) else {
            return Ok(None);
        };
        if sig.kind != StoredKind::Ordinary(Kind::Definition)
            || !self.env.entries[slot as usize].checked_original_judgment()
            || sig.parameters.len() != self.params.len()
        {
            return Ok(None);
        }
        self.b.charge_work(self.params.len() as u64)?;
        if sig.parameters != self.params {
            return Ok(None);
        }
        let mut id = root;
        for depth in 0..=source_judgments::DEPTH {
            let node = self.exprs.get(id, self.b)?;
            if node.is_application() {
                if sig.safety == Safety::Safe
                    && !self.levels.has_raw_imax_rebuild()
                    && let TypeSource::Original(ty) = sig.ty
                {
                    self.equation_carrier = self.original_pi_carrier(ty, depth)?;
                }
                return Ok(Some((root, id)));
            }
            let ExprKind::Lambda(_, _, body, _) = node.kind(self.exprs, self.levels, self.b)?
            else {
                break;
            };
            id = body;
        }
        Ok(None)
    }

    // Inversion of the producer's completed original Pi formation establishes
    // a type at the terminal expression under these exact syntactic domains.
    // The consumer still has to reconstruct that full context on a hit.
    fn original_pi_carrier(&mut self, ty: ExprId, depth: usize) -> R<Option<(ExprId, ExprId)>> {
        let mut id = ty;
        self.b.charge_work(1 + depth as u64)?;
        for _ in 0..depth {
            let n = self.exprs.get(id, self.b)?;
            let ExprKind::Pi(_, _, body, _) = n.kind(self.exprs, self.levels, self.b)? else {
                return Ok(None);
            };
            id = body;
        }
        let n = self.exprs.get(id, self.b)?;
        Ok((n.is_application() && n.loose_range() != 0 && !n.has_free()).then_some((ty, id)))
    }

    /// Some means the direct constant has this exact original type and ordered
    /// identity arguments. The payload says whether its checked source can
    /// discharge formation. Every theorem still checks its current proof body.
    pub(super) fn checked_alias_source(&mut self, request: &Request<'_>) -> R<Option<bool>> {
        let Some(body) = request.value else {
            return Ok(None);
        };
        if !matches!(request.kind, Kind::Definition | Kind::Theorem)
            || body.slot() as usize >= self.expression_end
            || request.ty.slot() as usize >= self.expression_end
        {
            return Ok(None);
        }
        let node = self.exprs.get(body, self.b)?;
        let ExprKind::Constant(name, arguments) = node.kind(self.exprs, self.levels, self.b)?
        else {
            return Ok(None);
        };
        let site = ConstantUse {
            name,
            arguments,
            parameters: self.params,
            before: self.before,
            formation: None,
            mode: self.mode,
            expression_end: self.expression_end,
            level_end: self.level_end,
        };
        let signature = match self.env.check_use(&site, self.levels, self.names, self.b) {
            Ok(s) => s,
            Err(UseError::Resource(e)) => return Err(e.into()),
            Err(_) => return Ok(None),
        };
        let Some(slot) = signature.slot else {
            return Ok(None);
        };
        if signature.kind != StoredKind::Ordinary(request.kind)
            || signature.ty != TypeSource::Original(request.ty)
            || signature.parameters.len() != self.params.len()
        {
            return Ok(None);
        }
        // check_use proved arity. Prepay the extra identity comparisons once.
        self.b.charge_work(arguments.len() as u64)?;
        for ((&level, &formal), &caller) in
            arguments.iter().zip(signature.parameters).zip(self.params)
        {
            if formal != caller
                || level.slot() as usize >= self.level_end
                || !matches!(self.levels.get(level, self.b)?.kind(), LevelKind::Param(n) if n == formal)
            {
                return Ok(None);
            }
        }
        Ok(Some(
            request.kind == Kind::Definition
                || self.env.entries[slot as usize].checked_original_judgment(),
        ))
    }

    /// The matcher proved that the alias and its supplier share the original
    /// statement and ordered formals. Every effective formal must preserve its
    /// sole decoded handle, so substitution preserves even compound levels in
    /// this statement. The memo key remains the real constant and instance.
    pub(super) fn seed_alias_type(&mut self, body: ExprId, expected: u32) -> R<()> {
        if self.params.is_empty() || self.levels.has_raw_imax_rebuild() {
            return Ok(());
        }
        let value = self.eval(body, 0, 0)?;
        let Val::Const {
            ci, li, spine: 0, ..
        } = self.vals[value as usize]
        else {
            return Ok(());
        };
        if li == 0 || self.const_type.contains_key(&(ci, li)) {
            return Ok(());
        }
        let params = self.const_view(ci)?.params;
        if params.len() != self.li_levels(li).len() {
            return Err(ResourceError::Invariant.into());
        }
        if !self.identity_arguments(params, li)? {
            return Ok(());
        }
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.const_type,
            (ci, li),
            expected,
        )?;
        Ok(())
    }

    // Validated signatures have distinct formal names. Both callers have
    // checked arity before comparing the ordered actuals.
    fn identity_arguments(&mut self, params: &[NameId], li: u32) -> R<bool> {
        debug_assert_eq!(params.len(), self.li_levels(li).len());
        self.b.charge_work(
            (params.len() as u64)
                .checked_mul(Levels::DECODED_PARAM_SEARCH_WORK)
                .ok_or(ResourceError::Counter)?,
        )?;
        for (i, &formal) in params.iter().enumerate() {
            let canonical = self.names.summary(formal, self.b)?.canonical;
            if !self
                .levels
                .unique_decoded_param(canonical, self.li_levels(li)[i])
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Only change the substitution used to evaluate an original template.
    // The constant value and its type/body memo keep their full level list.
    // A matching parameter name alone would allow a second decoded handle.
    // Reuse requires each actual to be the unique original handle for that
    // formal, and no raw imax that active substitution could rebuild.
    fn eval_template(&mut self, e: ExprId, li: u32, declared: &[NameId]) -> R<u32> {
        if li != 0
            && self.formation.is_none()
            && self.checked_context.is_none()
            && self.quot_types.is_none()
            && (e.slot() as usize) < self.expression_end
            && !self.levels.has_raw_imax_rebuild()
        {
            let inst = self.linsts[li as usize];
            let params = match &inst.owner {
                InstanceOwner::Singleton(n) => std::slice::from_ref(n),
                InstanceOwner::Pair(pair) => pair.as_slice(),
                InstanceOwner::Committed(span) => super::super::view(&self.env.names, *span)?,
                InstanceOwner::Declared { .. } => return self.eval(e, 0, li),
            };
            if params == declared && self.identity_arguments(params, li)? {
                return self.eval(e, 0, 0);
            }
        }
        self.eval(e, 0, li)
    }

    pub(super) fn canon(&mut self, n: NameId) -> R<u32> {
        Ok(self.names.summary(n, self.b)?.canonical)
    }
    // Stable ci/name identity is owned by the retained graph. Borrowed views
    // belong only to this attempt and are resolved on demand through the same
    // visible-safe-constant lookup. A missing view grants no result.
    pub(super) fn const_info(&mut self, n: NameId) -> R<u32> {
        let canon = self.canon(n)?;
        if let Some(&ci) = self.const_by_canon.get(&canon) {
            return Ok(ci);
        }
        let info = self.read_const_info(n, canon)?;
        let ci = u32::try_from(self.constant_slots.len()).map_err(|_| ResourceError::Counter)?;
        let at = u32::try_from(self.consts.len()).map_err(|_| ResourceError::Counter)?;
        room(self.b, &mut self.reserved, &mut self.constant_slots, 1)?;
        self.constant_slots.push(ConstantSlot {
            name: n,
            epoch: 0,
            view: NONE,
        });
        room(self.b, &mut self.reserved, &mut self.consts, 1)?;
        self.consts.push(info);
        self.constant_slots[ci as usize].view = at;
        self.constant_slots[ci as usize].epoch = self.constant_epoch;
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.const_by_canon,
            canon,
            ci,
        )?;
        Ok(ci)
    }
    #[inline(always)]
    pub(super) fn const_view(&mut self, ci: u32) -> R<&CInfo<'e>> {
        // Construction invariant: in epoch1 each completed insertion appends
        // stable slot and dense view at the same index. Partial insertion
        // errors terminate the attempt. Only restore separates these indices
        // and it always installs epoch>=2; overflow discards the snapshot.
        if self.constant_epoch == 1 {
            return self
                .consts
                .get(ci as usize)
                .ok_or(KErr::Resource(ResourceError::Invariant));
        }
        let slot = *self
            .constant_slots
            .get(ci as usize)
            .ok_or(ResourceError::Invariant)?;

        if slot.epoch == self.constant_epoch {
            return Ok(&self.consts[slot.view as usize]);
        }
        self.load_const_view(ci, slot.name)
    }
    #[cold]
    fn load_const_view(&mut self, ci: u32, name: NameId) -> R<&CInfo<'e>> {
        let canon = self.canon(name)?;
        let info = self.read_const_info(name, canon)?;
        let at = u32::try_from(self.consts.len()).map_err(|_| ResourceError::Counter)?;
        room(self.b, &mut self.reserved, &mut self.consts, 1)?;
        self.consts.push(info);
        // Only completed lookup/allocation publishes a current-attempt view.
        self.constant_slots[ci as usize].view = at;
        self.constant_slots[ci as usize].epoch = self.constant_epoch;
        Ok(&self.consts[at as usize])
    }
    #[inline(always)]
    pub(super) fn const_view_mut(&mut self, ci: u32) -> R<&mut CInfo<'e>> {
        // The same completed-insertion invariant as const_view permits the
        // cold index; restored epochs hydrate and then use their stamped view.
        if self.constant_epoch == 1 {
            return self
                .consts
                .get_mut(ci as usize)
                .ok_or(KErr::Resource(ResourceError::Invariant));
        }
        self.const_view(ci)?;
        let at = self.constant_slots[ci as usize].view;
        Ok(&mut self.consts[at as usize])
    }
    fn read_const_info(&mut self, n: NameId, canon: u32) -> R<CInfo<'e>> {
        let env = self.env;
        let Some(sig) = env.lookup_visible(n, self.before, self.formation, self.names, self.b)?
        else {
            return no();
        };
        if sig.safety != Safety::Safe {
            return no();
        }
        let ty = match sig.ty {
            TypeSource::Original(t) => Some(t),
            // Explicit schemas belong to the current private checking session.
            // Ordinary checks can also read a structurally confirmed original.
            TypeSource::Quotient(role) => match self.quot_types {
                Some(q) => Some(q[role.index()]),
                None if descriptor_scope(
                    self.formation.is_some(),
                    self.checked_context.is_some(),
                    sig.slot,
                    env.len(),
                ) && self.mode == Mode::Safe
                    && !self.levels.has_raw_imax_rebuild()
                    && let Some(ty) = self.env.quotient.as_ref().and_then(|package| {
                        package.original_type(role, self.exprs.descriptor_end(self.expression_end))
                    }) =>
                {
                    Some(ty)
                }
                None => {
                    self.wants_quot = true;
                    None
                }
            },
            TypeSource::Auxiliary(slot) => {
                // Only this live phase's checked signature supplies a type.
                // Its template and level pools are immutable until this
                // query retires. const_type evaluates it at the use's levels.
                if self.checked_context.is_none() || self.formation.is_none() {
                    return no();
                }
                let pool = env
                    .stage
                    .and_then(|stage| stage.auxiliary)
                    .ok_or(ResourceError::Invariant)?;
                if slot >= pool.expression_end
                    || pool.expression_end as usize > self.exprs.len()
                    || pool.level_end.get() as usize > self.levels.len()
                {
                    return Err(ResourceError::Invariant.into());
                }
                Some(self.exprs.resolve_slot(slot, self.b)?)
            }
        };
        let delta = match (sig.kind, sig.value) {
            (StoredKind::Ordinary(Kind::Definition), Some(_)) => Some(match sig.hint {
                Some(Hint::Abbrev) => (2, 0),
                Some(Hint::Opaque) | None => (0, 0),
                Some(Hint::Regular(bytes)) => {
                    let mut h = 0u32;
                    // A height outside u32 is not a Lean hint: decline, as
                    // the ordinary route does.
                    for &d in bytes {
                        if !d.is_ascii_digit() {
                            return no();
                        }
                        h = match h
                            .checked_mul(10)
                            .and_then(|h| h.checked_add((d - b'0') as u32))
                        {
                            Some(h) => h,
                            None => return no(),
                        };
                    }
                    (1, h)
                }
            }),
            (StoredKind::Ordinary(Kind::Theorem), Some(_))
                if self.levels.profile().theorems_unfold() =>
            {
                Some((0, 0))
            }
            _ => None,
        };
        let mut info = CInfo {
            name: sig.name,
            canon,
            ty,
            value: sig.value,
            params: sig.parameters,
            delta,
            rec: None,
            ctor: None,
            ind: None,
            natop: 0,
            natpred: 0,
            selector: match delta {
                Some((2, _)) => Selector::Unknown,

                _ => Selector::Other,
            },
            quot: match sig.kind {
                StoredKind::Quotient(role) => Some(role),
                _ => None,
            },
        };
        match sig.kind {
            StoredKind::Signature(SignatureKind::Recursor) => {
                if let Some(r) = env.recursor(n, self.before.min(env.len()), self.names, self.b)? {
                    info.rec = Some(Rec {
                        family: self.canon(r.family)?,
                        k: r.k,
                        eta: r.num_indices == 0
                            && r.rules.len() == 1
                            && if matches!(
                                self.levels.profile(),
                                crate::check::rules::RuleProfile::LeanExport320
                            ) {
                                // For a restored helper this is the auxiliary
                                // permission, not the prior target family's eta.
                                r.eta
                            } else {
                                env.inductive(
                                    r.family,
                                    self.before.min(env.len()),
                                    self.names,
                                    self.b,
                                )?
                                .is_some_and(|i| i.permissions.has_eta())
                            },
                        common: r.common_prefix,
                        cparams: r.constructor_params,
                        nidx: r.num_indices,
                        data_major: r.data_major,
                        rules: r.rules,
                    });
                }
            }
            StoredKind::Signature(SignatureKind::Constructor) => {
                if let Some(c) =
                    env.constructor(n, self.before.min(env.len()), self.names, self.b)?
                {
                    info.ctor = Some((self.canon(c.family)?, c.index));
                }
            }
            StoredKind::Signature(SignatureKind::Inductive) => {
                if let Some(i) = env.inductive(n, self.before.min(env.len()), self.names, self.b)? {
                    info.ind = Some(Ind {
                        nparams: i.num_params,
                        nidx: i.num_indices,
                        nonrecursive: i.nonrecursive,
                        permissions: i.permissions,
                        ctors: i.constructors,
                    });
                }
            }
            _ => {}
        }
        Ok(info)
    }
    pub(super) fn const_type(&mut self, ci: u32, li: u32) -> R<u32> {
        if let Some(&v) = self.const_type.get(&(ci, li)) {
            return Ok(v);
        }
        let info = self.const_view(ci)?;
        let params = info.params;
        let Some(ty) = info.ty else {
            return no();
        };
        let v = self.eval_template(ty, li, params)?;
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.const_type,
            (ci, li),
            v,
        )?;
        Ok(v)
    }
    /// Only inspect binders that this application can consume. A shorter
    /// prefix leaves the answer unknown for later applications.
    pub(super) fn selector(&mut self, ci: u32, supplied: u32) -> R<Selector> {
        let info = self.const_view(ci)?;
        if !matches!(info.selector, Selector::Unknown) {
            return Ok(info.selector);
        }
        let Some(mut body) = info.value else {
            return Ok(Selector::Other);
        };
        let abbreviation = matches!(info.delta, Some((2, _)));
        // Only abbreviations can use the projection shortcut on long
        // spines. A shorter call may still fit the register window.
        if !abbreviation && supplied > SMALL_SPINE as u32 {
            return Ok(Selector::Unknown);
        }
        let mut arity = 0;
        let shape = loop {
            self.step()?;
            match self
                .exprs
                .get(body, self.b)?
                .kind(self.exprs, self.levels, self.b)?
            {
                ExprKind::Lambda(_, _, next, _) => {
                    if !abbreviation && arity == SMALL_SPINE as u32 {
                        break Selector::Other;
                    }
                    if arity == supplied {
                        return Ok(Selector::Unknown);
                    }
                    arity += 1;
                    body = next;
                }
                ExprKind::Projection(..) if abbreviation => {
                    break Selector::Projection { arity, body };
                }

                _ => break Selector::Other,
            }
        };
        self.const_view_mut(ci)?.selector = shape;
        Ok(shape)
    }

    pub(super) fn const_body(&mut self, ci: u32, li: u32) -> R<u32> {
        if let Some(&v) = self.const_body.get(&(ci, li)) {
            return Ok(v);
        }
        let info = self.const_view(ci)?;
        let params = info.params;
        let Some(body) = info.value else {
            return no();
        };
        let v = self.eval_template(body, li, params)?;
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.const_body,
            (ci, li),
            v,
        )?;
        Ok(v)
    }
    pub(super) fn nat_ctors(&mut self) -> R<Option<(u32, u32, u32)>> {
        if let Some(c) = self.nat_ctors {
            return Ok(Some(c));
        }
        let env = self.env;
        let Some((nat, zero, succ)) = env.natural_constructors(
            self.before,
            self.formation,
            self.expression_end,
            self.exprs,
            self.b,
        )?
        else {
            return Ok(None);
        };
        let c = (
            self.const_info(nat)?,
            self.const_info(zero)?,
            self.const_info(succ)?,
        );
        self.nat_ctors = Some(c);
        Ok(Some(c))
    }
    pub(super) fn nat_type(&mut self) -> R<u32> {
        if self.nat_type != NONE {
            return Ok(self.nat_type);
        }
        let Some((nat, _, _)) = self.nat_ctors()? else {
            return no();
        };
        let v = self.push(Val::constant(nat, 0, 0))?;
        self.nat_type = v;
        Ok(v)
    }
    pub(super) fn natop(&mut self, ci: u32) -> R<Option<crate::check::natural::Operation>> {
        use crate::check::natural::Operation;
        const OPS: [Operation; 12] = [
            Operation::Add,
            Operation::Mul,
            Operation::Pow,
            Operation::Sub,
            Operation::Div,
            Operation::Mod,
            Operation::Gcd,
            Operation::Land,
            Operation::Lor,
            Operation::Xor,
            Operation::ShiftLeft,
            Operation::ShiftRight,
        ];
        let info = *self.const_view(ci)?;
        if info.natop == 0 {
            let env = self.env;
            let site = ConstantUse {
                name: info.name,
                arguments: &[],
                parameters: self.params,
                before: self.before,
                formation: self.formation,
                mode: self.mode,
                expression_end: self.expression_end,
                level_end: self.level_end,
            };
            let op = if info.params.is_empty() {
                match env.natural_arithmetic_kind(&site, self.levels, self.names, self.b) {
                    Ok(op) => op,
                    Err(UseError::Resource(e)) => return Err(e.into()),
                    Err(_) => None,
                }
            } else {
                None
            };
            self.const_view_mut(ci)?.natop = match op {
                None => 1,
                Some(op) => {
                    2 + OPS
                        .iter()
                        .position(|o| *o == op)
                        .ok_or(ResourceError::Invariant)? as u8
                }
            };
        }
        let code = self.const_view(ci)?.natop;
        Ok((code >= 2).then(|| OPS[(code - 2) as usize]))
    }

    /// Certified Nat predicate (same committed authority as the existing route).
    pub(super) fn natpred(&mut self, ci: u32) -> R<Option<bool>> {
        let info = *self.const_view(ci)?;
        if info.natpred == 0 {
            let env = self.env;
            let site = ConstantUse {
                name: info.name,
                arguments: &[],
                parameters: self.params,
                before: self.before,
                formation: self.formation,
                mode: self.mode,
                expression_end: self.expression_end,
                level_end: self.level_end,
            };
            let kind = if info.params.is_empty() {
                match env.natural_predicate_kind(&site, self.levels, self.names, self.b) {
                    Ok(k) => k,
                    Err(UseError::Resource(e)) => return Err(e.into()),
                    Err(_) => None,
                }
            } else {
                None
            };
            self.const_view_mut(ci)?.natpred = match kind {
                None => 1,
                Some(true) => 2,
                Some(false) => 3,
            };
        }
        Ok(match self.const_view(ci)?.natpred {
            2 => Some(true),
            3 => Some(false),
            _ => None,
        })
    }

    // ---------- evaluation ----------
}
