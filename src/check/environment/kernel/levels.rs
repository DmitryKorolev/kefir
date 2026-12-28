//! Universe substitution, canonicalization and level-instance sharing.

use super::*;

impl<'e, 'w> Kernel<'e, 'w> {
    #[inline]
    pub(super) fn subst_level(&mut self, l: LevelId, li: u32) -> R<LevelId> {
        if li != 0 {
            let node = self.levels.get(l, self.b)?;
            if node.has_param() {
                return self.subst_parametric(l, li, node.kind());
            }
        }
        Ok(l)
    }

    #[inline]
    pub(super) fn canonical_substitution(&mut self, l: LevelId, li: u32) -> R<LevelId> {
        if li != 0 {
            let node = self.levels.get(l, self.b)?;
            if node.has_param() {
                let kind = node.kind();
                let actual = self.subst_parametric(l, li, kind)?;
                // The instance holds canonical arguments. A parameter returns
                // one of them verbatim. Composite substitutions can create new
                // levels, which still need their own representative.
                if matches!(kind, LevelKind::Param(_)) {
                    return Ok(actual);
                }
                return self.canon_level(actual);
            }
        }
        self.canon_level(l)
    }

    fn subst_parametric(&mut self, l: LevelId, li: u32, kind: LevelKind) -> R<LevelId> {
        if let Some(&r) = self.level_subst.get(&(l.slot(), li)) {
            return Ok(r);
        }
        let inst = self.linsts[li as usize];
        let params: &[NameId] = match &inst.owner {
            InstanceOwner::Declared { ci, .. } => {
                let span = self.const_view(*ci)?.params;
                super::super::view(&self.env.names, span)?
            }
            InstanceOwner::Singleton(formal) => std::slice::from_ref(formal),
            InstanceOwner::Pair(formals) => formals,
            InstanceOwner::Committed(span) => super::super::view(&self.env.names, *span)?,
        };
        // The instance store is immutable during substitution. Borrow this
        // disjoint field rather than copying an unbounded replacement list.
        let args =
            &self.linst_levels[inst.start as usize..(inst.start + inst.owner.arity()) as usize];
        let names = self.names;
        let r = if params.len() <= 4
            && let LevelKind::Param(name) = kind
        {
            // The source leaf is already decoded. Replacements can be newer
            // than the source frontier, but must exist in this same level store.
            let n = params.len() as u64;
            self.b.charge_work(4 + n + n * n.saturating_sub(1) / 2)?;
            if self.subst_end > self.levels.len()
                || l.slot() as usize >= self.subst_end
                || params.len() != args.len()
            {
                return Err(ResourceError::Invariant.into());
            }
            let target = names.summary(name, self.b)?.canonical;
            let mut seen = [0; 4];
            let mut result = None;
            for (i, (&formal, &actual)) in params.iter().zip(args).enumerate() {
                let key = names.summary(formal, self.b)?.canonical;
                self.levels.get(actual, self.b)?;
                if seen[..i].contains(&key) {
                    return Err(ResourceError::Invariant.into());
                }
                seen[i] = key;
                if key == target {
                    result = Some(actual);
                }
            }
            self.b.observe(crate::resource::Event::MachineSteps, 1);
            result.ok_or(ResourceError::Invariant)?
        } else {
            self.levels
                .with_substitution(names, self.subst_end, params, args, self.b, |s| s.apply(l))?
        };
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.level_subst,
            (l.slot(), li),
            r,
        )?;
        Ok(r)
    }
    /// One representative per structurally equal level: the level store gives
    /// every constructed node a fresh identity, which would otherwise split
    /// equal constant instances and sorts.
    pub(super) fn canon_level(&mut self, l: LevelId) -> R<LevelId> {
        if l == LevelId::ZERO {
            return Ok(l);
        }
        if let Some(&c) = self.canon_of.get(&l.slot()) {
            return Ok(c);
        }
        let key = match self.levels.get(l, self.b)?.kind() {
            LevelKind::Zero => return Ok(LevelId::ZERO),
            LevelKind::Succ(a) => (1u8, self.canon_level(a)?.slot(), 0),
            LevelKind::Max(a, c) => (2, self.canon_level(a)?.slot(), self.canon_level(c)?.slot()),
            LevelKind::IMax(a, c) => (3, self.canon_level(a)?.slot(), self.canon_level(c)?.slot()),
            LevelKind::Param(n) => (4, self.canon(n)?, 0),
        };
        let c = match self.level_index.get(&key) {
            Some(&c) => c,
            None => {
                map_put(self.b, &mut self.reserved, &mut self.level_index, key, l)?;
                l
            }
        };
        map_put(self.b, &mut self.reserved, &mut self.canon_of, l.slot(), c)?;
        Ok(c)
    }
    pub(super) fn succ(&mut self, l: LevelId) -> R<LevelId> {
        if let Some(&r) = self.succ_of.get(&l.slot()) {
            return Ok(r);
        }
        let r = self.levels.append(LevelKind::Succ(l), self.names, self.b)?;
        map_put(self.b, &mut self.reserved, &mut self.succ_of, l.slot(), r)?;
        Ok(r)
    }
    pub(super) fn imax(&mut self, a: LevelId, c: LevelId) -> R<LevelId> {
        let names = self.names;
        Ok(self.levels.with_helpers(names, self.b, |h| h.imax(a, c))?)
    }
    // A 3.2 maximum denotes the max of a floor and opaque atoms plus
    // offsets. Each atom dominates its own offset. Compare identical
    // handles only. Missing witnesses always defer to full conversion.
    #[inline(never)]
    fn maximum_witness(&mut self, left: LevelId, right: LevelId) -> R<bool> {
        // Distinct handles are exact keys. Limit both unfolding (including
        // repeated DAG visits) and table work, with no dynamic allocation.
        let mut entries = [(0u32, [0u32; 2]); 32];
        let mut floors = [0u32; 2];
        let mut stack = [(LevelId::ZERO, 0u32); 32];
        for (side, root) in [left, right].into_iter().enumerate() {
            stack[0] = (root, 1); // encode offset + 1, reserving zero for absence
            let mut pending = 1;
            let mut remaining = 31;
            while pending > 0 {
                pending -= 1;
                let (mut id, mut shift) = stack[pending];
                self.b.charge_work(1)?;
                let mut kind = self.levels.get(id, self.b)?.kind();
                if matches!(kind, LevelKind::Succ(_)) {
                    let (base, n) = self
                        .levels
                        .with_helpers(self.names, self.b, |h| h.offset(id))?;
                    let Some(sum) = shift.checked_add(n) else {
                        return Ok(false);
                    };
                    shift = sum;
                    id = base;
                    kind = self.levels.get(id, self.b)?.kind();
                }
                match kind {
                    LevelKind::Max(x, y) => {
                        if remaining == 0 {
                            return Ok(false);
                        }
                        remaining -= 1;
                        stack[pending] = (x, shift);
                        stack[pending + 1] = (y, shift);
                        pending += 2;
                    }
                    LevelKind::Succ(_) => return Ok(false),
                    LevelKind::Zero => floors[side] = floors[side].max(shift),
                    LevelKind::Param(_) | LevelKind::IMax(..) => {
                        floors[side] = floors[side].max(shift);
                        let key = id.slot();
                        let start = (key.wrapping_mul(2654435769) >> 27) as usize;
                        let mut probes = 0;
                        loop {
                            if probes == entries.len() {
                                return Ok(false);
                            }
                            self.b.charge_work(1)?;
                            let entry = &mut entries[(start + probes) & 31];
                            if entry.0 == key || entry.0 == 0 {
                                if side == 1 && entry.0 == 0 {
                                    return Ok(false);
                                }
                                entry.0 = key;
                                entry.1[side] = entry.1[side].max(shift);
                                break;
                            }
                            probes += 1;
                        }
                    }
                }
            }
        }
        self.b.charge_work(entries.len() as u64)?;
        Ok(floors[0] == floors[1] && entries.iter().all(|(_, pair)| pair[0] == pair[1]))
    }

    pub(super) fn level_eq(&mut self, a: LevelId, c: LevelId) -> R<bool> {
        if a == c {
            return Ok(true);
        }
        let key = if a.slot() < c.slot() {
            (a.slot(), c.slot())
        } else {
            (c.slot(), a.slot())
        };
        if let Some(&r) = self.level_eq.get(&key) {
            return Ok(r);
        }
        let names = self.names;
        let r = (self.levels.profile() == crate::check::rules::RuleProfile::LeanExport320
            && self.maximum_witness(a, c)?)
            || self
                .levels
                .with_helpers(names, self.b, |h| h.compare_universes(a, c))?
                == UniverseComparison::Equal;
        map_put(self.b, &mut self.reserved, &mut self.level_eq, key, r)?;
        Ok(r)
    }
    pub(super) fn is_zero(&mut self, l: LevelId) -> R<bool> {
        Ok(self.levels.get(l, self.b)?.zero() == LevelZero::Zero)
    }
    pub(super) fn li_levels(&self, li: u32) -> &[LevelId] {
        let inst = self.linsts[li as usize];
        &self.linst_levels[inst.start as usize..(inst.start + inst.owner.arity()) as usize]
    }
    /// Cold overflow for the existing typed universe substitution. Both callers
    /// validate exact arity first. No instance is published until every level
    /// has been substituted/canonicalized and `intern_li` has completed.
    ///
    /// The local owner reserves its rounded Vec payload in the run budget,
    /// independently of persistent attempt storage. No buffer is retained;
    /// drop precedes release on success, local abort and mandatory failure.
    #[cold]
    pub(super) fn wide_instance(&mut self, ci: u32, source: &[LevelId], li: u32) -> R<u32> {
        let mut buffer = Vec::new();
        let mut reserved = 0;
        let result = (|| {
            room(self.b, &mut reserved, &mut buffer, source.len())?;
            self.steps_by(source.len() as u64)?;
            for &level in source {
                buffer.push(self.canonical_substitution(level, li)?);
            }
            self.intern_li(ci, &buffer)
        })();
        self.finish_level_buffer(result, buffer, reserved)
    }
    /// Retire the complete temporary payload before entering recursive typing.
    fn finish_level_buffer<T>(
        &mut self,
        result: R<T>,
        buffer: Vec<LevelId>,
        reserved: u64,
    ) -> R<T> {
        drop(buffer);
        if let Err(error) = self.b.release(reserved) {
            // As with scratch_finish, preserve an existing internal operation
            // error; otherwise an internal cleanup failure dominates decline.
            let internal = matches!(result, Err(KErr::Resource(e)) if
                e.failure_report().outcome == crate::resource::failure::FailureOutcome::InternalError);
            if !internal {
                return Err(error.into());
            }
        }
        result
    }
    /// Transfer exact ordered levels to another validated constant. Short
    /// lists use bounded stack workspace; long lists retire their charged
    /// buffer here, before callers recurse through constructor/projection types.
    pub(super) fn rebind_instance(&mut self, ci: u32, li: u32) -> R<u32> {
        if li == 0 {
            return Ok(li);
        }
        let old = self.linsts[li as usize].owner;
        if self.same_instance_owner(old, self.instance_owner(ci, old.arity())?)? {
            return Ok(li);
        }
        let inst = self.linsts[li as usize];
        let (start, len) = (inst.start as usize, inst.owner.arity() as usize);
        if len <= LEVEL_ARGS {
            let mut buffer = [LevelId::ZERO; LEVEL_ARGS];
            buffer[..len].copy_from_slice(&self.linst_levels[start..start + len]);
            return self.intern_li(ci, &buffer[..len]);
        }
        self.rebind_wide_instance(ci, start, len)
    }
    #[cold]
    fn rebind_wide_instance(&mut self, ci: u32, start: usize, len: usize) -> R<u32> {
        let mut buffer = Vec::new();
        let mut reserved = 0;
        let result = (|| {
            room(self.b, &mut reserved, &mut buffer, len)?;
            self.steps_by(len as u64)?;
            buffer.extend_from_slice(&self.linst_levels[start..start + len]);
            self.intern_li(ci, &buffer)
        })();
        self.finish_level_buffer(result, buffer, reserved)
    }
    /// Read only an already loaded signature in the current epoch. A retained
    /// name alone cannot approve a new substitution shortcut.
    fn instance_owner(&self, ci: u32, arity: u32) -> R<InstanceOwner> {
        if (1..=4).contains(&arity)
            && let Some(info) = self
                .consts
                .get(ci as usize)
                .filter(|i| i.epoch == self.constant_epoch)
        {
            match (arity, super::super::view(&self.env.names, info.params)?) {
                (1, [formal]) => return Ok(InstanceOwner::Singleton(*formal)),
                (2, [a, b]) => return Ok(InstanceOwner::Pair([*a, *b])),
                (3 | 4, names) if names.len() == arity as usize => {
                    if let Some(span) = self.committed_formal_span(info)? {
                        return Ok(InstanceOwner::Committed(span));
                    }
                }
                _ => {}
            }
        }
        Ok(InstanceOwner::Declared { ci, arity })
    }

    // The signature has already passed visibility and safety checks. Only
    // its own committed parameter slice can supply a stable span. Names
    // outside the committed prefix may be reused after a staged rollback.
    fn committed_formal_span(&self, info: &CInfo) -> R<Option<super::super::Span>> {
        let Some(slot) = self
            .env
            .by_name
            .get(info.canon as usize)
            .and_then(|v| v.checked_sub(1))
        else {
            return Ok(None);
        };
        let index = slot as usize;
        if index >= self.before || index >= self.env.len() {
            return Ok(None);
        }
        let span = self
            .env
            .entries
            .get(index)
            .ok_or(ResourceError::Invariant)?
            .parameters;
        Ok((span == info.params).then_some(span))
    }

    fn same_instance_owner(&self, a: InstanceOwner, b: InstanceOwner) -> R<bool> {
        if a == b {
            return Ok(true);
        }
        if let (InstanceOwner::Committed(a), InstanceOwner::Committed(b)) = (a, b) {
            let names = &self.env.names;
            return Ok(super::super::view(names, a)? == super::super::view(names, b)?);
        }
        Ok(false)
    }

    // All callers supply canonical levels, including copied arguments
    // from other instances. A bare parameter uses that fact on substitution.
    pub(super) fn intern_li(&mut self, ci: u32, levels: &[LevelId]) -> R<u32> {
        if levels.is_empty() {
            return Ok(0);
        }
        use std::hash::Hasher;
        let mut h = FastHasher::new();
        let arity = u32::try_from(levels.len()).map_err(|_| ResourceError::Counter)?;
        let owner = self.instance_owner(ci, arity)?;
        match owner {
            InstanceOwner::Declared { ci, .. } => h.write_u32(ci),
            InstanceOwner::Singleton(formal) => h.write_u32(formal.0),
            InstanceOwner::Pair([a, b]) => {
                h.write_u32(a.0);
                h.write_u32(b.0);
            }
            InstanceOwner::Committed(span) => {
                for name in super::super::view(&self.env.names, span)? {
                    h.write_u32(name.0);
                }
            }
        }
        for l in levels {
            h.write_u32(l.slot());
        }
        let key = h.finish();
        let mut cur = self.linst_index.get(&key).copied().unwrap_or(NONE);
        let head = cur;
        while cur != NONE {
            // The caller's initial span does not bound a collision chain.
            // Charge each wide candidate before inspection/comparison; the
            // fingerprint never substitutes for completed exact equality.
            if levels.len() > LEVEL_ARGS {
                self.steps_by(levels.len() as u64)?;
            }
            let inst = self.linsts[cur as usize];
            if self.same_instance_owner(inst.owner, owner)? && self.li_levels(cur) == levels {
                return Ok(cur);
            }
            cur = inst.next;
        }

        let id = self.linsts.len() as u32;
        let start = self.linst_levels.len() as u32;
        room(
            self.b,
            &mut self.reserved,
            &mut self.linst_levels,
            levels.len(),
        )?;
        room(self.b, &mut self.reserved, &mut self.linsts, 1)?;
        self.linst_levels.extend_from_slice(levels);
        self.linsts.push(LInst {
            owner,
            start,
            next: head,
        });
        map_put(self.b, &mut self.reserved, &mut self.linst_index, key, id)?;
        Ok(id)
    }
    /// Same constant use under two instances: equal universe arguments.
    pub(super) fn same_levels(&mut self, a: u32, c: u32) -> R<bool> {
        if a == c {
            return Ok(true);
        }
        let (la, lc) = (self.linsts[a as usize], self.linsts[c as usize]);
        if la.owner.arity() != lc.owner.arity() {
            return Ok(false);
        }
        if la.owner.arity() as usize > LEVEL_ARGS {
            self.steps_by(u64::from(la.owner.arity()))?;
        }
        for offset in 0..la.owner.arity() as usize {
            // Read stable handles before the mutating universe comparison;
            // no owned copies survive that operation.
            let x = self.linst_levels[la.start as usize + offset];
            let y = self.linst_levels[lc.start as usize + offset];
            if !self.level_eq(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // ---------- constants ----------
}
