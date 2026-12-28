//! Universe-scope boundary, separate from U and proof judgments.
use super::*;
use crate::syntax::expressions::{ExprId, ExprKind, Expressions};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ScopeError {
    Resource(ResourceError),
    DuplicateParameter(NameId),
    UnknownParameter(NameId),
    OpenExpression(ExprId),
}
impl From<ResourceError> for ScopeError {
    fn from(error: ResourceError) -> Self {
        Self::Resource(error)
    }
}

impl Levels {
    /// Check exact-name uniqueness and coverage of all supplied level roots.
    /// Names/levels belong to the same immutable run; no binder/local context is
    /// involved. Unused declared parameters are permitted. This does not check
    /// expression closedness, infer types, compare universes or publish a verdict.
    ///
    /// The parameter map and discovered-source set last only this call. A set
    /// entry means a node's obligations are scheduled, NOT that its scope passed.
    /// Every scheduled node must finish before success; failures return no scope
    /// fact. No result crosses parameter scopes, declarations, threads or stores.
    /// Duplicate/unknown findings must follow the caller's verdict policy (the
    /// positive-only first slice declines); exhaustion is never a scope negative.
    pub(crate) fn check_scope(
        &self,
        names: &impl LevelNames,
        parameters: &[NameId],
        roots: &[LevelId],
        b: &mut Budget,
    ) -> Result<(), ScopeError> {
        // A four-word array covers the same short signatures as the
        // kernel's direct parameter substitution. Bigger and composite
        // shapes still use the ordered graph traversal below.
        if parameters.len() <= 4
            && roots.len() <= 4
            && self.direct_scope(names, parameters, roots, b)?
        {
            return Ok(());
        }
        run_scope(self, names, parameters, b, |scope| {
            for &root in roots {
                scope.root(root)?;
            }
            Ok(())
        })
    }

    // No semantic equality or source ownership is inferred. The same
    // immutable levels carry an exact has_param flag. A parameter root
    // is discharged by canonical structured name equality only. Check
    // declaration uniqueness even when the level list is empty and scan
    // in the caller's order, preserving the first scope error.
    fn direct_scope(
        &self,
        names: &impl LevelNames,
        parameters: &[NameId],
        roots: &[LevelId],
        b: &mut Budget,
    ) -> Result<bool, ScopeError> {
        let n = parameters.len() as u64;
        b.charge_work(4 + n + n * n.saturating_sub(1) / 2)?;
        let mut seen = [0; 4];
        for (i, &formal) in parameters.iter().enumerate() {
            let key = names.summary(formal, b)?.canonical;
            if seen[..i].contains(&key) {
                return Err(ScopeError::DuplicateParameter(formal));
            }
            seen[i] = key;
        }
        for &root in roots {
            b.charge_work(1)?;
            let level = self.get(root, b)?;
            if !level.has_param() {
                continue;
            }
            let LevelKind::Param(name) = level.kind() else {
                return Ok(false);
            };
            b.charge_work(1 + n)?;
            b.observe(crate::resource::Event::MachineSteps, 1);
            let key = names.summary(name, b)?.canonical;
            if !seen[..parameters.len()].contains(&key) {
                return Err(ScopeError::UnknownParameter(name));
            }
        }
        Ok(true)
    }
}

// Internal callbacks must propagate every failed root immediately. Scope is
// never exposed to semantic callers and is destroyed before returning a result.
struct Scope<'a, N> {
    levels: &'a Levels,
    names: &'a N,
    b: &'a mut Budget,
    declared: Map,
    discovered: Map,
    pending: Vec<LevelId>,
}
fn run_scope<N: LevelNames>(
    levels: &Levels,
    names: &N,
    parameters: &[NameId],
    b: &mut Budget,
    body: impl FnOnce(&mut Scope<'_, N>) -> Result<(), ScopeError>,
) -> Result<(), ScopeError> {
    b.charge_work(4)?;
    let mut scope = Scope {
        levels,
        names,
        b,
        declared: Map::default(),
        discovered: Map::default(),
        pending: Vec::new(),
    };
    let result = (|| {
        for &name in parameters {
            scope.b.charge_work(1)?;
            let canonical = names.summary(name, scope.b)?.canonical;
            if scope.declared.get(canonical, scope.b)?.is_some() {
                return Err(ScopeError::DuplicateParameter(name));
            }
            scope.declared.insert(canonical, 0, scope.b)?;
        }
        body(&mut scope)
    })();
    let frames = scope.b.release_frames(scope.pending.len());
    let worklist = release_vec(scope.pending, scope.b);
    let params = release_vec(scope.declared.entries, scope.b);
    let seen = release_vec(scope.discovered.entries, scope.b);
    frames?;
    worklist?;
    params?;
    seen?;
    result
}
impl<N: LevelNames> Scope<'_, N> {
    fn root(&mut self, root: LevelId) -> Result<(), ScopeError> {
        schedule(
            self.levels,
            root,
            &mut self.discovered,
            &mut self.pending,
            self.b,
        )?;
        while let Some(id) = self.pending.pop() {
            self.b.release_frames(1)?;
            self.b.charge_work(1)?;
            self.b.observe(crate::resource::Event::MachineSteps, 1);
            match self.levels.get(id, self.b)?.kind() {
                LevelKind::Param(name) => {
                    if self
                        .declared
                        .get(self.names.summary(name, self.b)?.canonical, self.b)?
                        .is_none()
                    {
                        return Err(ScopeError::UnknownParameter(name));
                    }
                }
                LevelKind::Succ(child) => schedule(
                    self.levels,
                    child,
                    &mut self.discovered,
                    &mut self.pending,
                    self.b,
                )?,
                LevelKind::Max(a, c) | LevelKind::IMax(a, c) => {
                    schedule(
                        self.levels,
                        a,
                        &mut self.discovered,
                        &mut self.pending,
                        self.b,
                    )?;
                    schedule(
                        self.levels,
                        c,
                        &mut self.discovered,
                        &mut self.pending,
                        self.b,
                    )?;
                }
                LevelKind::Zero => {}
            }
        }
        Ok(())
    }
}

// A 16-bit support column keeps each expression small. Ordinary sets
// fit directly. The high half of the codes names immutable wide masks.
// A collision never replaces a mask another row may still refer to.
// Unknown support forces the ordered scope check as before.
const WIDE: u16 = 1 << 15;
const UNKNOWN: u16 = u16::MAX;
crate::resource::charged::charged! { u128 => 16 }

#[derive(Default)]
struct Supports(Vec<u128>);
impl Supports {
    #[inline]
    fn expand(&self, code: u16) -> u128 {
        if code < WIDE {
            return u128::from(code);
        }
        self.0
            .get((code - WIDE) as usize)
            .copied()
            .filter(|&bits| bits != 0)
            .unwrap_or(u128::MAX)
    }
    fn encode_wide(&mut self, bits: u128) -> u16 {
        // Only 127 names are tracked. Bit 127 always forces a walk.
        if bits >> 127 != 0 {
            return UNKNOWN;
        }
        let high = (bits >> 64) as u64;
        let folded = bits as u64 ^ (high ^ (high >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
        let index = ((folded ^ (folded >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 49) as u16;
        // Tags already embedded in earlier rows cannot be moved or
        // replaced. Try the home slot then its three neighbours within
        // the same aligned group. UNKNOWN is outside the allocated table.
        for candidate in [index, index ^ 1, index ^ 2, index ^ 3] {
            if let Some(slot) = self.0.get_mut(usize::from(candidate))
                && (*slot == 0 || *slot == bits)
            {
                *slot = bits;
                return WIDE | candidate;
            }
        }
        UNKNOWN
    }
    #[inline]
    fn join(&mut self, a: u16, c: u16) -> u16 {
        let mask = a | c;
        if mask < WIDE || a == c || a == 0 || c == 0 {
            return mask;
        }
        self.encode_wide(self.expand(a) | self.expand(c))
    }
}

#[derive(Default)]
pub(crate) struct OriginalScopeSummary {
    parameters: [[u32; 32]; 4],
    used: usize,
    levels: Vec<u16>,
    expressions: Vec<u16>,
    supports: Supports,
}
impl OriginalScopeSummary {
    pub(crate) fn bytes(&self) -> u64 {
        (self.levels.capacity() as u64 + self.expressions.capacity() as u64) * 2
            + self.supports.0.capacity() as u64 * 16
    }
    fn known(&self, canonical: u32) -> u128 {
        self.parameters.as_flattened()[..self.used]
            .iter()
            .position(|&id| id == canonical)
            .map_or(0, |i| 1 << i)
    }
    fn record(&mut self, canonical: u32, b: &mut Budget) -> Result<u16, ResourceError> {
        let mut bit = self.known(canonical);
        if bit == 0 {
            if self.used == 127 {
                return Ok(UNKNOWN);
            }
            bit = 1 << self.used;
            self.parameters.as_flattened_mut()[self.used] = canonical;
            self.used += 1;
        }
        if bit < u128::from(WIDE) {
            return Ok(bit as u16);
        }
        if self.supports.0.is_empty() {
            let count = usize::from(WIDE - 1);
            if !b.has_storage_headroom(count as u64 * 16) || !b.has_work_headroom(count as u64 + 1)
            {
                return Ok(UNKNOWN);
            }
            b.charge_work(count as u64)?;
            b.grow_vec(&mut self.supports.0, count)?;
            self.supports.0.resize(count, 0);
        }
        Ok(self.supports.encode_wide(bit))
    }
    fn level(
        &mut self,
        id: LevelId,
        levels: &Levels,
        names: &impl LevelNames,
        b: &mut Budget,
    ) -> Result<u16, ResourceError> {
        let end = id.slot() as usize + 1;
        if end > levels.len() {
            return Ok(UNKNOWN);
        }
        if end > self.levels.len() {
            b.charge_work((end - self.levels.len()) as u64)?;
            b.grow_vec(&mut self.levels, end)?;
            for slot in self.levels.len()..end {
                let id = levels.resolve_slot(slot as u32, b)?;
                let previous = |x: LevelId| {
                    self.levels
                        .get(x.slot() as usize)
                        .copied()
                        .unwrap_or(UNKNOWN)
                };
                let mask = match levels.get(id, b)?.kind() {
                    LevelKind::Zero => 0,
                    LevelKind::Succ(x) => previous(x),
                    LevelKind::Max(x, y) | LevelKind::IMax(x, y) => {
                        self.supports.join(previous(x), previous(y))
                    }
                    LevelKind::Param(n) => self.record(names.summary(n, b)?.canonical, b)?,
                };
                self.levels.push(mask);
            }
        }
        Ok(self.levels[end - 1])
    }
    fn begin(
        &mut self,
        exprs: &Expressions,
        levels: &Levels,
        names: &impl LevelNames,
        params: &[NameId],
        roots: &[ExprId],
        b: &mut Budget,
    ) -> Result<u128, ResourceError> {
        if exprs.is_renumbered() || params.is_empty() {
            return Ok(0);
        }
        let end = roots
            .iter()
            .map(|r| r.slot() as usize + 1)
            .max()
            .unwrap_or(0);
        if end > exprs.len() {
            return Ok(0);
        }
        if end > self.expressions.len() {
            b.grow_vec(&mut self.expressions, end)?;
            b.charge_work((end - self.expressions.len()) as u64)?;
            for i in self.expressions.len()..end {
                let id = exprs.resolve_slot(i as u32, b)?;
                let row = exprs.get(id, b)?;
                let child = |id: ExprId| {
                    self.expressions
                        .get(id.slot() as usize)
                        .copied()
                        .unwrap_or(UNKNOWN)
                };
                let mask = if !row.has_param() {
                    0
                } else if let Some((x, y)) = row.application_operands(b) {
                    self.supports.join(child(x), child(y))
                } else {
                    match row.kind(exprs, levels, b)? {
                        ExprKind::Sort(l) => self.level(l, levels, names, b)?,
                        ExprKind::Constant(_, ls) => {
                            let mut set = 0;
                            for &l in ls {
                                let s = self.level(l, levels, names, b)?;
                                set = self.supports.join(set, s);
                            }
                            set
                        }
                        ExprKind::Pi(_, x, y, _)
                        | ExprKind::Lambda(_, x, y, _)
                        | ExprKind::App(x, y) => self.supports.join(child(x), child(y)),
                        ExprKind::Let(_, x, y, z, _) => {
                            let p = self.supports.join(child(x), child(y));
                            self.supports.join(p, child(z))
                        }
                        ExprKind::MData(_, x) | ExprKind::Projection(_, _, x) => child(x),
                        _ => UNKNOWN,
                    }
                };
                self.expressions.push(mask);
            }
        }
        let mut allowed = 0;
        for &n in params {
            allowed |= self.known(names.summary(n, b)?.canonical);
        }
        Ok(allowed)
    }
    #[inline]
    fn covered(&self, allowed: u128, id: u32) -> bool {
        self.expressions
            .get(id as usize)
            .is_some_and(|&s| self.supports.expand(s) & !allowed == 0)
    }
}
impl Expressions {
    pub(crate) fn check_original_coverage(
        &self,
        levels: &Levels,
        names: &impl LevelNames,
        parameters: &[NameId],
        roots: &[ExprId],
        b: &mut Budget,
        mut summary: Option<&mut OriginalScopeSummary>,
    ) -> Result<(), ScopeError> {
        let context = if let Some(h) = summary.as_deref_mut() {
            h.begin(self, levels, names, parameters, roots, b)?
        } else {
            0
        };
        let mut discovered = Map::default();
        let result = run_scope(levels, names, parameters, b, |scope| {
            scope.b.charge_work(3)?; // entry and two allocation releases
            let mut pending = Vec::new();
            let result = (|| {
                for &root in roots {
                    scope.b.charge_work(1)?;
                    let node = self.get(root, scope.b)?;
                    if node.loose_range() != 0 || node.has_free() {
                        return Err(ScopeError::OpenExpression(root));
                    }
                    if context != 0
                        && summary
                            .as_deref()
                            .is_some_and(|h| h.covered(context, root.slot()))
                    {
                        continue;
                    }
                    schedule_expression(self, root, &mut discovered, &mut pending, scope.b)?;
                    while let Some(id) = pending.pop() {
                        scope.b.release_frames(1)?;
                        scope.b.charge_work(1)?;
                        scope.b.observe(crate::resource::Event::MachineSteps, 1);
                        if context != 0
                            && summary
                                .as_deref()
                                .is_some_and(|h| h.covered(context, id.slot()))
                        {
                            continue;
                        }
                        match self.get(id, scope.b)?.kind(self, levels, scope.b)? {
                            ExprKind::Sort(level) => scope.root(level)?,
                            ExprKind::Constant(_, args) => {
                                // Stream borrowed arguments; never copy a declaration's
                                // level lists into a second temporary root vector.
                                for &arg in args {
                                    scope.root(arg)?;
                                }
                            }
                            ExprKind::App(a, c)
                            | ExprKind::Lambda(_, a, c, _)
                            | ExprKind::Pi(_, a, c, _) => {
                                schedule_expression(
                                    self,
                                    a,
                                    &mut discovered,
                                    &mut pending,
                                    scope.b,
                                )?;
                                schedule_expression(
                                    self,
                                    c,
                                    &mut discovered,
                                    &mut pending,
                                    scope.b,
                                )?;
                            }
                            ExprKind::Let(_, ty, value, body, _) => {
                                for child in [ty, value, body] {
                                    schedule_expression(
                                        self,
                                        child,
                                        &mut discovered,
                                        &mut pending,
                                        scope.b,
                                    )?;
                                }
                            }
                            ExprKind::Projection(_, _, target) => schedule_expression(
                                self,
                                target,
                                &mut discovered,
                                &mut pending,
                                scope.b,
                            )?,
                            ExprKind::MData(_, wrapped) => schedule_expression(
                                self,
                                wrapped,
                                &mut discovered,
                                &mut pending,
                                scope.b,
                            )?,
                            ExprKind::Bound(_)
                            | ExprKind::Free(_)
                            | ExprKind::Natural(_)
                            | ExprKind::ByteArray(_)
                            | ExprKind::String(_) => {}
                        }
                    }
                }
                Ok(())
            })();
            let frames = scope.b.release_frames(pending.len());
            let worklist = release_vec(pending, scope.b);
            frames?;
            worklist?;
            result
        });
        release_vec(discovered.entries, b)?;
        result
    }
}
impl Map {
    /// Mark a handle as scheduled in this call's discovery set.
    #[inline(always)]
    fn discover(&mut self, handle: u32, budget: &mut Budget) -> Result<bool, ResourceError> {
        // Only discovery maps use mutable words. Within this walk, each
        // (word, bit) names exactly one scheduled handle, even across growth.
        let a = handle / u32::BITS;
        let bit = 1u32 << (handle % u32::BITS);
        if !self.entries.is_empty() {
            let key = Entry {
                a,
                hash: Self::hash(a),
                value: bit,
            };
            let slot = Self::position(&self.entries, key, budget)?;
            let entry = &mut self.entries[slot];
            if entry.hash != 0 {
                let fresh = entry.value & bit == 0;
                entry.value |= bit;
                return Ok(fresh);
            }
            if self.used < self.entries.len() / 4 * 3 {
                // No mutation or growth separates lookup and insertion. Both
                // searches visit the same linear run, including its vacant end.
                // Replay the insertion's unit charges before publishing the key.
                let mask = self.entries.len() - 1;
                let home = key.hash as usize & mask;
                let distance = slot.wrapping_sub(home) & mask;
                for _ in 0..=distance {
                    budget.charge_work(1)?;
                }
                self.used += 1;
                self.entries[slot] = key;
                return Ok(true);
            }
        }
        self.insert(a, bit, budget)?;
        Ok(true)
    }
}

#[inline(always)]
fn schedule_expression(
    e: &Expressions,
    id: ExprId,
    discovered: &mut Map,
    pending: &mut Vec<ExprId>,
    b: &mut Budget,
) -> Result<(), ResourceError> {
    b.charge_work(1)?;
    // Discovery has the same scheduled-only meaning as the level set. Coverage
    // depends only on parameters, not binder depth; closedness is checked at each
    // root even if that expression was discovered earlier under a binder.
    if !e.get(id, b)?.has_param() || !discovered.discover(id.slot(), b)? {
        return Ok(());
    }
    b.reserve_frames(1)?;
    if let Err(error) = b.grow_vec(pending, pending.len() + 1) {
        b.release_frames(1)?;
        return Err(error);
    }
    pending.push(id);
    Ok(())
}

fn schedule(
    levels: &Levels,
    id: LevelId,
    discovered: &mut Map,
    pending: &mut Vec<LevelId>,
    b: &mut Budget,
) -> Result<(), ResourceError> {
    b.charge_work(1)?;
    if !levels.get(id, b)?.has_param() || !discovered.discover(id.slot(), b)? {
        return Ok(());
    }
    // A failed insertion/reservation aborts the entire call; it cannot be reused
    // as a completed query. Flat handles avoid occurrence-tree expansion.
    b.reserve_frames(1)?;
    if let Err(error) = b.grow_vec(pending, pending.len() + 1) {
        b.release_frames(1)?;
        return Err(error);
    }
    pending.push(id);
    Ok(())
}
