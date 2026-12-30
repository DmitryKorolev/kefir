//! A completed closed decision may reduce to its uniform Boolean observation.
use super::*;
type Range = (u64, u64);
impl Kernel<'_, '_> {
    // The caller just evaluated this exact suspension at the empty environment.
    // A separate checked judgment must cover both the proposition and instance.
    #[inline(never)]
    pub(in super::super) fn try_interval(
        &mut self,
        e: ExprId,
        result: u32,
        keys: [NameId; 4],
    ) -> R<()> {
        if self.mode != Mode::Safe
            || self.formation.is_some()
            || self.checked_context.is_some()
            || self.derived.in_derivation()
            || self.quot_types.is_some()
            || !self.params.is_empty()
            || !matches!(
                self.levels.profile(),
                crate::check::rules::RuleProfile::LeanExport320
            )
            || !self
                .infer_cache
                .get(&(e.slot(), 0, 0))
                .is_some_and(|t| t.checked())
        {
            return Ok(());
        }
        let node = self.exprs.get(e, self.b)?;
        if node.loose_range() != 0 || node.has_free() {
            return Ok(());
        }
        let Some((f, a)) = node.application_operands(self.b) else {
            return Ok(());
        };
        let Some((head, _)) = self.exprs.get(f, self.b)?.application_operands(self.b) else {
            return Ok(());
        };
        if !matches!(self.exprs.get(head,self.b)?.kind(self.exprs,self.levels,self.b)?,ExprKind::Constant(n,[]) if n==keys[0])
        {
            return Ok(());
        }
        self.enter()?;
        let answer = self.isolated_interval(a, keys);
        self.leave();
        if let Some(bit) = answer?
            && let Some(value) = self.predicate_answer(bit)?
        {
            let Val::Const { reduction, .. } = &mut self.vals[result as usize] else {
                return Err(ResourceError::Invariant.into());
            };
            *reduction = value;
        }
        Ok(())
    }

    #[inline(never)]
    fn isolated_interval(&mut self, a: ExprId, keys: [NameId; 4]) -> R<Option<bool>> {
        let scope = Scope {
            parameters: self.params,
            before: self.before,
            formation: None,
            mode: self.mode,
            expression_end: self.expression_end,
            level_end: self.level_end,
        };
        let mark = self.levels.len();
        let mut lane = Lane {
            arena: None,
            stack_base: 0,
        };
        let mut k = Kernel::new_in(
            self.env,
            self.names,
            self.exprs,
            self.levels,
            self.b,
            &scope,
            &mut lane,
        );
        k.stack_range = self.stack_range;
        #[cfg(feature = "introspection")]
        {
            k.stack_base = self.stack_base;
        }
        k.in_interval = true;
        k.depth = self.depth;
        k.limit_total((CHARGE_BLOCK - 1).min(self.limit.saturating_sub(self.steps)));
        let answer = (|| {
            k.init()?;
            let inst = k.thunk(a, 0, 0)?;
            k.interval_observe(inst, keys)
        })();
        let (steps, charged, reserved) = (k.steps, k.charged, k.reserved);
        drop(k);
        let release = self.b.release(reserved);
        let rewind = self.levels.discard_since(mark, self.b);
        // The child cannot flush a work block. Its steps belong to the
        // enclosing probe even on abort. All cleanup precedes classification.
        let cost = self.advance_steps(steps);
        if charged != 0 {
            return Err(ResourceError::Invariant.into());
        }
        finish(answer, cost, release, rewind)
    }

    // For the authenticated BallLT recursion the zero case is true and
    // the successor combines the previous decision and the new point.
    // A nonempty range of identical bits thus has that same bit. Substituting
    // any actual Fin.mk (including its proof) preserves a completed reduction
    // on a fresh local. Only Fin.val reads that local, never its proof field.
    fn interval_observe(&mut self, mut inst: u32, keys: [NameId; 4]) -> R<Option<bool>> {
        let mut bounds = [(NONE, 0); 8];
        for depth in 0..=8 {
            let w = self.whnf_core(inst)?;
            let Val::Const { ci, spine, .. } = self.vals[w as usize] else {
                return Ok(None);
            };
            let who = self.const_view(ci)?.name;
            if self.cells.get(spine).len != 3 {
                return Ok(None);
            }
            let Some(last) = self.arg_item(spine) else {
                return Ok(None);
            };
            let p = self.cells.get(spine).prev;
            let Some(first) = self.arg_item(self.cells.get(p).prev) else {
                return Ok(None);
            };
            if who == keys[2] {
                let Some(left) = self.arg_item(p) else {
                    return Ok(None);
                };
                let mut fuel = 256;
                let Some(a) = self.fin_interval(left, keys[3], &bounds[..depth], &mut fuel)? else {
                    return Ok(None);
                };
                let Some(b) = self.fin_interval(last, keys[3], &bounds[..depth], &mut fuel)? else {
                    return Ok(None);
                };
                return Ok(if a.0 == a.1 && a == b {
                    Some(true)
                } else if a.1 < b.0 || b.1 < a.0 {
                    Some(false)
                } else {
                    None
                });
            }
            if who != keys[1] || depth == 8 {
                return Ok(None);
            }
            let Some(n) = self.nat_value_in(first, false)? else {
                return Ok(None);
            };
            let NatLit::Small(n) = *nat_literal(&self.nats, n) else {
                return Ok(None);
            };
            if n == 0 {
                return Ok(None);
            }
            let fci = self.const_info(keys[3])?;
            let ty = self.push(Val::constant(fci, 0, self.cells.get(p).prev))?;
            let var = self.fresh_local(ty)?;
            bounds[depth] = (var, n - 1);
            inst = self.apply(last, var)?;
        }
        Ok(None)
    }
    fn fin_interval(
        &mut self,
        x: u32,
        fin: NameId,
        vars: &[(u32, u64)],
        fuel: &mut u32,
    ) -> R<Option<Range>> {
        let w = self.whnf(x)?;
        if let Some(&(_, n)) = vars.iter().find(|&&(v, _)| v == w) {
            return Ok(Some((0, n)));
        }
        let Val::Const { ci, spine, .. } = self.vals[w as usize] else {
            return Ok(None);
        };
        let Some((family, _)) = self.const_view(ci)?.ctor() else {
            return Ok(None);
        };
        let fci = self.const_info(fin)?;
        if family != self.const_view(fci)?.canon || self.cells.get(spine).len != 3 {
            return Ok(None);
        }
        let Some(value) = self.arg_item(self.cells.get(spine).prev) else {
            return Ok(None);
        };
        self.interval_number(value, fin, vars, fuel)
    }
    fn interval_number(
        &mut self,
        mut v: u32,
        fin: NameId,
        vars: &[(u32, u64)],
        fuel: &mut u32,
    ) -> R<Option<Range>> {
        self.enter()?;
        let answer = (|| loop {
            if *fuel == 0 {
                return Ok(None);
            }
            *fuel -= 1;
            self.step()?;
            v = self.whnf_core(v)?;
            let node = self.vals[v as usize];
            match node {
                Val::Nat(id) => {
                    return Ok(match nat_literal(&self.nats, id) {
                        NatLit::Small(n) => Some((*n, *n)),
                        _ => None,
                    });
                }
                Val::Proj { x, sci, idx: 0, .. } if self.const_view(sci)?.name == fin => {
                    return self.fin_interval(x, fin, vars, fuel);
                }
                Val::Proj { x, sci, idx, .. } => v = self.proj(x, idx, sci)?,
                Val::Const { ci, spine, .. } => {
                    if let Some((a, b)) = self.natural_arguments(spine)
                        && let Some(op) = self.natop(ci)?
                    {
                        let Some((l, h)) = self.interval_number(a, fin, vars, fuel)? else {
                            return Ok(None);
                        };
                        let Some((s, t)) = self.interval_number(b, fin, vars, fuel)? else {
                            return Ok(None);
                        };
                        return Ok(match op {
                            Operation::Add => l.checked_add(s).zip(h.checked_add(t)),
                            Operation::Mul => l.checked_mul(s).zip(h.checked_mul(t)),
                            Operation::Mod if h < s || t == 0 => Some((l, h)),
                            _ => None,
                        });
                    }
                    if self.const_view(ci)?.delta().is_none() {
                        return Ok(None);
                    }
                    v = self.unfold_value(v)?;
                }
                _ => return Ok(None),
            }
        })();
        self.leave();
        answer
    }
}

fn finish(
    answer: R<Option<bool>>,
    cost: R<()>,
    release: Result<(), ResourceError>,
    rewind: Result<(), ResourceError>,
) -> R<Option<bool>> {
    use crate::resource::failure::FailureOutcome;
    let answer = match answer {
        Err(KErr::Unsupported | KErr::Abort) => Ok(None),
        Err(KErr::Refuted) => Err(KErr::Resource(ResourceError::Invariant)),
        other => other,
    };
    let errors = [
        cost.err(),
        rewind.err().map(KErr::Resource),
        answer.err(),
        release.err().map(KErr::Resource),
    ];
    for error in errors.into_iter().flatten() {
        if let KErr::Resource(r) = error
            && r.failure_report().outcome == FailureOutcome::InternalError
        {
            return Err(error);
        }
    }
    // A failed work charge prevents retrying storage. Parent Abort must
    // never swallow an operation or cleanup failure.
    if let Err(KErr::Resource(_)) = cost {
        cost?;
    }
    rewind?;
    release?;
    let observation = answer?;
    cost?;
    Ok(observation)
}
