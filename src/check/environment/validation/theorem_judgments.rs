//! Bounded completed original theorem judgments in one State/Decoder.
//! A theorem stores T : Prop and p : T. A safe singleton definition stores
//! only that T is a type and v : T. It grants no declaration installation, name,
//! policy, metadata or whole-input verdict. Original syntax and committed names
//! cannot be recycled/rebound in this owner; extension preserves these judgments.
use crate::decode::primitive_decode::declarations::{Kind, Request, Safety};
use crate::resource::{Budget, ResourceError};
mod committed_slots;
use committed_slots::CommittedSlots;

const MODERATE_ADMISSION: u64 = 4096;

/// Borrowed for one ordinary declaration transaction. The committed index
/// stores only a producer slot; it verifies this whole list against the
/// immutable producer before granting any typing premise.
#[derive(Clone, Copy)]
pub(super) struct RequestKey<'a> {
    kind: Kind,
    ty: u32,
    value: u32,
    policy: u8,
    parameters: &'a [crate::syntax::levels::NameId],
}
impl<'a> RequestKey<'a> {
    // The State/Decoder pair owns these original source IDs for one run.
    // No generated source, ValueId, local context or shortened hash is stored.
    fn original(request: &Request<'a>, policy: crate::AxiomPolicy) -> Option<Self> {
        if !(request.kind == Kind::Theorem
            || (request.kind == Kind::Definition && request.all == [request.name]))
            || request.safety != Safety::Safe
        {
            return None;
        }
        Some(Self {
            kind: request.kind,
            ty: request.ty.slot(),
            value: request.value?.slot(),
            parameters: request.parameters,
            policy: match policy {
                crate::AxiomPolicy::ExcludeNativeMarked => 0,
                crate::AxiomPolicy::AllowAllDeclaredAxioms => 1,
            },
        })
    }
}

/// One transaction per original declaration. The only durable authority
/// is an installed entry in this decoder's committed environment.
pub(super) struct RootCaches {
    index: CommittedSlots,
}

impl RootCaches {
    pub(super) fn new() -> Self {
        Self {
            index: CommittedSlots::default(),
        }
    }
    pub(super) fn key<'a>(
        &self,
        request: &Request<'a>,
        policy: crate::AxiomPolicy,
    ) -> Option<RequestKey<'a>> {
        RequestKey::original(request, policy)
    }

    pub(super) fn completed_definition_scope(
        &mut self,
        key: Option<RequestKey<'_>>,
        environment: &super::super::Environment,
        budget: &mut Budget,
    ) -> Result<bool, ResourceError> {
        let Some(key) = key.filter(|k| k.kind == Kind::Definition) else {
            return Ok(false);
        };
        if !self.index.ready() {
            return Ok(false);
        }
        self.index
            .completed_definition_scope(key, environment, budget)
    }

    pub(super) fn lookup(
        &mut self,
        key: Option<RequestKey<'_>>,
        environment: &super::super::Environment,
        budget: &mut Budget,
    ) -> Result<bool, ResourceError> {
        self.index.lookup(key, environment, budget)
    }

    pub(super) fn prepare(
        &mut self,
        key: Option<RequestKey<'_>>,
        work: u64,
        environment: &super::super::Environment,
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        self.index.prepare(key, work, environment, budget)
    }
    pub(super) fn finish(&mut self, installed: bool) {
        self.index.finish(installed)
    }
    pub(super) fn retire(&mut self, budget: &mut Budget) -> Result<(), ResourceError> {
        self.index.retire(budget)
    }
}
