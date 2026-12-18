//! The declaration consumer seam. The stream decodes records and
//! validates their grammar; a consumer checks and installs each declaration,
//! inductive group and quotient package it is handed, in file order.
//!
//! The current checker (`State`) is the only consumer today. Kernel v2 will
//! implement the same interface, so the decoder, stream, report and failure
//! precedence stay shared. A consumer owns everything it installs and reports
//! only through these methods: an `Admission` per item, the checked count,
//! the encoded assumed-axiom set and its own cleanup.

use super::{Admission, State};
use crate::decode::primitive_decode::{Decoder, declarations, inductives, quotients};
use crate::resource::{Budget, ResourceError, failure::FailureReport};

pub(crate) trait Consumer {
    fn proof_environment(&self) -> &super::super::Environment<'_>;
    /// Check and install one axiom, definition, theorem or opaque.
    fn ordinary(
        &mut self,
        request: &declarations::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        axiom_policy: crate::AxiomPolicy,
        pending: Option<&mut super::super::frozen::Pending>,
    ) -> Result<Admission, FailureReport>;
    /// Validate and install one mutual inductive group.
    fn inductive(
        &mut self,
        request: &inductives::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport>;
    /// Validate and install the quotient package.
    fn quotient(
        &mut self,
        request: &quotients::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport>;
    /// Declarations checked and installed so far.
    fn checked(&self) -> u64;
    /// The encoded assumed-axiom set of everything installed so far.
    fn axioms(&self) -> &[u8];
    /// The checked count and axiom set, or the poisoning failure.
    fn prefix(&self) -> Result<(u64, &[u8]), FailureReport>;
    /// Release state kept across declarations; called once the stream ends.
    fn retire_retention(&mut self, budget: &mut Budget) -> Result<(), ResourceError>;
    /// Release everything the consumer owns.
    fn retire(self, budget: &mut Budget) -> Result<(), ResourceError>;
}

impl Consumer for State {
    fn proof_environment(&self) -> &super::super::Environment<'_> {
        &self.environment
    }
    fn ordinary(
        &mut self,
        request: &declarations::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        axiom_policy: crate::AxiomPolicy,
        pending: Option<&mut super::super::frozen::Pending>,
    ) -> Result<Admission, FailureReport> {
        self.check_pending(request, ordinal, decoder, budget, axiom_policy, pending)
    }
    fn inductive(
        &mut self,
        request: &inductives::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport> {
        self.check_inductive(request, ordinal, decoder, budget)
    }
    fn quotient(
        &mut self,
        request: &quotients::Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport> {
        self.check_quotient(request, ordinal, decoder, budget)
    }
    fn checked(&self) -> u64 {
        self.checked
    }
    fn axioms(&self) -> &[u8] {
        self.axioms.encoded()
    }
    fn prefix(&self) -> Result<(u64, &[u8]), FailureReport> {
        State::prefix(self)
    }
    fn retire_retention(&mut self, budget: &mut Budget) -> Result<(), ResourceError> {
        State::retire_retention(self, budget)
    }
    fn retire(self, budget: &mut Budget) -> Result<(), ResourceError> {
        State::retire(self, budget)
    }
}
