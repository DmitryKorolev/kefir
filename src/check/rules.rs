//! The kernel rule profile follows the validated export format.

#[derive(Clone, Copy)]
pub(crate) enum RuleProfile {
    /// Lean export 3.1.0, with permissions derived during inductive validation.
    LeanExport310,
}

impl RuleProfile {
    /// Lean 3.1.0 exports give theorems the lowest delta priority and still
    /// allow a later unfolding during conversion.
    pub(crate) fn theorems_unfold(self) -> bool {
        match self {
            Self::LeanExport310 => true,
        }
    }

    /// The quotient inhabits the same universe as its carrier in format 3.1.0.
    pub(crate) fn quotient_level(
        self,
        carrier: crate::syntax::levels::LevelId,
    ) -> crate::syntax::levels::LevelId {
        match self {
            Self::LeanExport310 => carrier,
        }
    }

    pub(crate) fn from_export_version(version: &[u8]) -> Option<Self> {
        match version {
            b"3.1.0" => Some(Self::LeanExport310),
            _ => None,
        }
    }
}
