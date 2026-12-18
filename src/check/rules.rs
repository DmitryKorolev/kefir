//! The kernel rule profile follows the validated export format.

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RuleProfile {
    /// Lean export 3.1.0, with permissions derived during inductive validation.
    LeanExport310,
    LeanExport320,
}

impl RuleProfile {
    /// Lean 3.1.0 exports give theorems the lowest delta priority and still
    /// allow a later unfolding during conversion.
    pub(crate) fn theorems_unfold(self) -> bool {
        match self {
            Self::LeanExport310 => true,
            Self::LeanExport320 => false,
        }
    }

    pub(crate) fn from_export_version(version: &[u8]) -> Option<Self> {
        match version {
            b"3.1.0" => Some(Self::LeanExport310),
            b"3.2.0" => Some(Self::LeanExport320),
            _ => None,
        }
    }
}
