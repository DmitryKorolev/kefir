//! Exact nightly differences against the pinned 4.36 Nat.div/Nat.mod closure.
//! The separate byte-array pin matches its own 3.2.0 family flags and rules.

use super::manifest;
use crate::check::rules::RuleProfile;
use crate::decode::primitive_decode::inductives::RenovationFlags;

const ARITHMETIC_PIN: usize = 2;

pub(super) fn pins(profile: RuleProfile, referent: usize) -> u32 {
    if matches!(profile, RuleProfile::LeanExport310) {
        return (1 << super::BYTE_PIN) - 1;
    }
    let index = referent / 32;
    let bit = 1 << (referent % 32);
    let mask = manifest::DIV_CLOSURE_MASKS[ARITHMETIC_PIN][index]
        | manifest::MOD_CLOSURE_MASKS[ARITHMETIC_PIN][index];
    let arithmetic = if mask & bit != 0 {
        1 << ARITHMETIC_PIN
    } else {
        0
    };
    arithmetic | (1 << super::BYTE_PIN)
}

pub(super) fn matches_family(name: u32, flags: RenovationFlags) -> bool {
    // Numerals are indices in manifest::NAMES, not Lean export identifiers.
    let (impredicative, k, structure, large) = match name {
        // Add, And, Decidable, HAdd, HSub, LE, LT, OfNat, PProd, PUnit, Sub.
        1 | 2 | 8 | 14 | 20 | 22 | 23 | 30 | 32 | 33 | 36 => (false, false, true, true),
        // Bool, False, Nat.
        5 | 12 | 27 => (false, false, false, true),
        // Eq, HEq.
        11 | 16 => (false, true, false, true),
        // True.
        37 => (false, true, true, true),
        // Nat.le, Nat.le.below.
        112 | 113 => (true, false, false, false),
        _ => return false,
    };
    flags.impredicative() == impredicative
        && flags.k() == k
        && flags.projections() == structure
        && flags.eta() == structure
        && flags.large() == large
}

pub(super) fn removed_rules(profile: RuleProfile, name: u32) -> bool {
    // These recursors always eliminate into Prop in the matched closure.
    matches!(profile, RuleProfile::LeanExport320) && matches!(name, 372 | 373)
}
