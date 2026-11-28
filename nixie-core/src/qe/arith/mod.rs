//! Arithmetic Quantifier Elimination.
//!
//! This module implements quantifier elimination procedures for linear
//! arithmetic over integers and reals.

use crate::ast::{TermId, TermKind, TermManager};

pub mod cooper;
pub mod ferrante_rackoff;
pub(crate) mod lra;
pub mod omega_test;
pub mod qe_lite_arith;
pub mod virtual_term;

pub use cooper::{CooperEliminator, CooperStats};
pub use ferrante_rackoff::{
    FerranteRackoffEliminator, FerranteRackoffStats, Inequality, InequalityType,
};
pub use omega_test::{
    LinearConstraint as OmegaLinearConstraint, OmegaResult, OmegaTestConfig as OmegaConfig,
    OmegaTestStats as OmegaStats, OmegaTester as OmegaTest,
};
pub use virtual_term::{VirtualTermEliminator, VirtualTermStats};

/// Outcome of [`eliminate_linear`].
///
/// The two variants are kept distinct so that a caller can never mistake an
/// unmodified formula (elimination not applicable) for a genuinely eliminated
/// one: `NotApplied` always still contains the quantified variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LinearElimResult {
    /// The variable was eliminated: the contained formula is equivalent to
    /// `∃var. formula` and does **not** mention `var`.
    Eliminated(TermId),
    /// Elimination was not applicable (the variable is not a plain arithmetic
    /// variable, or the formula lies outside the supported linear fragment).
    /// The original formula is returned unchanged and still mentions `var`.
    NotApplied(TermId),
}

impl LinearElimResult {
    /// The resulting term in either case.
    pub fn term(self) -> TermId {
        match self {
            LinearElimResult::Eliminated(t) | LinearElimResult::NotApplied(t) => t,
        }
    }

    /// Whether the variable was genuinely eliminated.
    pub fn is_eliminated(self) -> bool {
        matches!(self, LinearElimResult::Eliminated(_))
    }
}

/// Eliminate one existentially-quantified linear arithmetic variable.
///
/// Integer variables are handled by Cooper's algorithm and real variables by
/// Loos–Weispfenning virtual substitution. When elimination is not possible –
/// `var` is not a plain arithmetic variable, or the formula is outside the
/// supported linear fragment – the original formula is returned as
/// [`LinearElimResult::NotApplied`] rather than being silently presented as an
/// eliminated result.
pub fn eliminate_linear(var: TermId, formula: TermId, tm: &mut TermManager) -> LinearElimResult {
    let (spur, sort) = match tm.get(var) {
        Some(term) => match &term.kind {
            TermKind::Var(s) => (*s, term.sort),
            _ => return LinearElimResult::NotApplied(formula),
        },
        None => return LinearElimResult::NotApplied(formula),
    };
    let name = tm.resolve_str(spur).to_string();

    if sort == tm.sorts.int_sort {
        let mut elim = cooper::CooperEliminator::new();
        match elim.eliminate_exists(name, formula, tm) {
            Ok(result) => LinearElimResult::Eliminated(result),
            Err(_) => LinearElimResult::NotApplied(formula),
        }
    } else if sort == tm.sorts.real_sort {
        let mut elim = virtual_term::VirtualTermEliminator::new();
        match elim.eliminate_exists(name, formula, tm) {
            Ok(result) => LinearElimResult::Eliminated(result),
            Err(_) => LinearElimResult::NotApplied(formula),
        }
    } else {
        LinearElimResult::NotApplied(formula)
    }
}

#[cfg(test)]
mod tests;
