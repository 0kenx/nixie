//! Ferrante–Rackoff algorithm for linear real-arithmetic quantifier elimination.
//!
//! Eliminates an existential quantifier `∃x. φ(x)`, where `φ` is a
//! quantifier-free boolean combination of linear comparison atoms over the
//! reals, by exploiting the fact that the truth value of `φ` as a function of
//! `x` is piecewise constant, with breakpoints only at the roots of the atoms.
//! It therefore suffices to test one representative from each maximal interval
//! of constant truth value:
//!
//! ```text
//! ∃x. φ(x)  ≡  φ(-∞)  ∨  φ(+∞)  ∨  ⋁_{a,b ∈ B, a ≤ b} φ((a + b)/2)
//! ```
//!
//! where `B` is the set of boundary terms (the value of `x` at which some atom
//! changes sign). Pairs with `a = b` recover the boundary points themselves;
//! pairs with `a < b` give an interior point of the interval between two
//! consecutive boundaries. All arithmetic is exact rational arithmetic.
//!
//! Formulae outside the supported linear-real fragment – a non-linear
//! occurrence of `x`, `x` under an uninterpreted symbol, or an integer-sorted
//! `x` (for which the dense-order midpoint construction is unsound) – are
//! reported as an explicit `Err` rather than silently returning an unchanged or
//! wrong result.
//!
//! Reference: Ferrante & Rackoff, *A decision procedure for the first order
//! theory of real addition with order* (SIAM J. Comput. 1975); Z3's
//! `qe_arith.cpp`.

use super::lra;
use crate::ast::{TermId, TermManager};
use crate::prelude::FxHashMap;
use crate::prelude::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;

/// Ferrante–Rackoff QE engine for real arithmetic.
pub struct FerranteRackoffEliminator {
    /// Statistics
    stats: FerranteRackoffStats,
}

/// Inequality type in real arithmetic.
///
/// Retained as part of the public surface for callers that classify atoms
/// externally; the eliminator itself works over the shared linear-real-
/// arithmetic representation in `super::lra`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InequalityType {
    /// Strict less than: <
    Lt,
    /// Less than or equal: ≤
    Le,
    /// Strict greater than: >
    Gt,
    /// Greater than or equal: ≥
    Ge,
    /// Equality: =
    Eq,
    /// Disequality: ≠
    Ne,
}

/// Linear inequality representation.
///
/// Part of the public surface (see [`InequalityType`]).
#[derive(Debug, Clone)]
pub struct Inequality {
    /// Coefficients: a₁x₁ + a₂x₂ + ... + aₙxₙ
    pub coeffs: Vec<(String, BigRational)>,
    /// Constant term
    pub constant: BigRational,
    /// Inequality type
    pub ineq_type: InequalityType,
}

/// Ferrante–Rackoff statistics.
#[derive(Debug, Clone, Default)]
pub struct FerranteRackoffStats {
    /// Number of quantifiers eliminated
    pub quantifiers_eliminated: usize,
    /// Number of interior (interval-midpoint) tests
    pub infinitesimal_tests: usize,
    /// Number of boundary-point tests
    pub boundary_tests: usize,
    /// Number of infinity (±∞) tests
    pub infinity_tests: usize,
}

impl FerranteRackoffEliminator {
    /// Create a new Ferrante–Rackoff eliminator.
    pub fn new() -> Self {
        Self {
            stats: FerranteRackoffStats::default(),
        }
    }

    /// Eliminate an existential quantifier: `∃var. formula(var)`.
    ///
    /// On success returns a quantifier-free formula equivalent to
    /// `∃var. formula` in which `var` does not occur. Returns `Err` for
    /// formulae outside the supported linear-real fragment (soundness is
    /// preserved: no wrong or `var`-containing result is ever returned as
    /// `Ok`).
    pub fn eliminate_exists(
        &mut self,
        var: String,
        formula: TermId,
        tm: &mut TermManager,
    ) -> Result<TermId, String> {
        let x = tm.intern_str(&var);

        // If `x` does not occur, ∃x.φ ≡ φ.
        if !lra::mentions_var(formula, x, tm) {
            self.stats.quantifiers_eliminated += 1;
            return Ok(formula);
        }

        // Ferrante–Rackoff is a dense-order (real) method: the midpoint
        // `(a+b)/2` need not be an integer, so an integer-sorted `x` is
        // unsound. Reject it honestly.
        let real_sort = tm.sorts.real_sort;
        if lra::find_var_sort(formula, x, tm) != Some(real_sort) {
            return Err(
                "ferrante_rackoff: eliminated variable must be of real sort \
                 (use CooperEliminator for integers)"
                    .to_string(),
            );
        }

        // Collect the boundary terms from every atom mentioning `x`.
        let mut atoms = Vec::new();
        lra::collect_x_atoms(formula, x, tm, &mut atoms)?;

        let mut boundaries: Vec<TermId> = Vec::with_capacity(atoms.len());
        for a in &atoms {
            let b = lra::boundary_term(&a.x_coeff, &a.others, &a.constant, tm)
                .ok_or("ferrante_rackoff: coefficient too large to eliminate")?;
            boundaries.push(b);
        }
        boundaries.sort_by_key(|t| t.0);
        boundaries.dedup();

        let x_id = tm.mk_var(&var, real_sort);
        let mut disjuncts: Vec<TermId> = Vec::new();

        // Unbounded intervals: x → -∞ and x → +∞.
        let neg_inf = lra::inf_rewrite(formula, x, false, tm)?;
        disjuncts.push(neg_inf);
        self.stats.infinity_tests += 1;
        let pos_inf = lra::inf_rewrite(formula, x, true, tm)?;
        disjuncts.push(pos_inf);
        self.stats.infinity_tests += 1;

        // Midpoints (a + b)/2 for every ordered pair of boundaries; the
        // diagonal a = b recovers the boundary points themselves.
        let half = lra::mk_real_const(tm, &BigRational::new(BigInt::one(), BigInt::from(2)))
            .ok_or("ferrante_rackoff: internal error building 1/2")?;
        for i in 0..boundaries.len() {
            for j in i..boundaries.len() {
                let sum = tm.mk_add(vec![boundaries[i], boundaries[j]]);
                let mid = tm.mk_mul(vec![half, sum]);
                let mut subst = FxHashMap::default();
                subst.insert(x_id, mid);
                let substituted = tm.substitute(formula, &subst);
                disjuncts.push(tm.simplify(substituted));
                if i == j {
                    self.stats.boundary_tests += 1;
                } else {
                    self.stats.infinitesimal_tests += 1;
                }
            }
        }

        self.stats.quantifiers_eliminated += 1;
        let result = tm.mk_or(disjuncts);
        Ok(tm.simplify(result))
    }

    /// Get statistics.
    pub fn stats(&self) -> &FerranteRackoffStats {
        &self.stats
    }
}

impl Default for FerranteRackoffEliminator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
