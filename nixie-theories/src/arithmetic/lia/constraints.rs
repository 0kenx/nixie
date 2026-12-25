//! Constraint addition methods for LIA solver

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
use super::super::simplex::LinExpr;
use super::types::LiaSolver;
#[cfg(not(feature = "std"))]
use crate::prelude::*;
use num_rational::Rational64;

impl LiaSolver {
    /// Add a linear constraint: expr <= 0
    pub fn add_le(&mut self, expr: LinExpr, reason: u32) {
        self.simplex.add_le(expr, reason);
    }

    /// Add a linear constraint: expr >= 0
    pub fn add_ge(&mut self, expr: LinExpr, reason: u32) {
        self.simplex.add_ge(expr, reason);
    }

    /// Add an equality constraint: expr = 0
    ///
    /// For integer constraints, we check GCD-based infeasibility:
    /// If all coefficients share a common GCD that doesn't divide the constant,
    /// the constraint is infeasible over integers.
    ///
    /// Example: 2x + 2y = 7 is infeasible because gcd(2,2) = 2 doesn't divide 7.
    pub fn add_eq(&mut self, expr: LinExpr, reason: u32) {
        // Check for GCD-based infeasibility before adding the constraint
        // Extract integer coefficients from the expression
        let coeffs: Vec<i64> = expr
            .terms
            .iter()
            .filter_map(|(_, c)| {
                // Check if coefficient is an integer (denominator is 1)
                if c.denom() == &1 {
                    Some(*c.numer())
                } else {
                    None
                }
            })
            .collect();

        // A non-integer constant in an integer equation cannot be satisfied:
        // mark the problem infeasible (x >= 1 and x <= 0 for some variable).
        if expr.constant.denom() != &1 {
            if let Some(&(var, _)) = expr.terms.first() {
                self.simplex
                    .set_lower(var, Rational64::from_integer(1), reason);
                self.simplex
                    .set_upper(var, Rational64::from_integer(0), reason);
            }
            return;
        }

        // The negated right-hand side.  At `i64::MIN` it is 2^63, which no
        // `i64` holds; the GCD check is an accelerator that can only ever
        // find a refutation, so without a representable `rhs` the equation is
        // asserted as it stands rather than the negation overflowing.
        let rhs = i64::try_from(-i128::from(*expr.constant.numer())).ok();

        // Only check GCD infeasibility if all coefficients are integers
        if let Some(rhs) = rhs
            && !coeffs.is_empty()
            && coeffs.len() == expr.terms.len()
            && Self::check_gcd_infeasibility(&coeffs, rhs)
        {
            // Constraint is GCD-infeasible!
            // Add contradictory constraints to make the problem infeasible
            // This is the standard way to signal infeasibility in incremental solvers
            if let Some(&(var, _)) = expr.terms.first() {
                // Add x >= 1 and x <= 0, which is clearly infeasible
                self.simplex
                    .set_lower(var, Rational64::from_integer(1), reason);
                self.simplex
                    .set_upper(var, Rational64::from_integer(0), reason);
            }
            return;
        }

        // No GCD infeasibility detected, add the constraint normally
        self.simplex.add_eq(expr, reason);
    }
}
