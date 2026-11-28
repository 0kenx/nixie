//! `Simplex`: the explain half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Simplex {
    /// Explain why a conflict occurred using Farkas lemma
    ///
    /// When a basic variable x_i violates its bounds and no pivot is possible,
    /// we can derive a conflict clause from the bounds of all involved variables.
    ///
    /// For x_i = c + sum(a_j * x_j):
    /// - If x_i < lower(x_i), we need to explain why x_i can't reach its lower bound
    /// - If x_i > upper(x_i), we need to explain why x_i can't decrease to its upper bound
    ///
    /// The conflict clause contains the reasons for all the bounds that prevent a pivot.
    pub(crate) fn explain_conflict(&self, basic_var: VarId, bound: &Bound) -> Vec<u32> {
        let mut reasons: Vec<u32> = Vec::new();
        // Every antecedent of the violated bound (primary + auxiliary), so a
        // propagated bound contributes all of the reasons that derived it.
        let push_all = |b: &Bound, reasons: &mut Vec<u32>| {
            for r in b.all_reasons() {
                if !reasons.contains(&r) {
                    reasons.push(r);
                }
            }
        };
        push_all(bound, &mut reasons);
        let expr = match self.row_lin_view(basic_var) {
            Some(e) => e,
            None => return reasons,
        };
        for (var, coef) in &expr.terms {
            let var_idx = *var as usize;
            match bound.kind {
                BoundType::Lower => {
                    if *coef > Rational64::zero()
                        && let Some(hi) = &self.upper[var_idx]
                    {
                        push_all(hi, &mut reasons);
                    } else if *coef < Rational64::zero()
                        && let Some(lo) = &self.lower[var_idx]
                    {
                        push_all(lo, &mut reasons);
                    }
                }
                BoundType::Upper => {
                    if *coef > Rational64::zero()
                        && let Some(lo) = &self.lower[var_idx]
                    {
                        push_all(lo, &mut reasons);
                    } else if *coef < Rational64::zero()
                        && let Some(hi) = &self.upper[var_idx]
                    {
                        push_all(hi, &mut reasons);
                    }
                }
                _ => {}
            }
        }
        reasons
    }
}
