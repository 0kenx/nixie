// NLSAT status (0.3.0): pub(crate), retained-unwired. Its top-level
// `explain_theory_conflict`/`explain_var_constraint` assemble a lemma from every
// atom sharing a variable, which is UNSOUND (such atoms are frequently jointly
// satisfiable, so the lemma can turn SAT into wrong UNSAT). Multivariate theory
// conflicts are instead certified soundly by the model-based sign-abstraction
// single-cell certifier in `solver::decide::certify_sign_conflict`. The reusable
// CAD building blocks here (project / resultant / leading_coefficient) are kept
// for a future certified single-cell projection lemma; do NOT wire the top-level
// assembly as-is.
//! Conflict explanation for NLSAT.
//!
//! This module provides explanation generation for conflicts in the NLSAT solver.
//! When a conflict is detected (either propositional or theory-level), we need
//! to generate a learned clause that explains why the conflict occurred.
//!
//! The key components are:
//! - **Resolution-based explanation**: Standard CDCL resolution for propositional conflicts
//! - **Theory explanation**: CAD-based explanation for polynomial constraint conflicts
//! - **Projection**: Computing projections for CAD explanation
//!
//! Reference: Z3's `nlsat/nlsat_explain.cpp`

#[cfg(test)]
mod tests {}
