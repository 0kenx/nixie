// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. Inert data types
// whose only consumer would be a sound projection-based explain path. The current
// multivariate conflict certifier (solver::decide::certify_sign_conflict) returns
// plain Vec<Literal> clauses, so these wrappers have no consumer yet; wire in
// lockstep with a future certified single-cell explain engine.
//! Theory lemma interface for NLSAT.
//!
//! This module provides structures for theory lemmas that explain
//! theory conflicts and propagations.
//!

//! Reference: Z3's `nlsat/nlsat_explain.h`
#[cfg(test)]
mod tests {}
