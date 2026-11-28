// NLSAT status (0.3.0): pub(crate), retained-unwired. The solver's theory
// evaluation is now memoized directly by the (previously dead) atom-keyed
// `NlsatSolver::eval_cache` field, wired into `theory_propagate` (see
// `solver::propagate` and the `eval_cache_hits` statistic); that atom-level
// cache is sufficient and cheaper than fingerprinting. This more elaborate
// LRU/sign-pattern engine is kept as a superseded alternative for a future
// pattern-caching path and is not currently instantiated by the solver.
//! Advanced polynomial evaluation cache and sign pattern memoization.
//!
//! This module provides high-performance caching for polynomial evaluations
//! and sign patterns, significantly improving solver performance on large
//! problems with repeated constraint evaluations.
//!
//! Key features:
//! - **Polynomial Evaluation Cache**: Cache polynomial values under specific assignments
//! - **Sign Pattern Memoization**: Cache sign patterns for sets of polynomials
//! - **LRU Eviction**: Automatically evict old entries when cache is full
//! - **Hash-based Indexing**: Fast O(1) lookup using polynomial fingerprints
//!

//! Reference: Z3's caching strategies in nlsat_evaluator and theory solvers
#[cfg(test)]
mod tests {}
