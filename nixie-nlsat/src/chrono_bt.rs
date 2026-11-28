// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired. NLSAT's
// backtrack already resets the entire arithmetic model on every conflict, so
// chronological backtracking could only help the propositional layer while the
// arithmetic layer is rebuilt regardless; low value until incremental
// arithmetic backtracking exists.
//! Chronological backtracking support.
//!
//! Modern SAT solvers use chronological backtracking instead of always
//! backtracking to the assertion level. This can improve performance by
//! avoiding unnecessary work.
//!
//! Reference: "Chronological Backtracking" by Nadel & Ryvchin (SAT 2018)

#[cfg(test)]
mod tests {}
