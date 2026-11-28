//! `tests`: tests for `dual_simplex`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_dual_simplex_creation() {
    let solver = DualSimplexSolver::new(3, 2);
    assert_eq!(solver.stats.iterations, 0);
}

#[test]
fn test_is_dual_feasible() {
    let solver = DualSimplexSolver::new(2, 1);
    assert!(solver.is_dual_feasible());
}
