//! `tests`: tests for `ihs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_ihs_solver_new() {
    let solver = IhsSolver::new();
    assert_eq!(solver.stats().sat_calls, 0);
    assert_eq!(*solver.best_cost(), Weight::Infinite);
}

#[test]
fn test_ihs_config() {
    let config = IhsConfig {
        max_iterations: 5000,
        minimize_cores: false,
        disjoint_cores: false,
    };

    let solver = IhsSolver::with_config(config);
    assert_eq!(solver.config.max_iterations, 5000);
    assert!(!solver.config.minimize_cores);
}

#[test]
fn test_ihs_simple() {
    let mut solver = IhsSolver::new();

    // Add soft clauses
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(-1)], Weight::from(1));

    let result = solver.solve();
    assert!(result.is_ok(), "Solve failed: {:?}", result);

    // Should have cost 1 (one clause must be violated)
    assert_eq!(*solver.best_cost(), Weight::from(1));
}

#[test]
fn test_ihs_weighted() {
    let mut solver = IhsSolver::new();

    // Add hard clauses: (1 ∨ 2)
    solver.add_hard([Lit::from_dimacs(1), Lit::from_dimacs(2)]);

    // Add soft clauses with different weights
    solver.add_soft(SoftId(0), [Lit::from_dimacs(-1)], Weight::from(5));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(-2)], Weight::from(1));

    let result = solver.solve();
    assert!(result.is_ok());

    // Should violate the clause with weight 1 (cheaper)
    assert_eq!(*solver.best_cost(), Weight::from(1));
}
