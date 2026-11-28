//! `tests`: tests for `rc2`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_rc2_solver_new() {
    let solver = Rc2Solver::new();
    assert_eq!(solver.stats().sat_calls, 0);
    assert!(solver.cost().is_zero());
}

#[test]
fn test_rc2_simple() {
    let mut solver = Rc2Solver::new();

    // Add hard clauses: (1 ∨ 2)
    solver.add_hard([Lit::from_dimacs(1), Lit::from_dimacs(2)]);

    // Add soft clauses with weight 1 each
    solver.add_soft(SoftId(0), [Lit::from_dimacs(-1)], Weight::from(1)); // Prefer ¬1
    solver.add_soft(SoftId(1), [Lit::from_dimacs(-2)], Weight::from(1)); // Prefer ¬2

    let result = solver.solve();
    assert!(result.is_ok());

    // Should have cost 1 (one soft clause must be violated)
    assert_eq!(*solver.cost(), Weight::from(1));
}

#[test]
fn test_rc2_weighted() {
    let config = Rc2Config {
        max_iterations: 1000,
        incremental: true,
        stratified: false, // Use non-stratified for now
        encoding: CardinalityEncoding::Totalizer,
    };
    let mut solver = Rc2Solver::with_config(config);

    // Add soft clauses with different weights
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(5));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(3));
    solver.add_soft(SoftId(2), [Lit::from_dimacs(3)], Weight::from(1));

    // Hard constraint: at most one can be true
    solver.add_hard([Lit::from_dimacs(-1), Lit::from_dimacs(-2)]);
    solver.add_hard([Lit::from_dimacs(-1), Lit::from_dimacs(-3)]);
    solver.add_hard([Lit::from_dimacs(-2), Lit::from_dimacs(-3)]);

    let result = solver.solve();
    assert!(result.is_ok(), "Solve failed: {:?}", result);

    // Should satisfy the clause with weight 5, violating the others (cost = 3 + 1 = 4)
    let cost = solver.cost();
    assert_eq!(*cost, Weight::from(4), "Expected cost 4, got {:?}", cost);
}

#[test]
fn test_rc2_config() {
    let config = Rc2Config {
        max_iterations: 1000,
        incremental: true,
        stratified: false,
        encoding: CardinalityEncoding::Sorted,
    };

    let solver = Rc2Solver::with_config(config);
    assert_eq!(solver.config.max_iterations, 1000);
    assert!(!solver.config.stratified);
}
