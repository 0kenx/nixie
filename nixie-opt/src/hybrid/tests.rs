//! `tests`: tests for `hybrid`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::maxsat::SoftId;
use nixie_sat::Lit;

#[test]
fn test_hybrid_solver_new() {
    let solver = HybridSolver::new();
    assert_eq!(*solver.best_cost(), Weight::Infinite);
    assert!(!solver.stats().used_exact);
}

#[test]
fn test_hybrid_simple() {
    let mut solver = HybridSolver::new();

    // Add soft clauses
    solver.add_soft(SoftClause::new(
        SoftId(0),
        [Lit::from_dimacs(1)],
        Weight::from(1),
    ));
    solver.add_soft(SoftClause::new(
        SoftId(1),
        [Lit::from_dimacs(-1)],
        Weight::from(1),
    ));

    let result = solver.solve();
    assert!(result.is_ok());

    // Should find a solution with cost 1
    assert_eq!(*solver.best_cost(), Weight::from(1));
}

#[test]
fn test_hybrid_config() {
    let config = HybridConfig {
        sls_max_iterations: 1000,
        strategy: HybridStrategy::SlsGuided,
        ..Default::default()
    };

    let solver = HybridSolver::with_config(config);
    assert_eq!(solver.config.sls_max_iterations, 1000);
    assert_eq!(solver.config.strategy, HybridStrategy::SlsGuided);
}
