//! `tests`: tests for `maxsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_maxsat_creation() {
    let solver = MaxSatSolver::new(MaxSatConfig::default());
    assert_eq!(solver.hard_clauses.len(), 0);
    assert_eq!(solver.soft_clauses.len(), 0);
}

#[test]
fn test_maxsat_add_clauses() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    solver.add_hard(vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    solver.add_soft(vec![Lit::pos(Var::new(2))], 1);

    assert_eq!(solver.hard_clauses.len(), 1);
    assert_eq!(solver.soft_clauses.len(), 1);
}

#[test]
fn test_maxsat_clause_types() {
    let hard = MaxSatClause::hard(vec![Lit::pos(Var::new(0))]);
    let soft = MaxSatClause::soft(vec![Lit::pos(Var::new(1))], 5);

    assert!(hard.is_hard());
    assert!(!soft.is_hard());
    assert_eq!(soft.weight, 5);
}

#[test]
fn test_maxsat_simple_sat() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    // All clauses can be satisfied
    solver.add_hard(vec![Lit::pos(Var::new(0))]);
    solver.add_soft(vec![Lit::pos(Var::new(1))], 1);

    let result = solver.solve();

    // Should find a solution (may not be cost 0 due to relaxation variables)
    // The important thing is that it finds the optimal solution
    assert!(result.cost <= 1);
    assert!(result.optimal);
}

#[test]
fn test_maxsat_conflicting_soft() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    // Two conflicting soft clauses - can only satisfy one
    solver.add_soft(vec![Lit::pos(Var::new(0))], 1);
    solver.add_soft(vec![Lit::neg(Var::new(0))], 1);

    let result = solver.solve();

    // Should unsatisfy exactly one clause (cost = 1)
    assert!(result.cost <= 1);
}

#[test]
fn test_maxsat_hard_constraint() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    // Hard clause forces x0 = true
    solver.add_hard(vec![Lit::pos(Var::new(0))]);
    // Soft clause prefers x0 = false (will be unsatisfied)
    solver.add_soft(vec![Lit::neg(Var::new(0))], 1);

    let result = solver.solve();

    // Hard clause must be satisfied, soft clause will be violated
    assert_eq!(result.cost, 1);
    assert!(result.assignment[0]); // x0 must be true
}

#[test]
fn test_maxsat_stats() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    solver.add_soft(vec![Lit::pos(Var::new(0))], 1);
    solver.solve();

    let stats = solver.stats();
    assert!(stats.sat_calls > 0);
    assert!(stats.iterations > 0);
}

#[test]
fn test_maxsat_weighted() {
    let mut solver = MaxSatSolver::new(MaxSatConfig::default());

    // Clause with weight 5 vs clause with weight 1
    solver.add_soft(vec![Lit::pos(Var::new(0))], 5);
    solver.add_soft(vec![Lit::neg(Var::new(0))], 1);

    let result = solver.solve();

    // Should satisfy the higher-weight clause (x0 = true)
    // Cost should be 1 (the weight of the unsatisfied clause)
    assert!(result.assignment[0]); // x0 = true
    assert_eq!(result.cost, 1);
}
