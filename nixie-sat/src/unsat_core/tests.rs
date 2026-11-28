//! `tests`: tests for `unsat_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_unsat_core_extraction() {
    // Create a simple UNSAT formula
    // (x1) /\ (~x1)
    let clauses = vec![vec![Lit::pos(Var::new(0))], vec![Lit::neg(Var::new(0))]];

    let core = UnsatCore::extract(&clauses);
    assert!(core.is_some());
    let core = core.expect("UNSAT formula must have core");
    // Core should be non-empty for UNSAT formula
    assert!(!core.is_empty());
    // Core should not exceed original clause count
    assert!(core.len() <= clauses.len());
}

#[test]
fn test_unsat_core_with_redundant_clauses() {
    // (x1) /\ (~x1) /\ (x2)
    // The third clause is redundant for UNSAT
    let clauses = vec![
        vec![Lit::pos(Var::new(0))],
        vec![Lit::neg(Var::new(0))],
        vec![Lit::pos(Var::new(1))],
    ];

    let core = UnsatCore::extract(&clauses);
    assert!(core.is_some());
    let core = core.expect("UNSAT formula must have core");

    // Core should not include the redundant clause
    assert!(core.len() <= 2);
}

#[test]
fn test_minimize_deletion() {
    // Create formula: (x1) /\ (~x1) /\ (x2 v x3) /\ (~x2 v ~x3)
    let clauses = vec![
        vec![Lit::pos(Var::new(0))], // Essential
        vec![Lit::neg(Var::new(0))], // Essential
        vec![Lit::pos(Var::new(1)), Lit::pos(Var::new(2))],
        vec![Lit::neg(Var::new(1)), Lit::neg(Var::new(2))],
    ];

    // Start with all clauses as initial core
    let initial_core = vec![0, 1, 2, 3];

    let minimized = UnsatCore::minimize(&clauses, &initial_core);

    // Should contain at least the essential conflict
    assert!(minimized.contains(&0));
    assert!(minimized.contains(&1));
}

#[test]
fn test_is_unsat() {
    let clauses = vec![vec![Lit::pos(Var::new(0))], vec![Lit::neg(Var::new(0))]];

    assert!(UnsatCore::is_unsat(&clauses, &[0, 1]));
    assert!(!UnsatCore::is_unsat(&clauses, &[0]));
    assert!(!UnsatCore::is_unsat(&clauses, &[1]));
}

#[test]
fn test_reduction_ratio() {
    assert!((UnsatCore::reduction_ratio(100, 50) - 0.5).abs() < 1e-6);
    assert!((UnsatCore::reduction_ratio(100, 10) - 0.9).abs() < 1e-6);
    assert!((UnsatCore::reduction_ratio(100, 100) - 0.0).abs() < 1e-6);
}

#[test]
fn test_sat_formula_no_core() {
    // SAT formula: (x1 v x2)
    let clauses = vec![vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]];

    let core = UnsatCore::extract(&clauses);
    assert!(core.is_none()); // SAT formula has no UNSAT core
}
