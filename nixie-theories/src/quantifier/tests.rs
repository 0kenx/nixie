//! `tests`: tests for `quantifier`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_quantifier_solver_new() {
    let solver = QuantifierSolver::new();
    assert_eq!(solver.num_quantifiers(), 0);
    assert!(!solver.has_quantifiers());
}

#[test]
fn test_quantifier_config_default() {
    let config = QuantifierConfig::default();
    assert!(config.enable_ematch);
    assert!(config.enable_mbqi);
    assert_eq!(config.eagerness, 5);
}

#[test]
fn test_quantifier_solver_push_pop() {
    let mut solver = QuantifierSolver::new();

    solver.push();
    // Add would need a TermManager
    solver.pop();

    assert_eq!(solver.num_quantifiers(), 0);
}

#[test]
fn test_quantifier_solver_reset() {
    let mut solver = QuantifierSolver::new();
    let mut manager = TermManager::new();

    // Create a ground term and collect it
    let one = manager.mk_int(1);
    solver.collect_ground_terms(one, &manager);
    solver.reset();

    assert!(solver.ground_collector.is_empty());
}

#[test]
fn test_quantifier_solver_stats() {
    let solver = QuantifierSolver::new();
    let stats = solver.stats();

    assert_eq!(stats.num_quantifiers, 0);
    assert_eq!(stats.total_instantiations, 0);
}

#[test]
fn test_theory_trait() {
    let mut solver = QuantifierSolver::new();

    assert_eq!(solver.name(), "Quantifier");

    solver.push();
    solver.pop();

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}
