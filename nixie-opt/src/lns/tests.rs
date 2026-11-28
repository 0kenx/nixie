//! `tests`: tests for `lns`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_assignment() {
    let mut assignment = Assignment::new();
    assert!(assignment.is_empty());

    assignment.assign(1, true);
    assignment.assign(2, false);
    assignment.assign(3, true);

    assert_eq!(assignment.len(), 3);
    assert_eq!(assignment.get(1), Some(true));
    assert_eq!(assignment.get(2), Some(false));
    assert_eq!(assignment.get(3), Some(true));
    assert_eq!(assignment.get(4), None);

    assignment.unassign(2);
    assert_eq!(assignment.len(), 2);
    assert_eq!(assignment.get(2), None);
}

#[test]
fn test_destroy_random() {
    let mut operator = NeighborhoodOperator::new(NeighborhoodOp::Random, 42);
    let mut assignment = Assignment::new();

    for i in 1..=10 {
        assignment.assign(i, i % 2 == 0);
    }

    let destroyed = operator.destroy(&mut assignment, 0.3);
    assert_eq!(destroyed.len(), 3); // 30% of 10
    assert_eq!(assignment.len(), 7); // 7 remaining
}

/// `OPT-LNS-DESTROY-STUB` regression: with violation weights supplied,
/// `ViolationBased` destruction must actually prefer the
/// highest-weighted (most-violated) variables, not fall back to
/// uniform random selection like the old stub did.
#[test]
fn test_destroy_violation_based_prefers_high_weight_vars() {
    let mut operator = NeighborhoodOperator::new(NeighborhoodOp::ViolationBased, 7);
    let mut assignment = Assignment::new();
    for i in 1..=10 {
        assignment.assign(i, true);
    }

    // Variables 1..=3 appear in violated constraints (high weight);
    // the rest do not (default weight 0).
    let mut weights: VariableWeights = VariableWeights::default();
    weights.insert(1, 10.0);
    weights.insert(2, 9.0);
    weights.insert(3, 8.0);
    operator.set_violation_weights(weights);

    let destroyed = operator.destroy(&mut assignment, 0.3);
    assert_eq!(destroyed.len(), 3); // 30% of 10
    assert_eq!(
        destroyed,
        [1u32, 2, 3].into_iter().collect::<HashSet<_>>(),
        "violation-based destruction must select the highest-weighted \
             (most-violated) variables, not a random subset"
    );
}

/// `OPT-LNS-DESTROY-STUB` regression: same guarantee for
/// `ObjectiveBased` destruction using objective-impact weights.
#[test]
fn test_destroy_objective_based_prefers_high_weight_vars() {
    let mut operator = NeighborhoodOperator::new(NeighborhoodOp::ObjectiveBased, 7);
    let mut assignment = Assignment::new();
    for i in 1..=10 {
        assignment.assign(i, true);
    }

    // Variables 8..=10 have the highest objective impact.
    let mut weights: VariableWeights = VariableWeights::default();
    weights.insert(8, 5.0);
    weights.insert(9, 6.0);
    weights.insert(10, 7.0);
    operator.set_objective_weights(weights);

    let destroyed = operator.destroy(&mut assignment, 0.3);
    assert_eq!(destroyed.len(), 3);
    assert_eq!(
        destroyed,
        [8u32, 9, 10].into_iter().collect::<HashSet<_>>(),
        "objective-based destruction must select the highest-impact \
             variables, not a random subset"
    );
}

/// Without any weights supplied, violation/objective-based destruction
/// must explicitly fall back to (documented) random selection rather
/// than panicking or destroying nothing.
#[test]
fn test_destroy_violation_based_falls_back_to_random_when_no_weights() {
    let mut operator = NeighborhoodOperator::new(NeighborhoodOp::ViolationBased, 42);
    let mut assignment = Assignment::new();
    for i in 1..=10 {
        assignment.assign(i, true);
    }

    let destroyed = operator.destroy(&mut assignment, 0.3);
    assert_eq!(destroyed.len(), 3);
    assert_eq!(assignment.len(), 7);
}

#[test]
fn test_destroy_block() {
    let mut operator = NeighborhoodOperator::new(NeighborhoodOp::BlockBased, 42);
    let mut assignment = Assignment::new();

    for i in 1..=10 {
        assignment.assign(i, true);
    }

    let destroyed = operator.destroy(&mut assignment, 0.4);
    assert_eq!(destroyed.len(), 4); // 40% of 10
    assert_eq!(assignment.len(), 6);
}

#[test]
fn test_restart_manager_static() {
    let mut manager = RestartManager::new(RestartStrategy::Static, 5);

    for _ in 0..4 {
        manager.record_iteration(false);
        assert!(!manager.should_restart());
    }

    manager.record_iteration(false);
    assert!(manager.should_restart()); // 5th non-improving iteration
    assert_eq!(manager.restart_count(), 1);
}

#[test]
fn test_restart_manager_with_improvement() {
    let mut manager = RestartManager::new(RestartStrategy::Static, 5);

    manager.record_iteration(false);
    manager.record_iteration(false);
    manager.record_iteration(true); // Improvement resets counter
    manager.record_iteration(false);
    manager.record_iteration(false);

    assert!(!manager.should_restart()); // Only 2 since last improvement
}

#[test]
fn test_luby_sequence() {
    let manager = RestartManager::new(RestartStrategy::Luby, 1);

    // First few Luby values: 1, 1, 2, 1, 1, 2, 4, 1, ...
    assert_eq!(manager.luby_sequence(0), 1);
    assert_eq!(manager.luby_sequence(1), 1);
    assert_eq!(manager.luby_sequence(2), 2);
    assert_eq!(manager.luby_sequence(3), 1);
    assert_eq!(manager.luby_sequence(4), 1);
    assert_eq!(manager.luby_sequence(5), 2);
    assert_eq!(manager.luby_sequence(6), 4);
    assert_eq!(manager.luby_sequence(7), 1);
}

#[test]
fn test_lns_solver_basic() {
    let mut solver = LnsSolver::new();

    let mut initial = Assignment::new();
    for i in 1..=5 {
        initial.assign(i, true);
    }

    solver.initialize(initial);
    assert!(solver.best_assignment().is_some());
    assert_eq!(
        solver
            .best_assignment()
            .expect("test operation should succeed")
            .len(),
        5
    );
}

#[test]
fn test_lns_iterations() {
    let config = LnsConfig {
        max_iterations: 10,
        destroy_ratio: 0.3,
        ..Default::default()
    };

    let mut solver = LnsSolver::with_config(config);

    let mut initial = Assignment::new();
    for i in 1..=10 {
        initial.assign(i, true);
    }

    solver.initialize(initial);

    for _ in 0..5 {
        let _ = solver.iterate();
    }

    assert_eq!(solver.stats().iterations, 5);
    assert_eq!(solver.stats().destroy_ops, 5);
    assert_eq!(solver.stats().repair_ops, 5);
}

#[test]
fn test_adaptive_destroy_ratio() {
    let config = LnsConfig {
        adaptive_destroy: true,
        destroy_ratio: 0.2,
        ..Default::default()
    };

    let solver = LnsSolver::with_config(config);
    assert!(solver.config.adaptive_destroy);
}

#[test]
fn test_lns_limits() {
    let config = LnsConfig {
        max_iterations: 5,
        max_restarts: 2,
        ..Default::default()
    };

    let mut solver = LnsSolver::with_config(config);
    let initial = Assignment::new();
    solver.initialize(initial);

    for _ in 0..10 {
        if solver.at_iteration_limit() {
            break;
        }
        let _ = solver.iterate();
    }

    assert!(solver.at_iteration_limit());
    assert_eq!(solver.stats().iterations, 5);
}
