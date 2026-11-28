//! `tests`: tests for `maxsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_maxsat_config_default() {
    let config = MaxSatConfig::default();
    assert_eq!(config.max_iterations, 10000);
    assert!(config.minimize_cores);
}

#[test]
fn test_soft_constraint() {
    let mut constraint = SoftConstraint::new(vec![Literal::positive(1)], 10);
    assert_eq!(constraint.weight, 10);
    assert!(constraint.relax_var.is_none());

    constraint.add_relaxation(42);
    assert_eq!(constraint.relax_var, Some(42));
}

#[test]
fn test_maxsat_solver_new() {
    let config = MaxSatConfig::default();
    let solver = MaxSatSolver::new(config);

    assert_eq!(solver.stats.sat_calls, 0);
    assert_eq!(solver.stats.cores_found, 0);
    assert_eq!(solver.stats.iterations, 0);
    assert_eq!(solver.stats.lower_bound, 0);
    assert!(solver.stats.upper_bound.is_none());
}

#[test]
fn test_add_constraints() {
    let config = MaxSatConfig::default();
    let mut solver = MaxSatSolver::new(config);

    // Add hard constraint
    solver.add_hard(vec![Literal::positive(1)]);
    assert_eq!(solver.hard_constraints.len(), 1);

    // Add soft constraint
    solver.add_soft(vec![Literal::positive(2)], 5);
    assert_eq!(solver.soft_constraints.len(), 1);
    assert_eq!(solver.soft_constraints[0].weight, 5);
}

/// Regression test for the audit finding: `calculate_current_cost` used
/// to hardcode `cost = 0` unconditionally, and `extract_model` always
/// returned an empty map. This constructs a problem where satisfying
/// ALL soft constraints is impossible (they directly contradict each
/// other), so the true optimal cost must be strictly positive: the
/// old stub would have wrongly reported `Optimal { cost: 0, .. }`.
#[test]
fn test_maxsat_reports_real_nonzero_cost_when_soft_constraints_conflict() {
    let config = MaxSatConfig {
        max_iterations: 100,
        minimize_cores: true,
        stratify: false,
    };
    let mut solver = MaxSatSolver::new(config);

    // No hard constraints: `v` is completely free.
    // Soft constraints directly contradict each other: "v is true"
    // (weight 3) vs "v is false" (weight 1). Both cannot hold
    // simultaneously, so at least one must be violated; the optimal
    // strategy violates the cheaper one (weight 1), for a true optimal
    // cost of 1.
    let v = solver.new_bool_var();
    solver.add_soft(vec![Literal::positive(v)], 3);
    solver.add_soft(vec![Literal::negative(v)], 1);

    let result = solver.solve();

    match result {
        MaxSatResult::Optimal { cost, model } => {
            assert_eq!(
                cost, 1,
                "optimal cost must reflect the cheaper violated soft constraint"
            );
            assert!(
                !model.is_empty(),
                "model must be a real, non-empty assignment"
            );
        }
        other => panic!("expected Optimal{{cost: 1, ..}}, got {other:?}"),
    }
}

/// Regression test: when all soft constraints CAN be jointly satisfied,
/// the true optimal cost is 0 and the returned model must actually
/// satisfy them (not just claim to via a hardcoded cost).
#[test]
fn test_maxsat_zero_cost_when_all_soft_constraints_satisfiable() {
    let config = MaxSatConfig::default();
    let mut solver = MaxSatSolver::new(config);

    let v1 = solver.new_bool_var();
    let v2 = solver.new_bool_var();
    solver.add_soft(vec![Literal::positive(v1)], 5);
    solver.add_soft(vec![Literal::positive(v2)], 2);

    let result = solver.solve();

    match result {
        MaxSatResult::Optimal { cost, model } => {
            assert_eq!(cost, 0);
            assert_eq!(model.get(&v1), Some(&true));
            assert_eq!(model.get(&v2), Some(&true));
        }
        other => panic!("expected Optimal{{cost: 0, ..}}, got {other:?}"),
    }
}

/// Regression test: hard constraints that are themselves unsatisfiable
/// must be reported as `Unsatisfiable`, independent of any soft
/// constraints.
#[test]
fn test_maxsat_unsat_hard_constraints() {
    let config = MaxSatConfig::default();
    let mut solver = MaxSatSolver::new(config);

    let v1 = solver.new_bool_var();
    let v2 = solver.new_bool_var();
    solver.add_hard(vec![Literal::positive(v1)]);
    solver.add_hard(vec![Literal::negative(v1)]);
    solver.add_soft(vec![Literal::positive(v2)], 10);

    let result = solver.solve();
    assert!(matches!(result, MaxSatResult::Unsatisfiable));
}
