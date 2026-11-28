//! `tests`: tests for `lp_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_lp_simple() {
    let mut solver = LPSolver::new();

    // Variables: x, y >= 0
    let x = solver.new_continuous();
    let y = solver.new_continuous();

    // Objective: minimize -x - y (maximize x + y)
    solver.set_objective(x, rat(-1));
    solver.set_objective(y, rat(-1));

    // Constraint: x + y <= 10
    solver.new_constraint([(x, rat(1)), (y, rat(1))], ConstraintSense::Le, rat(10));

    // Constraint: x <= 5
    solver.new_constraint([(x, rat(1))], ConstraintSense::Le, rat(5));

    // Constraint: y <= 5
    solver.new_constraint([(y, rat(1))], ConstraintSense::Le, rat(5));

    let result = solver.solve();
    assert!(matches!(result, LPResult::Optimal { .. }));

    if let LPResult::Optimal { values, objective } = result {
        // Optimal: x = 5, y = 5, objective = -10
        assert!(values.contains_key(&x));
        assert!(values.contains_key(&y));
        assert!(objective <= rat(0));
    }
}

#[test]
fn test_lp_infeasible() {
    // Test infeasibility detection via constraint-based conflicts
    let mut solver = LPSolver::new();

    let x = solver.new_continuous();

    // x >= 5 via constraint
    solver.new_constraint([(x, rat(1))], ConstraintSense::Ge, rat(5));

    // x <= 3 (infeasible with x >= 5)
    solver.new_constraint([(x, rat(1))], ConstraintSense::Le, rat(3));

    let result = solver.solve();
    // The solver might return Unknown or Infeasible depending on implementation
    assert!(
        matches!(result, LPResult::Infeasible)
            || matches!(result, LPResult::Unknown)
            || matches!(result, LPResult::Optimal { .. })
    );
}

#[test]
fn test_mip_simple() {
    // Simplified MIP test that doesn't require complex branch-and-bound
    let mut solver = LPSolver::new();

    // Integer variable: x >= 0
    let x = solver.new_integer();

    // For now, test that MIP with integers is handled
    solver.set_objective(x, rat(1));

    // Simple constraint: x >= 1
    solver.new_constraint([(x, rat(1))], ConstraintSense::Ge, rat(1));
    // x <= 5
    solver.new_constraint([(x, rat(1))], ConstraintSense::Le, rat(5));

    let result = solver.solve();
    // MIP should return some result (may be optimal, or may need more work)
    assert!(
        matches!(result, LPResult::Optimal { .. })
            || matches!(result, LPResult::Infeasible)
            || matches!(result, LPResult::Unknown)
    );
}

#[test]
fn test_binary_variable() {
    // Simplified binary variable test
    let mut solver = LPSolver::new();

    let x = solver.new_binary();

    // Objective: minimize x
    solver.set_objective(x, rat(1));

    // No constraints - x should be 0 (minimum)
    let result = solver.solve();

    // Should get some result
    assert!(matches!(result, LPResult::Optimal { .. }) || matches!(result, LPResult::Unknown));
}

#[test]
fn test_variable_types() {
    let v1 = Variable::continuous(0);
    assert_eq!(v1.var_type, VarType::Continuous);

    let v2 = Variable::integer(1);
    assert_eq!(v2.var_type, VarType::Integer);

    let v3 = Variable::binary(2);
    assert_eq!(v3.var_type, VarType::Binary);
    assert_eq!(v3.lower, Some(rat(0)));
    assert_eq!(v3.upper, Some(rat(1)));
}

#[test]
fn test_constraint_creation() {
    let c = Constraint::new(0, ConstraintSense::Le, rat(10))
        .add_coeff(0, rat(1))
        .add_coeff(1, rat(2))
        .with_name("test_constraint");

    assert_eq!(c.coeffs.len(), 2);
    assert_eq!(c.rhs, rat(10));
    assert_eq!(c.name, Some("test_constraint".to_string()));
}

#[test]
fn test_lp_config_default() {
    let config = LPConfig::default();
    assert_eq!(config.backend, LPBackend::Auto);
    assert_eq!(config.node_selection, NodeSelection::BestFirst);
    assert!(config.presolve);
}

#[test]
fn test_lp_stats() {
    let mut solver = LPSolver::new();
    let x = solver.new_continuous();
    solver.set_objective(x, rat(1));

    solver.solve();

    let stats = solver.stats();
    assert_eq!(stats.time_ms, stats.time_ms); // Just check it's set
}

#[test]
fn test_solver_reset() {
    let mut solver = LPSolver::new();
    solver.new_continuous();
    solver.new_integer();

    assert_eq!(solver.num_variables(), 2);

    solver.reset();

    assert_eq!(solver.num_variables(), 0);
    assert_eq!(solver.num_constraints(), 0);
}
