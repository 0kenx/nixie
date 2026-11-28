//! `tests`: tests for `optimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_objective_builder() {
    let mut builder = ObjectiveBuilder::new();
    let x: VarId = 0;
    let y: VarId = 1;

    builder.add_term(x, Rational64::from_integer(2));
    builder.add_term(y, Rational64::from_integer(3));
    builder.add_constant(Rational64::from_integer(-5));

    let obj = builder.maximize();

    assert!(matches!(obj, Objective::Maximize(_)));
}

#[test]
fn test_optimizer_basic() {
    let mut opt = LraOptimizer::new();

    let x = opt.new_var();
    let y = opt.new_var();

    // x >= 0
    let mut expr1 = LinExpr::new();
    expr1.add_term(x, Rational64::one());
    opt.add_ge(expr1, 0);

    // y >= 0
    let mut expr2 = LinExpr::new();
    expr2.add_term(y, Rational64::one());
    opt.add_ge(expr2, 0);

    // x + y <= 10
    let mut expr3 = LinExpr::new();
    expr3.add_term(x, Rational64::one());
    expr3.add_term(y, Rational64::one());
    expr3.add_constant(-Rational64::from_integer(10));
    opt.add_le(expr3, 0);

    // Maximize x + 2y
    let mut obj_expr = LinExpr::new();
    obj_expr.add_term(x, Rational64::one());
    obj_expr.add_term(y, Rational64::from_integer(2));

    opt.set_objective(Objective::Maximize(obj_expr));

    let result = opt.optimize().expect("optimization should succeed");

    assert!(matches!(result, OptResult::Optimal(_) | OptResult::Unknown));
}

#[test]
fn test_opt_model() {
    let mut model = OptModel::new();

    let x = model.new_var();
    let y = model.new_var();

    // Set bounds: 0 <= x, y <= 10
    model.set_bounds(
        x,
        Some(Rational64::zero()),
        Some(Rational64::from_integer(10)),
    );
    model.set_bounds(
        y,
        Some(Rational64::zero()),
        Some(Rational64::from_integer(10)),
    );

    // x + y <= 8
    let mut constraint = LinExpr::new();
    constraint.add_term(x, Rational64::one());
    constraint.add_term(y, Rational64::one());
    constraint.add_constant(-Rational64::from_integer(8));
    model.add_constraint(constraint, ConstraintSense::Le);

    // Maximize 3x + 4y
    let mut obj = ObjectiveBuilder::new();
    obj.add_term(x, Rational64::from_integer(3));
    obj.add_term(y, Rational64::from_integer(4));
    model.set_objective(obj.maximize());

    let result = model.optimize().expect("should optimize");

    assert!(matches!(result, OptResult::Optimal(_) | OptResult::Unknown));
}

#[test]
fn test_infeasible_model() {
    let mut model = OptModel::new();

    let x = model.new_var();

    // x >= 10
    let mut expr1 = LinExpr::new();
    expr1.add_term(x, Rational64::one());
    expr1.add_constant(-Rational64::from_integer(10));
    model.add_constraint(expr1, ConstraintSense::Ge);

    // x <= 5 (contradicts x >= 10)
    let mut expr2 = LinExpr::new();
    expr2.add_term(x, Rational64::one());
    expr2.add_constant(-Rational64::from_integer(5));
    model.add_constraint(expr2, ConstraintSense::Le);

    let result = model.optimize().expect("should return infeasible");

    assert!(matches!(result, OptResult::Infeasible));
}

// ======== Optimization correctness tests ========

/// Maximize 3x + 4y subject to: x + y <= 8, x >= 0, y >= 0.
/// Optimal: y = 8, x = 0 → value = 32.
#[test]
fn test_maximize_correct_value() {
    let mut model = OptModel::new();
    let x = model.new_var();
    let y = model.new_var();

    // x >= 0
    model.set_bounds(x, Some(Rational64::zero()), None);
    // y >= 0
    model.set_bounds(y, Some(Rational64::zero()), None);
    // x + y <= 8
    let mut c = LinExpr::new();
    c.add_term(x, Rational64::one());
    c.add_term(y, Rational64::one());
    c.add_constant(-Rational64::from_integer(8));
    model.add_constraint(c, ConstraintSense::Le);

    // Maximize 3x + 4y
    let mut obj = ObjectiveBuilder::new();
    obj.add_term(x, Rational64::from_integer(3));
    obj.add_term(y, Rational64::from_integer(4));
    model.set_objective(obj.maximize());

    let result = model.optimize().expect("should optimize");
    match result {
        OptResult::Optimal(v) => {
            assert_eq!(
                v,
                Rational64::from_integer(32),
                "Expected optimal 32, got {}",
                v
            );
        }
        other => panic!("Expected Optimal(32), got {:?}", other),
    }
}

/// Minimize 2x + 3y subject to: x + y >= 5, x >= 0, y >= 0.
/// Optimal: x = 5, y = 0 → value = 10.
#[test]
fn test_minimize_correct_value() {
    let mut model = OptModel::new();
    let x = model.new_var();
    let y = model.new_var();

    // x >= 0
    model.set_bounds(x, Some(Rational64::zero()), None);
    // y >= 0
    model.set_bounds(y, Some(Rational64::zero()), None);
    // x + y >= 5
    let mut c = LinExpr::new();
    c.add_term(x, Rational64::one());
    c.add_term(y, Rational64::one());
    c.add_constant(-Rational64::from_integer(5));
    model.add_constraint(c, ConstraintSense::Ge);

    // Minimize 2x + 3y
    let mut obj = ObjectiveBuilder::new();
    obj.add_term(x, Rational64::from_integer(2));
    obj.add_term(y, Rational64::from_integer(3));
    model.set_objective(obj.minimize());

    let result = model.optimize().expect("should optimize");
    match result {
        OptResult::Optimal(v) => {
            assert_eq!(
                v,
                Rational64::from_integer(10),
                "Expected optimal 10, got {}",
                v
            );
        }
        other => panic!("Expected Optimal(10), got {:?}", other),
    }
}

/// Maximize x with no upper bound on x → unbounded.
#[test]
fn test_maximize_unbounded() {
    let mut model = OptModel::new();
    let x = model.new_var();

    // x >= 0 only, no upper bound
    model.set_bounds(x, Some(Rational64::zero()), None);

    // Maximize x
    let mut obj = ObjectiveBuilder::new();
    obj.add_term(x, Rational64::one());
    model.set_objective(obj.maximize());

    let result = model.optimize().expect("should run");
    assert!(
        matches!(result, OptResult::Unbounded),
        "Expected Unbounded, got {:?}",
        result
    );
}

/// Infeasible system → OptResult::Infeasible.
#[test]
fn test_optimize_infeasible_explicit() {
    let mut model = OptModel::new();
    let x = model.new_var();

    // x >= 10 AND x <= 5 – contradictory
    model.set_bounds(
        x,
        Some(Rational64::from_integer(10)),
        Some(Rational64::from_integer(5)),
    );

    let mut obj = ObjectiveBuilder::new();
    obj.add_term(x, Rational64::one());
    model.set_objective(obj.maximize());

    let result = model.optimize().expect("should detect infeasibility");
    assert!(
        matches!(result, OptResult::Infeasible),
        "Expected Infeasible, got {:?}",
        result
    );
}
