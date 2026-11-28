//! `tests`: tests for `probe`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

fn setup_manager() -> TermManager {
    TermManager::new()
}

#[test]
fn test_size_probe() {
    let manager = setup_manager();
    let goal = Goal::new(vec![]);

    let probe = SizeProbe;
    assert_eq!(probe.evaluate(&goal, &manager), 0.0);
}

#[test]
fn test_has_quantifier_probe() {
    let mut manager = setup_manager();
    let int_sort = manager.sorts.int_sort;

    // Create: forall x. x > 0
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(x, zero);
    let forall = manager.mk_forall([("x", int_sort)], body);

    let goal_with_quant = Goal::new(vec![forall]);
    let goal_without_quant = Goal::new(vec![body]);

    let probe = HasQuantifierProbe;
    assert_eq!(probe.evaluate(&goal_with_quant, &manager), 1.0);
    assert_eq!(probe.evaluate(&goal_without_quant, &manager), 0.0);
}

#[test]
fn test_is_linear_probe() {
    let mut manager = setup_manager();
    let int_sort = manager.sorts.int_sort;

    // Linear: x + y
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let linear = manager.mk_add([x, y]);

    // Linear: 2 * x
    let two = manager.mk_int(2);
    let linear_mul = manager.mk_mul([two, x]);

    // Nonlinear: x * y
    let nonlinear = manager.mk_mul([x, y]);

    let probe = IsLinearProbe;

    let goal_linear = Goal::new(vec![linear, linear_mul]);
    assert_eq!(probe.evaluate(&goal_linear, &manager), 1.0);

    let goal_nonlinear = Goal::new(vec![nonlinear]);
    assert_eq!(probe.evaluate(&goal_nonlinear, &manager), 0.0);
}

#[test]
fn test_and_probe() {
    let manager = setup_manager();
    let goal = Goal::new(vec![]);

    let probe = AndProbe::new(ConstProbe::new(1.0), ConstProbe::new(1.0));
    assert_eq!(probe.evaluate(&goal, &manager), 1.0);

    let probe = AndProbe::new(ConstProbe::new(1.0), ConstProbe::new(0.0));
    assert_eq!(probe.evaluate(&goal, &manager), 0.0);

    let probe = AndProbe::new(ConstProbe::new(0.0), ConstProbe::new(1.0));
    assert_eq!(probe.evaluate(&goal, &manager), 0.0);
}
