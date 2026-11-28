//! `tests`: tests for `nla2bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_nla2bv_config_default() {
    let config = Nla2BvConfig::default();
    assert_eq!(config.default_bit_width, 32);
    assert_eq!(config.max_bit_width, 64);
    assert!(config.use_signed);
    assert!(config.handle_div_zero);
}

#[test]
fn test_var_bounds_basic() {
    let mut bounds = VarBounds::new();
    assert!(!bounds.is_bounded());

    bounds.update_lower(BigInt::from(0));
    assert!(!bounds.is_bounded());

    bounds.update_upper(BigInt::from(100));
    assert!(bounds.is_bounded());

    assert_eq!(bounds.range_size(), Some(BigInt::from(101)));
    assert_eq!(bounds.required_bit_width(), Some(7)); // ceil(log2(101)) = 7
}

#[test]
fn test_var_bounds_negative() {
    let mut bounds = VarBounds::new();
    bounds.update_lower(BigInt::from(-10));
    bounds.update_upper(BigInt::from(10));

    assert!(bounds.is_bounded());
    assert_eq!(bounds.range_size(), Some(BigInt::from(21)));
}

#[test]
fn test_nla2bv_extract_bounds() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // x <= 100
    let x = manager.mk_var("x", int_sort);
    let x_name = manager.intern_str("x"); // Get the name now before creating tactic
    let c100 = manager.mk_int(BigInt::from(100));
    let le = manager.mk_le(x, c100);

    // x >= 0
    let c0 = manager.mk_int(BigInt::from(0));
    let ge = manager.mk_ge(x, c0);

    let goal = Goal::new(vec![le, ge]);
    let mut tactic = Nla2BvTactic::new(&mut manager);
    tactic.extract_bounds(&goal.assertions);

    let bounds = tactic.var_bounds.get(&x_name);
    assert!(bounds.is_some());
    let bounds = bounds.expect("bounds should exist");
    assert!(bounds.is_bounded());
}

#[test]
fn test_nla2bv_tactic_not_applicable() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // x * y = z without bounds - should be not applicable
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);
    let mul = manager.mk_mul([x, y]);
    let eq = manager.mk_eq(mul, z);

    let goal = Goal::new(vec![eq]);
    let mut tactic = Nla2BvTactic::new(&mut manager);
    let result = tactic.apply_mut(&goal);

    assert!(matches!(result, Ok(TacticResult::NotApplicable)));
}

#[test]
fn test_nla2bv_with_bounds() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // 0 <= x <= 10
    let x = manager.mk_var("x", int_sort);
    let c0 = manager.mk_int(BigInt::from(0));
    let c10 = manager.mk_int(BigInt::from(10));
    let ge = manager.mk_ge(x, c0);
    let le = manager.mk_le(x, c10);

    // x * x = y with 0 <= y <= 100
    let y = manager.mk_var("y", int_sort);
    let mul = manager.mk_mul([x, x]);
    let eq = manager.mk_eq(mul, y);
    let c100 = manager.mk_int(BigInt::from(100));
    let y_ge = manager.mk_ge(y, c0);
    let y_le = manager.mk_le(y, c100);

    let goal = Goal::new(vec![ge, le, eq, y_ge, y_le]);
    let mut tactic = Nla2BvTactic::new(&mut manager);
    let result = tactic.apply_mut(&goal);

    // Should produce subgoals (converted to BV)
    assert!(matches!(result, Ok(TacticResult::SubGoals(_))));
}

#[test]
fn test_stateless_wrapper() {
    let tactic = StatelessNla2BvTactic::new();
    assert_eq!(tactic.name(), "nla2bv");

    let goal = Goal::empty();
    let result = tactic.apply(&goal);
    assert!(matches!(result, Ok(TacticResult::NotApplicable)));
}
