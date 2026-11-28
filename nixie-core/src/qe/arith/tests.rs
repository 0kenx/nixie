//! `tests`: tests for `arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn eliminate_linear_int_uses_cooper() {
    // ∃x:Int. 2x = y   ≡   y even; the variable must disappear.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let two = tm.mk_int(2);
    let two_x = tm.mk_mul(vec![two, x]);
    let phi = tm.mk_eq(two_x, y);

    let result = eliminate_linear(x, phi, &mut tm);
    assert!(result.is_eliminated());
    let x_spur = tm.intern_str("x");
    assert!(!lra::mentions_var(result.term(), x_spur, &tm));
}

#[test]
fn eliminate_linear_real_uses_virtual_substitution() {
    // ∃x:Real. (x > 0) ∧ (x < 1)   → true.
    let mut tm = TermManager::new();
    let real_sort = tm.sorts.real_sort;
    let x = tm.mk_var("x", real_sort);
    let zero = tm.mk_real(num_rational::Rational64::new(0, 1));
    let one = tm.mk_real(num_rational::Rational64::new(1, 1));
    let c1 = tm.mk_gt(x, zero);
    let c2 = tm.mk_lt(x, one);
    let phi = tm.mk_and(vec![c1, c2]);

    let result = eliminate_linear(x, phi, &mut tm);
    assert!(result.is_eliminated());
    let x_spur = tm.intern_str("x");
    assert!(!lra::mentions_var(result.term(), x_spur, &tm));
}

#[test]
fn eliminate_linear_reports_not_applied_on_nonlinear() {
    // ∃x:Int. x*x = y  is outside the linear fragment: NotApplied, and the
    // returned formula still mentions x.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let xx = tm.mk_mul(vec![x, x]);
    let phi = tm.mk_eq(xx, y);

    let result = eliminate_linear(x, phi, &mut tm);
    assert!(!result.is_eliminated());
    assert_eq!(result.term(), phi);
    let x_spur = tm.intern_str("x");
    assert!(lra::mentions_var(result.term(), x_spur, &tm));
}

#[test]
fn eliminate_linear_reports_not_applied_on_non_variable() {
    let mut tm = TermManager::new();
    let five = tm.mk_int(5);
    let ten = tm.mk_int(10);
    let phi = tm.mk_lt(five, ten);
    // `five` is not a variable term.
    let result = eliminate_linear(five, phi, &mut tm);
    assert!(!result.is_eliminated());
    assert_eq!(result.term(), phi);
}
