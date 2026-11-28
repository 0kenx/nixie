//! `tests`: tests for `lra`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn real_var(tm: &mut TermManager, name: &str) -> TermId {
    let real_sort = tm.sorts.real_sort;
    tm.mk_var(name, real_sort)
}

#[test]
fn to_linear_parses_affine_term() {
    // 3*x - 5  over the reals.
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let three = tm.mk_real(Rational64::new(3, 1));
    let three_x = tm.mk_mul(vec![three, x]);
    let five = tm.mk_real(Rational64::new(5, 1));
    let expr = tm.mk_sub(three_x, five);

    let x_spur = tm.intern_str("x");
    let form = to_linear(expr, x_spur, &tm).expect("linear");
    assert_eq!(form.x_coeff, BigRational::from_integer(BigInt::from(3)));
    assert_eq!(form.constant, BigRational::from_integer(BigInt::from(-5)));
    assert!(form.others.is_empty());
}

#[test]
fn to_linear_rejects_nonlinear() {
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let xx = tm.mk_mul(vec![x, x]);
    let x_spur = tm.intern_str("x");
    assert!(to_linear(xx, x_spur, &tm).is_none());
}

#[test]
fn inf_truth_table() {
    assert!(inf_truth(Rel::Lt, false));
    assert!(!inf_truth(Rel::Lt, true));
    assert!(inf_truth(Rel::Gt, true));
    assert!(!inf_truth(Rel::Gt, false));
    assert!(!inf_truth(Rel::Eq, true));
    assert!(!inf_truth(Rel::Eq, false));
    assert!(inf_truth(Rel::Ne, true));
    assert!(inf_truth(Rel::Ne, false));
}
