//! `publication_array_regressions`: tests for `nl_eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn equality_checks_root_cells_and_complete_fallbacks() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let a = tm.mk_var("a", sort);
    let b = tm.mk_var("b", sort);
    let eq = tm.mk_eq(a, b);
    let zero = Value::Num(BigRational::from_integer(0.into()));
    let one = Value::Num(BigRational::from_integer(1.into()));
    let mut interp = Interpretation::empty();
    interp.pin_fallback(a, zero.clone());
    interp.pin_fallback(b, zero);
    assert_eq!(evaluate(eq, &tm, &interp), Some(Value::Truth(true)));
    let index = BigRational::from_integer(BigInt::from(1) << 130);
    interp.pin_cell(a, index.clone(), one.clone());
    assert_eq!(evaluate(eq, &tm, &interp), Some(Value::Truth(false)));
    interp.pin_cell(b, index, one);
    assert_eq!(evaluate(eq, &tm, &interp), Some(Value::Truth(true)));
}
