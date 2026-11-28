//! `tests`: tests for `eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn is_value_rejects_ground_non_values() {
    let mut m = TermManager::new();
    let one = m.mk_int(1);
    let truth = m.mk_true();
    let int_sort = m.sorts.int_sort;
    let unevaluated = m.mk_apply("f", vec![one], int_sort);
    assert!(is_value(&m, one));
    assert!(is_value(&m, truth));
    // An unevaluated application is not a value. Accepting one here would
    // compare the model's unevaluated term against the evaluator's
    // identical unevaluated term and wrongly report agreement.
    assert!(!is_value(&m, unevaluated));
}
