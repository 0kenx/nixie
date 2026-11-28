//! `repeated_distinct_regressions`: tests for `theory_bv_encode`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn raw_array_distinct_selector_requires_no_bv_operands() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let a = tm.mk_var("a", sort);
    let raw = tm.intern_term(TermKind::Distinct(vec![a, a].into()), tm.sorts.bool_sort);
    assert_eq!(condition_bv_operands(raw, &tm), Some(Vec::new()));
    let bad = tm.intern_term(
        TermKind::Distinct(vec![a, a, tm.true_id].into()),
        tm.sorts.bool_sort,
    );
    assert!(condition_bv_operands(bad, &tm).is_none());
}
