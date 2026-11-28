//! `repeated_distinct_regressions`: tests for `bool_node`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn raw_array_distinct_is_false_without_array_bitvector_circuits() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let a = tm.mk_var("a", sort);
    let raw = tm.intern_term(TermKind::Distinct(vec![a, a].into()), tm.sorts.bool_sort);
    let mut solver = BvSolver::new();
    assert_eq!(solver.encode_bool_node(raw, &tm), Some(solver.const_false));
    let bad = tm.intern_term(
        TermKind::Distinct(vec![a, a, tm.true_id].into()),
        tm.sorts.bool_sort,
    );
    assert!(solver.encode_bool_node(bad, &tm).is_none());
}
