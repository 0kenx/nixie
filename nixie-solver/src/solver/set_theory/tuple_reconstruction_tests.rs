//! `tuple_reconstruction_tests`: tests for `set_theory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn reconstruction_axioms_never_equate_distinct_tuple_sorts() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let custom = tm.sorts.mk_datatype_sort("CustomPair");
    let ctor = nixie_core::sort::DataTypeConstructor {
        name: tm.intern_str("custom_pair"),
        selectors: vec![(tm.intern_str("@t1"), int), (tm.intern_str("@t2"), int)].into(),
    };
    tm.declare_datatype("CustomPair", vec![ctor]);
    let canonical = tm.tuple_sort(&[int, int]);
    assert_ne!(custom, canonical);
    let one = tm.mk_int(1);
    let two = tm.mk_int(2);
    let pair = tm.mk_dt_constructor("custom_pair", [one, two], custom);
    let singleton = tm.mk_set_singleton(pair);
    let set_sort = tm.sorts.set(custom);
    let set = tm.mk_var("set", set_sort);
    let root = tm.mk_eq(set, singleton);
    let before = tm.len();
    let reduction = reduce(&[root], &mut tm, &crate::knobs::SolverKnobs::default());
    assert!(!reduction.axioms.is_empty());
    for index in before..tm.len() {
        let Some(node) = u32::try_from(index)
            .ok()
            .and_then(|i| tm.get(TermId::new(i)))
        else {
            panic!("every allocated term must exist");
        };
        if let TermKind::Eq(lhs, rhs) = node.kind {
            let left = tm.get(lhs).map(|t| t.sort);
            let right = tm.get(rhs).map(|t| t.sort);
            assert_eq!(left, right, "cross-sort axiom: {:?}", node.kind);
        }
    }
}
