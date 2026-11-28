//! `finite_sort_tests`: tests for `finite_expand`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn complete_finite_domains_expand_at_all_polarities() {
    let mut manager = TermManager::new();
    for sort in [manager.sorts.bool_sort, manager.sorts.bitvec(2)] {
        let x = manager.mk_var("x", sort);
        let bool_sort = manager.sorts.bool_sort;
        let px = manager.mk_apply("p", [x], bool_sort);
        let cardinality = finite_sort_cardinality(sort, &manager).unwrap();
        let instances: Vec<_> = (0..cardinality)
            .map(|i| {
                let value = finite_sort_element(sort, i, &mut manager).unwrap();
                manager.mk_apply("p", [value], bool_sort)
            })
            .collect();
        for exists in [false, true] {
            let quantified = if exists {
                manager.mk_exists([("x", sort)], px)
            } else {
                manager.mk_forall([("x", sort)], px)
            };
            let expanded = if exists {
                manager.mk_or(instances.clone())
            } else {
                manager.mk_and(instances.clone())
            };
            for positive in [false, true] {
                let source = if positive {
                    quantified
                } else {
                    manager.mk_not(quantified)
                };
                let expected = if positive {
                    expanded
                } else {
                    manager.mk_not(expanded)
                };
                assert_eq!(
                    expand_finite_quantifiers(source, &mut manager, 64, &FxHashMap::default()),
                    Some(expected)
                );
            }
        }
    }
}

#[test]
fn finite_product_budget_is_checked_before_enumeration() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    for width in [1, 7, 32, 64, 129] {
        let sort = manager.sorts.bitvec(width);
        let x = manager.mk_var("x", sort);
        let y = manager.mk_var("y", sort);
        let body = manager.mk_apply("p", [x, y], bool_sort);
        let quantified = manager.mk_forall([("x", sort), ("y", sort)], body);
        assert!(
            expand_finite_quantifiers(quantified, &mut manager, 3, &FxHashMap::default()).is_none()
        );
    }
    assert!(finite_sort_element(bool_sort, 2, &mut manager).is_none());
}
