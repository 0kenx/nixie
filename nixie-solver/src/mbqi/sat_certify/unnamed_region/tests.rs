//! `tests`: tests for `unnamed_region`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn named_indices_distinguish_free_and_bound_uses_of_one_symbol() {
    let mut manager = TermManager::new();
    let int = manager.sorts.int_sort;
    let array = manager.sorts.array(int, int);
    let a = manager.mk_var("a", array);
    let i = manager.mk_var("i", int);
    let read = manager.mk_select(a, i);
    let zero = manager.mk_int(0);
    let eq = manager.mk_eq(read, zero);
    let quantified = manager.mk_forall([("i", int)], eq);
    let mut named = FxHashMap::default();
    named.insert(int, Named::default());
    collect_named_indices(&[quantified], &mut named, &manager);
    assert!(named[&int].terms.is_empty());
    collect_named_indices(&[quantified, eq], &mut named, &manager);
    assert_eq!(named[&int].terms, [i]);
}

#[test]
fn unrepresentable_real_region_declines_instead_of_skipping_it() {
    assert!(real_representatives(&[Rational64::from_integer(i64::MAX)], true).is_none());
    assert!(real_representatives(&[Rational64::from_integer(i64::MIN)], true).is_none());
}
