//! `term_walk_tests`: tests for `traversal`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::asserted_children;
use crate::ast::{TermKind, TermManager};

/// `And` hands out its conjuncts only while the polarity is positive:
/// `(not (and a b))` entails neither `a` nor `b`.
#[test]
fn and_conjuncts_are_asserted_only_at_positive_polarity() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let a = manager.mk_var("a", bool_sort);
    let b = manager.mk_var("b", bool_sort);
    let conj = manager.mk_and(vec![a, b]);
    let kind = manager.get(conj).map(|t| t.kind.clone()).expect("term");

    assert_eq!(asserted_children(&kind, true), vec![(a, true), (b, true)]);
    assert!(asserted_children(&kind, false).is_empty());
}

/// `Or` is the mirror image: its disjuncts are entailed only under a `Not`.
#[test]
fn or_disjuncts_are_asserted_only_at_negative_polarity() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let a = manager.mk_var("a", bool_sort);
    let b = manager.mk_var("b", bool_sort);
    let disj = manager.mk_or(vec![a, b]);
    let kind = manager.get(disj).map(|t| t.kind.clone()).expect("term");

    assert!(asserted_children(&kind, true).is_empty());
    assert_eq!(
        asserted_children(&kind, false),
        vec![(a, false), (b, false)]
    );
}

/// `Not` flips the polarity and always yields its body.
#[test]
fn not_flips_polarity() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let a = manager.mk_var("a", bool_sort);
    let negated = manager.mk_not(a);
    let kind = manager.get(negated).map(|t| t.kind.clone()).expect("term");

    assert_eq!(asserted_children(&kind, true), vec![(a, false)]);
    assert_eq!(asserted_children(&kind, false), vec![(a, true)]);
}

/// `Eq`, `Implies`, `Xor` and `Ite` are polarity boundaries at *either*
/// polarity – nothing below them is entailed.
#[test]
fn polarity_boundaries_yield_nothing() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let a = manager.mk_var("a", bool_sort);
    let b = manager.mk_var("b", bool_sort);
    let c = manager.mk_var("c", bool_sort);

    // A Bool-sorted `mk_eq` really is a `TermKind::Eq` – this AST has no
    // `Iff`, which is exactly why the boundary is easy to miss.
    let equality = manager.mk_eq(a, b);
    assert!(matches!(
        manager.get(equality).map(|t| &t.kind),
        Some(TermKind::Eq(_, _))
    ));

    for boundary in [
        equality,
        manager.mk_implies(a, b),
        manager.mk_xor(a, b),
        manager.mk_ite(a, b, c),
    ] {
        let kind = manager.get(boundary).map(|t| t.kind.clone()).expect("term");
        assert!(asserted_children(&kind, true).is_empty());
        assert!(asserted_children(&kind, false).is_empty());
    }
}
