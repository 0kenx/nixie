//! `tests`: tests for `set`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_set_sort_nesting() {
    let int_set = SetSort::IntSet;
    assert_eq!(int_set.nesting_depth(), 0);
    assert!(!int_set.is_nested());

    let set_of_sets = SetSort::SetSet(Box::new(SetSort::IntSet));
    assert_eq!(set_of_sets.nesting_depth(), 1);
    assert!(set_of_sets.is_nested());

    let deep_nested = SetSort::SetSet(Box::new(SetSort::SetSet(Box::new(SetSort::RealSet))));
    assert_eq!(deep_nested.nesting_depth(), 2);
    assert!(deep_nested.is_nested());
}

#[test]
fn test_set_sort_element() {
    let set_of_sets = SetSort::SetSet(Box::new(SetSort::IntSet));
    match set_of_sets.element_sort() {
        Some(SetSort::IntSet) => {}
        _ => panic!("Expected IntSet element sort"),
    }
}

#[test]
fn test_set_literal_equality() {
    let lit1 = SetLiteral::Member {
        element: 42,
        set: SetVarId(0),
        sign: true,
    };
    let lit2 = SetLiteral::Member {
        element: 42,
        set: SetVarId(0),
        sign: true,
    };
    assert_eq!(lit1, lit2);

    let lit3 = SetLiteral::Member {
        element: 42,
        set: SetVarId(0),
        sign: false,
    };
    assert_ne!(lit1, lit3);
}
