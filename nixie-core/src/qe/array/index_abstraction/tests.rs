//! `tests`: tests for `index_abstraction`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_abstractor_creation() {
    let abstractor = IndexAbstractor::default_config();
    assert_eq!(abstractor.stats().quantifiers_eliminated, 0);
}

#[test]
fn test_singleton() {
    let mut abstractor = IndexAbstractor::default_config();

    let set = abstractor.singleton(0);

    assert!(matches!(set, IndexSet::Singleton(0)));
    assert_eq!(abstractor.stats().index_sets_created, 1);
}

#[test]
fn test_union() {
    let mut abstractor = IndexAbstractor::default_config();

    let s1 = IndexSet::Singleton(0);
    let s2 = IndexSet::Singleton(1);

    let union = abstractor.union(s1, s2);

    assert!(matches!(union, IndexSet::Union(_, _)));
}

#[test]
fn test_union_with_empty() {
    let mut abstractor = IndexAbstractor::default_config();

    let s1 = IndexSet::Singleton(0);
    let empty = IndexSet::Empty;

    let union = abstractor.union(s1.clone(), empty);

    assert_eq!(union, s1);
}

#[test]
fn test_complement() {
    let mut abstractor = IndexAbstractor::default_config();

    let s = IndexSet::Singleton(0);
    let comp = abstractor.complement(s);

    assert!(matches!(comp, IndexSet::Complement(_)));
}

#[test]
fn test_double_complement() {
    let mut abstractor = IndexAbstractor::default_config();

    let s = IndexSet::Singleton(0);
    let comp = abstractor.complement(s.clone());
    let double_comp = abstractor.complement(comp);

    assert_eq!(double_comp, s);
}
