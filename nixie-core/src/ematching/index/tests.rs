//! `tests`: tests for `index`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

fn setup() -> TermManager {
    TermManager::new()
}

#[test]
fn test_index_config_default() {
    let config = IndexConfig::default();
    assert!(config.use_fingerprints);
    assert!(config.index_by_sort);
    assert!(config.index_by_function);
}

#[test]
fn test_term_index_creation() {
    let index = TermIndex::new_default();
    assert_eq!(index.stats.total_terms, 0);
}

#[test]
fn test_add_term() {
    let mut manager = setup();
    let mut index = TermIndex::new_default();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    index
        .add_term(x, &manager)
        .expect("test operation should succeed");

    assert_eq!(index.stats.total_terms, 1);
}

#[test]
fn test_lookup_by_sort() {
    let mut manager = setup();
    let mut index = TermIndex::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    index
        .add_term(x, &manager)
        .expect("test operation should succeed");

    let results = index.lookup_by_sort(int_sort);
    assert_eq!(results.len(), 1);
}

#[test]
fn test_inverted_index() {
    let mut manager = setup();
    let mut inv_index = InvertedIndex::new(IndexConfig::default());

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    inv_index
        .add_term(f_x, &manager)
        .expect("test operation should succeed");

    let f_name = manager.intern_str("f");
    let pattern = TermPattern {
        func: Some(f_name),
        arity: Some(1),
        sort: Some(int_sort),
    };

    let results = inv_index.lookup(&pattern);
    assert_eq!(results.len(), 1);
}

#[test]
fn test_egraph_index_find() {
    let mut egraph = EgraphIndex::new();

    let t1 = TermId(1);
    let t2 = TermId(2);

    // Initially, each term is its own representative
    assert_eq!(egraph.find(t1), t1);
    assert_eq!(egraph.find(t2), t2);
}

#[test]
fn test_egraph_index_merge() {
    let mut egraph = EgraphIndex::new();

    let t1 = TermId(1);
    let t2 = TermId(2);

    egraph.merge(t1, t2);

    // After merge, both should have same representative
    let r1 = egraph.find(t1);
    let r2 = egraph.find(t2);
    assert_eq!(r1, r2);
}
