//! `tests`: tests for `pool`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::{TermId, TermKind};
use crate::sort::SortManager;

fn make_test_term(id: u32) -> Term {
    use num_bigint::BigInt;
    let sorts = SortManager::new();
    Term {
        id: TermId(id),
        kind: TermKind::IntConst(BigInt::from(id)),
        sort: sorts.int_sort,
    }
}

#[test]
fn test_pool_creation() {
    let pool = TermPool::new();
    assert_eq!(pool.len(), 0);
    assert!(pool.is_empty());
    assert_eq!(pool.num_chunks(), 1);
}

#[test]
fn test_single_allocation() {
    let mut pool = TermPool::new();
    let term = make_test_term(1);

    let idx = pool.alloc(term.clone());
    assert_eq!(idx, 0);
    assert_eq!(pool.len(), 1);

    let retrieved = pool.get(idx).expect("key should exist in map");
    assert_eq!(retrieved.id, term.id);
}

#[test]
fn test_multiple_allocations() {
    let mut pool = TermPool::new();

    for i in 0..100 {
        let term = make_test_term(i);
        let idx = pool.alloc(term.clone());
        assert_eq!(idx, i as usize);
    }

    assert_eq!(pool.len(), 100);

    // Verify all terms
    for i in 0..100 {
        let term = pool.get(i).expect("key should exist in map");
        assert_eq!(term.id.0, i as u32);
    }
}

#[test]
fn test_chunk_overflow() {
    let mut pool = TermPool::new();

    // Allocate more than one chunk worth of terms
    let num_terms = CHUNK_SIZE + 100;
    for i in 0..num_terms {
        let term = make_test_term(i as u32);
        pool.alloc(term);
    }

    assert_eq!(pool.len(), num_terms);
    assert!(pool.num_chunks() >= 2);
}

#[test]
fn test_memory_stats() {
    let mut pool = TermPool::new();

    for i in 0..10 {
        let term = make_test_term(i);
        pool.alloc(term);
    }

    let stats = pool.memory_stats();
    assert_eq!(stats.num_terms, 10);
    assert!(stats.allocated_bytes >= stats.used_bytes);
    assert!(stats.fragmentation() > 0.0);
}

#[test]
fn test_clear() {
    let mut pool = TermPool::new();

    for i in 0..100 {
        pool.alloc(make_test_term(i));
    }

    assert_eq!(pool.len(), 100);

    pool.clear();

    assert_eq!(pool.len(), 0);
    assert!(pool.is_empty());
    assert_eq!(pool.num_chunks(), 1);
}

#[test]
fn test_with_capacity() {
    let mut pool = TermPool::with_capacity(10000);

    // Should have pre-allocated chunks
    let initial_chunks = pool.num_chunks();
    assert!(initial_chunks >= 1);

    // Allocate some terms
    for i in 0..100 {
        pool.alloc(make_test_term(i));
    }

    // Should still be in initial chunks
    assert_eq!(pool.num_chunks(), initial_chunks);
}
