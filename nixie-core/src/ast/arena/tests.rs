//! `tests`: tests for `arena`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_arena_creation() {
    let arena = TermArena::new();
    assert_eq!(arena.alloc_count(), 0);
}

#[test]
fn test_arena_with_capacity() {
    let arena = TermArena::with_capacity(1024);
    assert_eq!(arena.alloc_count(), 0);
    // Bump pre-allocates at least the requested capacity
    assert!(arena.allocated_bytes() >= 1024);
}

#[test]
fn test_arena_alloc_term() {
    let mut arena = TermArena::new();
    let tm = TermManager::new();
    let sort = tm.sorts.bool_sort;

    let term_ref = arena.alloc_term(TermId(0), TermKind::True, sort);
    assert_eq!(term_ref.id, TermId(0));
    assert_eq!(term_ref.kind, TermKind::True);
    assert_eq!(arena.alloc_count(), 1);
}

#[test]
fn test_arena_alloc_slice() {
    let mut arena = TermArena::new();
    let ids = [TermId(0), TermId(1), TermId(2), TermId(3)];
    let slice_ref = arena.alloc_slice(&ids);
    assert_eq!(slice_ref.len(), 4);
    assert_eq!(slice_ref[0], TermId(0));
    assert_eq!(slice_ref[3], TermId(3));
}

#[test]
fn test_arena_alloc_empty_slice() {
    let mut arena = TermArena::new();
    let slice_ref = arena.alloc_slice(&[]);
    assert!(slice_ref.is_empty());
}

#[test]
fn test_arena_stats() {
    let mut arena = TermArena::new();
    let tm = TermManager::new();
    let sort = tm.sorts.int_sort;

    for i in 0..100 {
        let _ = arena.alloc_term(TermId(i), TermKind::True, sort);
    }

    let stats = arena.stats();
    assert_eq!(stats.alloc_count, 100);
    assert!(stats.bytes_allocated > 0);
    assert!(stats.bump_allocated_bytes > 0);
}

#[test]
fn test_arena_reset() {
    let mut arena = TermArena::new();
    let tm = TermManager::new();
    let sort = tm.sorts.bool_sort;

    for i in 0..50 {
        let _ = arena.alloc_term(TermId(i), TermKind::True, sort);
    }
    assert_eq!(arena.alloc_count(), 50);

    arena.reset();
    assert_eq!(arena.alloc_count(), 0);
    assert_eq!(arena.stats().bytes_allocated, 0);
}

#[test]
fn test_arena_many_allocations() {
    let mut arena = TermArena::with_capacity(4096);
    let tm = TermManager::new();
    let sort = tm.sorts.bool_sort;

    // Allocate many terms to test growth
    for i in 0..1000 {
        let _ = arena.alloc_term(TermId(i), TermKind::True, sort);
    }
    assert_eq!(arena.alloc_count(), 1000);
    assert!(arena.allocated_bytes() > 0);
}

#[test]
fn test_arena_integration_with_term_manager() {
    // When the arena feature is on, TermManager should still work correctly
    let mut tm = TermManager::new();
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let sum = tm.mk_add([x, y]);

    // Arena-based allocation should not affect interning semantics
    let x2 = tm.mk_var("x", tm.sorts.int_sort);
    assert_eq!(x, x2);

    // term retrieval still works
    let term = tm.get(sum);
    assert!(term.is_some());
}
