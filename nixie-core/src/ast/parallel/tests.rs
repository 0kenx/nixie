//! `tests`: tests for `parallel`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_parallel_reduce() {
    let mut tm = TermManager::new();

    let terms = vec![tm.mk_int(1), tm.mk_int(2), tm.mk_int(3)];
    let identity = tm.mk_int(0);

    let result = parallel_reduce(&terms, identity, |a, _b| a);
    assert_eq!(result, identity);
}

#[test]
fn test_parallel_find() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let t3 = tm.mk_int(3);
    let terms = vec![t1, t2, t3];

    let found = parallel_find(&terms, |term| term == t2);
    assert_eq!(found, Some(t2));

    let t99 = tm.mk_int(99);
    let not_found = parallel_find(&terms, |term| term == t99);
    assert_eq!(not_found, None);
}

#[test]
fn test_parallel_all_distinct_empty() {
    assert!(parallel_all_distinct(&[]));
}

#[test]
fn test_parallel_all_distinct_single() {
    let mut tm = TermManager::new();
    let t = tm.mk_int(1);
    assert!(parallel_all_distinct(&[t]));
}

#[test]
fn test_parallel_all_distinct_true() {
    let mut tm = TermManager::new();
    let terms = vec![tm.mk_int(1), tm.mk_int(2), tm.mk_int(3)];
    assert!(parallel_all_distinct(&terms));
}

#[test]
fn test_parallel_all_distinct_false() {
    let mut tm = TermManager::new();
    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let terms = vec![t1, t2, t1];
    assert!(!parallel_all_distinct(&terms));
}

#[test]
fn test_parallel_filter() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let t3 = tm.mk_int(3);
    let terms = vec![t1, t2, t3];

    let filtered = parallel_filter(&terms, |term| term == t2 || term == t3);
    assert_eq!(filtered.len(), 2);
}

#[test]
fn test_parallel_map() {
    let mut tm = TermManager::new();

    let terms = vec![tm.mk_int(1), tm.mk_int(2), tm.mk_int(3)];
    let mapped = parallel_map(&terms, |t| t.0);
    assert_eq!(mapped.len(), 3);
}

#[test]
fn test_parallel_partition() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let t3 = tm.mk_int(3);
    let terms = vec![t1, t2, t3];

    let (small, large) = parallel_partition(&terms, |term| term == t1);
    assert_eq!(small.len(), 1);
    assert_eq!(large.len(), 2);
}

#[test]
fn test_parallel_count() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let terms = vec![t1, t2, t1, t2, t1];

    let count = parallel_count(&terms, |term| term == t1);
    assert_eq!(count, 3);
}

#[test]
fn test_parallel_any() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let t99 = tm.mk_int(99);
    let terms = vec![t1, t2];

    assert!(parallel_any(&terms, |term| term == t2));
    assert!(!parallel_any(&terms, |term| term == t99));
}

#[test]
fn test_parallel_all() {
    let mut tm = TermManager::new();

    let t1 = tm.mk_int(1);
    let t2 = tm.mk_int(2);
    let terms = vec![t1, t1, t1];

    assert!(parallel_all(&terms, |term| term == t1));
    assert!(!parallel_all(&terms, |term| term == t2));
}

#[test]
fn test_parallel_stats() {
    let mut stats = ParallelStats::new();
    stats.parallel_ops = 80;
    stats.sequential_ops = 20;
    stats.terms_processed = 1000;

    assert_eq!(stats.parallel_ratio(), 0.8);
}

#[test]
fn test_parallel_stats_display() {
    let stats = ParallelStats {
        parallel_ops: 100,
        sequential_ops: 50,
        terms_processed: 5000,
    };

    let display = format!("{}", stats);
    assert!(display.contains("Parallel Statistics"));
    assert!(display.contains("100"));
}
