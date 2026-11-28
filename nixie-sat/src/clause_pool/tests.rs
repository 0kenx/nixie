//! `tests`: tests for `clause_pool`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

fn lits(vars: &[u32], signs: &[bool]) -> Vec<Lit> {
    vars.iter()
        .zip(signs.iter())
        .map(|(&v, &s)| {
            if s {
                Lit::pos(Var::new(v))
            } else {
                Lit::neg(Var::new(v))
            }
        })
        .collect()
}

#[test]
fn test_pool_creation() {
    let pool = ClausePool::new();
    assert_eq!(pool.pool_size(), 0);
    assert_eq!(pool.stats().total_returned, 0);
    assert_eq!(pool.stats().total_reused, 0);
}

#[test]
fn test_recycle_and_acquire() {
    let mut pool = ClausePool::new();

    // Create a clause and recycle it
    let clause = Clause::learned(lits(&[0, 1, 2], &[true, false, true]));
    assert_eq!(clause.len(), 3);
    pool.recycle(clause);

    assert_eq!(pool.pool_size(), 1);
    assert_eq!(pool.stats().total_returned, 1);

    // Acquire should return a recycled clause for same-bucket size
    let new_lits = lits(&[3, 4, 5], &[false, true, false]);
    let reused = pool.acquire(&new_lits, true);
    assert!(reused.is_some());

    let reused = reused.expect("should have a reused clause");
    assert_eq!(reused.len(), 3);
    assert!(reused.learned);
    assert_eq!(pool.stats().total_reused, 1);
}

#[test]
fn test_acquire_empty_pool() {
    let mut pool = ClausePool::new();
    let new_lits = lits(&[0, 1], &[true, false]);

    let result = pool.acquire(&new_lits, false);
    assert!(result.is_none());
    assert_eq!(pool.stats().total_fresh, 1);
}

#[test]
fn test_make_clause_reuses() {
    let mut pool = ClausePool::new();

    // Recycle a binary clause
    let clause = Clause::original(lits(&[0, 1], &[true, true]));
    pool.recycle(clause);

    // make_clause should reuse it
    let made = pool.make_clause(lits(&[2, 3], &[false, false]), false);
    assert_eq!(made.len(), 2);
    assert!(!made.learned);
    assert_eq!(pool.stats().total_reused, 1);
}

#[test]
fn test_make_clause_fresh() {
    let mut pool = ClausePool::new();

    let made = pool.make_clause(lits(&[0, 1, 2, 3], &[true, true, false, false]), true);
    assert_eq!(made.len(), 4);
    assert!(made.learned);
    assert_eq!(pool.stats().total_fresh, 1);
    assert_eq!(pool.stats().total_reused, 0);
}

#[test]
fn test_pool_stats_reuse_ratio() {
    let mut pool = ClausePool::new();

    // 1 fresh
    let _ = pool.make_clause(lits(&[0, 1], &[true, false]), false);

    // Recycle something
    let c = Clause::original(lits(&[2, 3], &[true, true]));
    pool.recycle(c);

    // 1 reused
    let _ = pool.make_clause(lits(&[4, 5], &[false, false]), false);

    let stats = pool.stats();
    assert_eq!(stats.total_fresh, 1);
    assert_eq!(stats.total_reused, 1);
    // reuse_ratio = 1 / (1+1) = 0.5
    let ratio = stats.reuse_ratio();
    assert!((ratio - 0.5).abs() < 1e-10);
}

#[test]
fn test_shrink_to() {
    let mut pool = ClausePool::new();

    // Fill with 10 clauses
    for i in 0..10u32 {
        let c = Clause::original(lits(&[i, i + 10], &[true, false]));
        pool.recycle(c);
    }
    assert_eq!(pool.pool_size(), 10);

    pool.shrink_to(5);
    assert!(pool.pool_size() <= 5);
}

#[test]
fn test_clear_pool() {
    let mut pool = ClausePool::new();

    for i in 0..5u32 {
        let c = Clause::learned(lits(&[i, i + 1, i + 2], &[true, false, true]));
        pool.recycle(c);
    }
    assert_eq!(pool.pool_size(), 5);

    pool.clear();
    assert_eq!(pool.pool_size(), 0);
}

#[test]
fn test_bucket_overflow() {
    let mut pool = ClausePool::with_max_per_bucket(2);

    // Recycle 3 binary clauses; only 2 should be kept
    for i in 0..3u32 {
        let c = Clause::original(lits(&[i, i + 10], &[true, false]));
        pool.recycle(c);
    }

    // Only 2 should be in the pool (max_per_bucket = 2)
    assert!(pool.pool_size() <= 2);
}

#[test]
fn test_different_size_buckets() {
    let mut pool = ClausePool::new();

    // Recycle a binary clause (bucket 0)
    pool.recycle(Clause::original(lits(&[0, 1], &[true, false])));

    // Recycle a ternary clause (bucket 1)
    pool.recycle(Clause::original(lits(&[0, 1, 2], &[true, false, true])));

    assert_eq!(pool.pool_size(), 2);

    // Acquiring a ternary shouldn't get the binary
    let acquired = pool.acquire(&lits(&[3, 4, 5], &[false, true, false]), false);
    assert!(acquired.is_some());
    assert_eq!(pool.pool_size(), 1);

    // The remaining one should be the binary
    let acquired2 = pool.acquire(&lits(&[6, 7], &[true, true]), false);
    assert!(acquired2.is_some());
    assert_eq!(pool.pool_size(), 0);
}
