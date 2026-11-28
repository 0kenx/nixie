//! `tests`: tests for `memory_opt`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_size_class_from_size() {
    assert_eq!(SizeClass::from_size(2), SizeClass::Binary);
    assert_eq!(SizeClass::from_size(3), SizeClass::Ternary);
    assert_eq!(SizeClass::from_size(5), SizeClass::Small);
    assert_eq!(SizeClass::from_size(10), SizeClass::Medium);
    assert_eq!(SizeClass::from_size(20), SizeClass::Large);
    assert_eq!(SizeClass::from_size(50), SizeClass::VeryLarge);
}

#[test]
fn test_size_class_buffer_size() {
    assert_eq!(SizeClass::Binary.buffer_size(), 16);
    assert_eq!(SizeClass::Ternary.buffer_size(), 24);
    assert_eq!(SizeClass::Small.buffer_size(), 64);
}

#[test]
fn test_memory_optimizer_creation() {
    let opt = MemoryOptimizer::new();
    assert_eq!(opt.stats().allocations, 0);
}

#[test]
fn test_allocate_and_free() {
    let mut opt = MemoryOptimizer::new();

    let buffer = opt.allocate(2);
    // `allocate` is stat-only: it never materializes a real buffer (the
    // returned `Vec` is empty), so it cannot churn the heap on the
    // learned/deleted-clause hot path. The size-class accounting that
    // `recommend_action` relies on still updates.
    assert_eq!(buffer.len(), 0);

    assert_eq!(opt.stats().allocations, 1);
    assert!(opt.stats().current_usage > 0);

    opt.free(buffer, 2);
    assert_eq!(opt.stats().frees, 1);
}

#[test]
fn test_allocate_is_stat_only_no_heap_growth() {
    // Replaces the old pool-hit/pool-miss tests: with pool reuse removed,
    // the invariant that matters is that repeated allocate/free pairs do not
    // leak or grow memory while the accounting stats accumulate. Two full
    // alloc/free cycles must leave current_usage back near its starting
    // point and bump allocations/frees by two each.
    let mut opt = MemoryOptimizer::new();

    let baseline_usage = opt.stats().current_usage;
    for _ in 0..2 {
        let b = opt.allocate(10);
        opt.free(b, 10);
    }

    assert_eq!(opt.stats().allocations, 2);
    assert_eq!(opt.stats().frees, 2);
    assert_eq!(
        opt.stats().current_usage,
        baseline_usage,
        "balanced alloc/free must return current_usage to its baseline"
    );
    // hit_rate() is now always 0 (no pool tracking), which is harmless: it
    // only steers the no-op `ExpandPools` branch of `recommend_action`.
    assert_eq!(opt.stats().hit_rate(), 0.0);
}

#[test]
fn test_peak_usage() {
    let mut opt = MemoryOptimizer::new();

    let _buffer1 = opt.allocate(2);
    let peak1 = opt.stats().peak_usage;

    let _buffer2 = opt.allocate(10);
    let peak2 = opt.stats().peak_usage;

    assert!(peak2 >= peak1);
}

#[test]
fn test_compact() {
    let mut opt = MemoryOptimizer::new();

    // Allocate and free several buffers
    for _ in 0..10 {
        let buffer = opt.allocate(2);
        opt.free(buffer, 2);
    }

    opt.compact();
    // After compaction, pools should be smaller
}

#[test]
fn test_clear_pools() {
    let mut opt = MemoryOptimizer::new();

    let _buffer = opt.allocate(2);
    assert!(opt.stats().current_usage > 0);

    opt.clear_pools();
    assert_eq!(opt.stats().current_usage, 0);
}

#[test]
fn test_usage_by_size_class() {
    let mut opt = MemoryOptimizer::new();

    let _buffer1 = opt.allocate(2);
    let _buffer2 = opt.allocate(10);

    let usage = opt.usage_by_size_class();
    assert!(usage.contains_key(&SizeClass::Binary));
    assert!(usage.contains_key(&SizeClass::Medium));
}

#[test]
fn test_memory_action() {
    let opt = MemoryOptimizer::new();
    let action = opt.recommend_action();
    // With no allocations, hit_rate is 0.0, which triggers ExpandPools
    assert!(matches!(
        action,
        MemoryAction::None | MemoryAction::ExpandPools
    ));
}

#[test]
fn test_prefetch() {
    let opt = MemoryOptimizer::new();
    let value = 42;
    opt.prefetch(&value);
    // Just ensure it doesn't crash
}

#[test]
fn test_set_prefetch() {
    let mut opt = MemoryOptimizer::new();
    opt.set_prefetch(false);
    assert!(!opt.enable_prefetch);

    opt.set_prefetch(true);
    assert!(opt.enable_prefetch);
}

#[test]
fn test_avg_allocation_size() {
    let mut opt = MemoryOptimizer::new();

    let _buffer1 = opt.allocate(2);
    let _buffer2 = opt.allocate(10);

    let avg = opt.stats().avg_allocation_size();
    assert!(avg > 0.0);
}

#[test]
fn test_reset_stats() {
    let mut opt = MemoryOptimizer::new();

    let _buffer = opt.allocate(2);
    assert_eq!(opt.stats().allocations, 1);

    opt.reset_stats();
    assert_eq!(opt.stats().allocations, 0);
}
