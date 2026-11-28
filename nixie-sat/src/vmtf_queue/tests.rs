//! `tests`: tests for `vmtf_queue`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_vmtf_bump_queue_creation() {
    let queue = VmtfBumpQueue::new();
    assert!(queue.is_empty());
    assert_eq!(queue.len(), 0);
}

#[test]
fn test_bump_and_pop() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(1));
    queue.bump(Var::new(2));

    assert_eq!(queue.len(), 3);
    assert_eq!(queue.pop(), Some(Var::new(2))); // LIFO order
    assert_eq!(queue.pop(), Some(Var::new(1)));
    assert_eq!(queue.pop(), Some(Var::new(0)));
    assert!(queue.is_empty());
}

#[test]
fn test_duplicate_bump() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(0)); // Duplicate
    queue.bump(Var::new(0)); // Duplicate

    assert_eq!(queue.len(), 1); // Should only have one copy
}

#[test]
fn test_max_size_limit() {
    let mut queue = VmtfBumpQueue::with_config(3, 10000);
    queue.resize(10);

    for i in 0..10 {
        queue.bump(Var::new(i));
    }

    // Should keep only last 3
    assert_eq!(queue.len(), 3);
    assert_eq!(queue.pop(), Some(Var::new(9)));
    assert_eq!(queue.pop(), Some(Var::new(8)));
    assert_eq!(queue.pop(), Some(Var::new(7)));
}

#[test]
fn test_contains() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(2));

    assert!(queue.contains(Var::new(0)));
    assert!(!queue.contains(Var::new(1)));
    assert!(queue.contains(Var::new(2)));
}

#[test]
fn test_peek() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(1));

    assert_eq!(queue.peek(), Some(Var::new(1)));
    assert_eq!(queue.len(), 2); // Peek doesn't remove

    queue.pop();
    assert_eq!(queue.peek(), Some(Var::new(0)));
}

#[test]
fn test_auto_flush() {
    let mut queue = VmtfBumpQueue::with_config(100, 5);
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(1));

    // Trigger auto-flush after 5 conflicts
    for _ in 0..5 {
        queue.on_conflict();
    }

    assert!(queue.is_empty());
    assert_eq!(queue.stats().flushes, 1);
}

#[test]
fn test_manual_flush() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(1));
    queue.bump(Var::new(2));

    queue.flush();

    assert!(queue.is_empty());
    assert!(!queue.contains(Var::new(0)));
    assert!(!queue.contains(Var::new(1)));
    assert!(!queue.contains(Var::new(2)));
}

#[test]
fn test_stats_tracking() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.bump(Var::new(1));
    queue.bump(Var::new(0)); // Duplicate

    let stats = queue.stats();
    assert_eq!(stats.total_bumps, 2); // Only 2 actual bumps
    assert_eq!(stats.queue_size, 2);
}

#[test]
fn test_clear() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(10);

    queue.bump(Var::new(0));
    queue.on_conflict();

    queue.clear();

    assert!(queue.is_empty());
    assert_eq!(queue.stats().total_bumps, 0);
}

#[test]
fn test_resize() {
    let mut queue = VmtfBumpQueue::new();
    queue.resize(5);

    queue.bump(Var::new(4));

    // Resize larger
    queue.resize(10);
    queue.bump(Var::new(9));

    assert_eq!(queue.len(), 2);
}
