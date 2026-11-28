//! `tests`: tests for `memory_management`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_memory_pool_allocation() {
    let pool = MemoryPool::new();
    let buffer = pool.allocate(100);
    assert_eq!(buffer.len(), 128); // Next power of 2

    assert_eq!(pool.current_usage(), 128);
    assert_eq!(pool.peak_usage(), 128);
}

#[test]
fn test_memory_pool_reuse() {
    let pool = MemoryPool::new();

    let buffer = pool.allocate(100);
    let size = buffer.len();
    pool.free(buffer);

    assert_eq!(pool.pooled_count(), 1);

    let buffer2 = pool.allocate(100);
    assert_eq!(buffer2.len(), size);
    assert_eq!(pool.pooled_count(), 0);
}

#[test]
fn test_memory_manager() {
    let manager = MemoryManager::new();

    let id1 = manager.allocate(100);
    let id2 = manager.allocate(200);

    assert!(id1 != id2);
}

#[test]
fn test_memory_manager_allocate_is_not_a_no_op() {
    let manager = MemoryManager::new();

    let id = manager.allocate(16);
    // The buffer must actually be retrievable, not dropped.
    let buf = manager.get(id).expect("allocated buffer should exist");
    assert_eq!(buf.len(), 16); // next_power_of_two(16) == 16
    assert_eq!(manager.active_count(), 1);
}

#[test]
fn test_memory_manager_set_and_get_round_trip() {
    let manager = MemoryManager::new();
    let id = manager.allocate(8);

    assert!(manager.set(id, &[1, 2, 3, 4]));
    let data = manager.get(id).expect("buffer should exist");
    assert_eq!(data, vec![1, 2, 3, 4]);
    assert_eq!(manager.size_of(id), Some(4));
}

#[test]
fn test_memory_manager_free_is_honest() {
    let manager = MemoryManager::new();
    let id = manager.allocate(32);

    // First free succeeds because the allocation is live.
    assert!(manager.free(id));
    // The buffer must no longer be retrievable after free.
    assert!(manager.get(id).is_none());
    // A second free (or freeing an id that never existed) must report
    // false rather than unconditionally claiming success.
    assert!(!manager.free(id));
    assert!(!manager.free(99_999));
}

#[test]
fn test_memory_manager_get_unknown_id() {
    let manager = MemoryManager::new();
    assert!(manager.get(42).is_none());
    assert!(!manager.set(42, &[1, 2, 3]));
    assert_eq!(manager.size_of(42), None);
}

#[test]
fn test_buffer_copier() {
    let src = vec![1, 2, 3, 4, 5];
    let mut dst = vec![0, 0, 0, 0, 0];

    let copied = BufferCopier::copy(&src, &mut dst, 5);
    assert_eq!(copied, 5);
    assert_eq!(dst, vec![1, 2, 3, 4, 5]);
}

#[test]
fn test_buffer_zero() {
    let mut buffer = vec![1, 2, 3, 4, 5];
    BufferCopier::zero(&mut buffer);
    assert_eq!(buffer, vec![0, 0, 0, 0, 0]);
}

#[test]
fn test_buffer_compare() {
    let a = vec![1, 2, 3];
    let b = vec![1, 2, 3];
    let c = vec![1, 2, 4];

    assert_eq!(BufferCopier::compare(&a, &b), 0);
    assert_eq!(BufferCopier::compare(&a, &c), -1);
    assert_eq!(BufferCopier::compare(&c, &a), 1);
}
