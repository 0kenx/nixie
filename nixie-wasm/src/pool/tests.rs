//! `tests`: tests for `pool`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_string_pool() {
    let pool = StringPool::new(4, 64);
    assert_eq!(pool.size(), 0);

    // Acquire and release a string
    let s = pool.acquire();
    assert_eq!(pool.size(), 0);
    pool.release(s);
    assert_eq!(pool.size(), 1);

    // Acquire again - should reuse
    let s = pool.acquire();
    assert_eq!(pool.size(), 0);
    pool.release(s);
    assert_eq!(pool.size(), 1);

    // Fill the pool
    for _ in 0..5 {
        pool.release(String::new());
    }
    // Should be capped at max_size
    assert_eq!(pool.size(), 4);
}

#[test]
fn test_vec_string_pool() {
    let pool = VecStringPool::new(4, 16);
    assert_eq!(pool.size(), 0);

    // Acquire and release a vector
    let v = pool.acquire();
    assert_eq!(pool.size(), 0);
    pool.release(v);
    assert_eq!(pool.size(), 1);

    // Acquire again - should reuse
    let v = pool.acquire();
    assert_eq!(pool.size(), 0);
    pool.release(v);
    assert_eq!(pool.size(), 1);

    // Fill the pool
    for _ in 0..5 {
        pool.release(Vec::new());
    }
    // Should be capped at max_size
    assert_eq!(pool.size(), 4);
}

#[test]
fn test_global_string_pool() {
    clear_global_pools();

    let s = acquire_string();
    release_string(s);

    let (string_size, _) = pool_stats();
    assert_eq!(string_size, 1);

    clear_global_pools();
    let (string_size, _) = pool_stats();
    assert_eq!(string_size, 0);
}

#[test]
fn test_global_vec_pool() {
    clear_global_pools();

    let v = acquire_vec_string();
    release_vec_string(v);

    let (_, vec_size) = pool_stats();
    assert_eq!(vec_size, 1);

    clear_global_pools();
    let (_, vec_size) = pool_stats();
    assert_eq!(vec_size, 0);
}

#[test]
fn test_string_pool_clears_content() {
    let pool = StringPool::new(4, 64);

    let mut s = pool.acquire();
    s.push_str("test content");
    pool.release(s);

    let s = pool.acquire();
    assert!(s.is_empty());
    pool.release(s);
}

#[test]
fn test_vec_pool_clears_content() {
    let pool = VecStringPool::new(4, 16);

    let mut v = pool.acquire();
    v.push("test".to_string());
    v.push("content".to_string());
    pool.release(v);

    let v = pool.acquire();
    assert!(v.is_empty());
    pool.release(v);
}
