//! `tests`: tests for `lru_cache`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lru_cache_basic() {
    let mut cache: LruCache<u32, u32> = LruCache::new(2);
    cache.insert(1, 10);
    cache.insert(2, 20);
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.get(&1), Some(10));
    assert_eq!(cache.get(&3), None);
    let (hits, misses, _) = cache.stats();
    assert_eq!(hits, 1);
    assert_eq!(misses, 1);
}

#[test]
fn test_lru_cache_eviction() {
    let mut cache: LruCache<u32, u32> = LruCache::new(2);
    cache.insert(1, 10);
    cache.insert(2, 20);
    cache.get(&1); // make 1 most recently used
    cache.insert(3, 30); // should evict 2
    assert_eq!(cache.get(&1), Some(10));
    assert_eq!(cache.get(&2), None);
    assert_eq!(cache.get(&3), Some(30));
    let (_, _, evictions) = cache.stats();
    assert_eq!(evictions, 1);
}

#[test]
fn test_lru_cache_bounded() {
    let max_size = 32usize;
    let mut cache: LruCache<u32, u32> = LruCache::new(max_size);
    for i in 0..100u32 {
        cache.insert(i, i * 2);
    }
    assert!(
        cache.len() <= max_size,
        "cache grew beyond max_size: {} > {}",
        cache.len(),
        max_size
    );
    let (_, _, evictions) = cache.stats();
    assert!(evictions > 0);
}

#[test]
fn test_lru_cache_update() {
    let mut cache: LruCache<u32, u32> = LruCache::new(4);
    assert!(cache.insert(1, 10));
    assert!(!cache.insert(1, 99));
    assert_eq!(cache.get(&1), Some(99));
    assert_eq!(cache.len(), 1);
}

#[test]
fn test_lru_cache_clear_resets_stats() {
    let mut cache: LruCache<u32, u32> = LruCache::new(4);
    cache.insert(1, 10);
    cache.get(&1);
    cache.get(&99);
    cache.clear();
    // After clear the cache is empty and stats are zeroed.
    assert_eq!(cache.len(), 0);
    // Check stats immediately after clear (before any new get calls).
    let (hits, misses, evictions) = cache.stats();
    assert_eq!((hits, misses, evictions), (0, 0, 0));
    // A subsequent get should return None (cache is empty).
    assert_eq!(cache.get(&1), None);
}
