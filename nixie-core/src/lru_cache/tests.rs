//! `tests`: tests for `lru_cache`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lru_cache_basic() {
    let mut cache: LruCache<u32, u32> = LruCache::new(2);
    cache.insert(1, 10);
    cache.insert(2, 20);
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.get_cloned(&1), Some(10));
    assert_eq!(cache.get_cloned(&3), None);
    let (hits, misses, _) = cache.stats();
    assert_eq!(hits, 1);
    assert_eq!(misses, 1);
}

#[test]
fn test_lru_cache_eviction() {
    let mut cache: LruCache<u32, u32> = LruCache::new(2);
    cache.insert(1, 10);
    cache.insert(2, 20);
    cache.get_cloned(&1); // make 1 most recently used
    cache.insert(3, 30); // should evict 2
    assert_eq!(cache.get_cloned(&1), Some(10));
    assert_eq!(cache.get_cloned(&2), None);
    assert_eq!(cache.get_cloned(&3), Some(30));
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
    assert_eq!(cache.get_cloned(&1), Some(99));
    assert_eq!(cache.len(), 1);
}

#[test]
fn test_lru_cache_clear_resets_stats() {
    let mut cache: LruCache<u32, u32> = LruCache::new(4);
    cache.insert(1, 10);
    cache.get_cloned(&1);
    cache.get_cloned(&99);
    cache.clear();
    // After clear the cache is empty and stats are zeroed.
    assert_eq!(cache.len(), 0);
    // Check stats immediately after clear (before any new get calls).
    let (hits, misses, evictions) = cache.stats();
    assert_eq!((hits, misses, evictions), (0, 0, 0));
    // A subsequent get should return None (cache is empty).
    assert_eq!(cache.get_cloned(&1), None);
}

#[test]
fn test_lru_order() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.insert(2, "two");
    cache.get_cloned(&1); // Access 1, making it more recent than 2
    cache.insert(3, "three"); // Should evict 2, not 1

    assert_eq!(cache.get_cloned(&1), Some("one"));
    assert_eq!(cache.get_cloned(&2), None);
    assert_eq!(cache.get_cloned(&3), Some("three"));
}

#[test]
fn test_unlimited_capacity() {
    let mut cache = LruCache::new(0); // Unlimited

    for i in 0..1000 {
        cache.insert(i, i * 2);
    }

    assert_eq!(cache.len(), 1000);
    let (_, _, evictions) = cache.stats();
    assert_eq!(evictions, 0);
}

#[test]
fn test_remove() {
    let mut cache = LruCache::new(3);

    cache.insert(1, "one");
    cache.insert(2, "two");
    cache.insert(3, "three");

    assert_eq!(cache.remove(&2), Some("two"));
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.get_cloned(&2), None);
    assert_eq!(cache.get_cloned(&1), Some("one"));
    assert_eq!(cache.get_cloned(&3), Some("three"));
}

#[test]
fn test_stats() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.get_cloned(&1); // hit
    cache.get_cloned(&2); // miss
    cache.get_cloned(&1); // hit

    let (hits, misses, _) = cache.stats();
    assert_eq!(hits, 2);
    assert_eq!(misses, 1);
}

#[test]
fn test_retain() {
    let mut cache = LruCache::new(10);

    for i in 0..5 {
        cache.insert(i, i * 2);
    }

    cache.retain(|&k, _| k % 2 == 0); // Keep only even keys

    assert_eq!(cache.len(), 3); // 0, 2, 4
    assert_eq!(cache.get_cloned(&0), Some(0));
    assert_eq!(cache.get_cloned(&1), None);
    assert_eq!(cache.get_cloned(&2), Some(4));
}
