//! `tests`: tests for `lru_cache`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_basic_operations() {
    let mut cache = LruCache::new(2);
    assert!(cache.is_empty());

    assert!(cache.insert(1, "one"));
    assert!(cache.insert(2, "two"));
    assert_eq!(cache.len(), 2);

    assert_eq!(cache.get(&1), Some(&"one"));
    assert_eq!(cache.get(&2), Some(&"two"));
    assert_eq!(cache.get(&3), None);
}

#[test]
fn test_eviction() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.insert(2, "two");
    cache.insert(3, "three"); // Should evict 1

    assert_eq!(cache.get(&1), None);
    assert_eq!(cache.get(&2), Some(&"two"));
    assert_eq!(cache.get(&3), Some(&"three"));

    let (_, _, evictions) = cache.stats();
    assert_eq!(evictions, 1);
}

#[test]
fn test_lru_order() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.insert(2, "two");
    cache.get(&1); // Access 1, making it more recent than 2
    cache.insert(3, "three"); // Should evict 2, not 1

    assert_eq!(cache.get(&1), Some(&"one"));
    assert_eq!(cache.get(&2), None);
    assert_eq!(cache.get(&3), Some(&"three"));
}

#[test]
fn test_update() {
    let mut cache = LruCache::new(2);

    assert!(cache.insert(1, "one"));
    assert!(!cache.insert(1, "ONE")); // Update, not insert
    assert_eq!(cache.get(&1), Some(&"ONE"));
    assert_eq!(cache.len(), 1);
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
    assert_eq!(cache.get(&2), None);
    assert_eq!(cache.get(&1), Some(&"one"));
    assert_eq!(cache.get(&3), Some(&"three"));
}

#[test]
fn test_clear() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.insert(2, "two");
    cache.clear();

    assert!(cache.is_empty());
    assert_eq!(cache.get(&1), None);
}

#[test]
fn test_stats() {
    let mut cache = LruCache::new(2);

    cache.insert(1, "one");
    cache.get(&1); // hit
    cache.get(&2); // miss
    cache.get(&1); // hit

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
    assert_eq!(cache.get(&0), Some(&0));
    assert_eq!(cache.get(&1), None);
    assert_eq!(cache.get(&2), Some(&4));
}
