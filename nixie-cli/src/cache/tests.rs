//! `tests`: tests for `cache`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_cache_hash() {
    let input1 = "(assert (= x 42))";
    let input2 = "(assert (= x 42))";
    let input3 = "(assert (= y 42))";

    let hash1 = ResultCache::hash_input(input1);
    let hash2 = ResultCache::hash_input(input2);
    let hash3 = ResultCache::hash_input(input3);

    assert_eq!(hash1, hash2);
    assert_ne!(hash1, hash3);
}

#[test]
fn test_cache_put_get() {
    let cache_dir = std::env::temp_dir().join(format!("nixie_test_cache_{}", std::process::id()));
    let mut cache = ResultCache::new(Some(cache_dir.clone()));

    let input = "(assert (= x 42))";
    let result = "sat";

    // Initially not cached
    assert!(
        cache
            .get(input)
            .expect("clock should be readable")
            .is_none()
    );

    // Put in cache
    cache
        .put(input, result, 100)
        .expect("clock should be readable");

    // Should be cached now
    let cached = cache
        .get(input)
        .expect("clock should be readable")
        .expect("key should exist in map");
    assert_eq!(cached.result, result);
    assert_eq!(cached.time_ms, 100);

    // Cleanup
    let _ = fs::remove_dir_all(cache_dir);
}

#[test]
fn test_lru_eviction() {
    let cache_dir =
        std::env::temp_dir().join(format!("nixie_test_lru_cache_lru_{}", std::process::id()));
    let _ = fs::remove_dir_all(&cache_dir);

    // Create cache with max 2 entries for simpler testing
    let mut cache = ResultCache {
        cache_dir,
        memory_cache: HashMap::new(),
        max_entries: 2,
    };

    // Add 2 entries
    cache
        .put("(assert (= x 1))", "sat", 100)
        .expect("clock should be readable");
    cache
        .put("(assert (= x 2))", "sat", 200)
        .expect("clock should be readable");

    assert_eq!(cache.memory_cache.len(), 2);

    // Manually set different last_access times to ensure deterministic LRU
    let hash1 = ResultCache::hash_input("(assert (= x 1))");
    let hash2 = ResultCache::hash_input("(assert (= x 2))");

    if let Some(entry) = cache.memory_cache.get_mut(&hash1) {
        entry.last_access = 1000; // Older access time
    }
    if let Some(entry) = cache.memory_cache.get_mut(&hash2) {
        entry.last_access = 2000; // More recent access time
    }

    // Add 3rd entry - should evict hash1 (has oldest last_access)
    cache
        .put("(assert (= x 3))", "sat", 300)
        .expect("clock should be readable");
    let hash3 = ResultCache::hash_input("(assert (= x 3))");

    // Verify: cache should still have 2 entries
    assert_eq!(cache.memory_cache.len(), 2);

    // hash1 should be evicted (oldest last_access)
    assert!(!cache.memory_cache.contains_key(&hash1));

    // hash2 and hash3 should remain
    assert!(cache.memory_cache.contains_key(&hash2));
    assert!(cache.memory_cache.contains_key(&hash3));
}
