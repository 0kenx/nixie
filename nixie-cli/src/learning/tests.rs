//! `tests`: tests for `learning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_learned_clause_creation() {
    let clause = LearnedClause::new(vec![1, -2, 3], 0.75);
    assert_eq!(clause.literals, vec![1, -2, 3]);
    assert_eq!(clause.activity, 0.75);
    assert_eq!(clause.lbd, 0);
}

#[test]
fn test_learned_clause_with_lbd() {
    let clause = LearnedClause::with_lbd(vec![1, 2], 0.5, 2);
    assert_eq!(clause.lbd, 2);
}

#[test]
fn test_fingerprint_computation() {
    let script1 = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 0))";
    let script2 = "(set-logic QF_LIA)\n(declare-const y Int)\n(assert (> y 0))";
    let script3 =
        "(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(assert (bvsgt x #x00000000))";

    let fp1 = LearnedConstraintCache::compute_fingerprint(script1);
    let fp2 = LearnedConstraintCache::compute_fingerprint(script2);
    let fp3 = LearnedConstraintCache::compute_fingerprint(script3);

    // Similar structure should have same prefix
    let prefix1 = fp1
        .split('_')
        .next()
        .expect("iterator should have next element");
    let prefix2 = fp2
        .split('_')
        .next()
        .expect("iterator should have next element");

    assert_eq!(
        prefix1, prefix2,
        "Similar problems should have same structural fingerprint"
    );
    assert_ne!(
        fp1, fp2,
        "Different content should have different full fingerprint"
    );
    assert_ne!(
        fp1, fp3,
        "Different logic should have different fingerprint"
    );
}

#[test]
fn test_cache_put_get() {
    let cache_path = std::env::temp_dir().join(format!(
        "nixie_test_learning_cache_{}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&cache_path);

    let mut cache = LearnedConstraintCache::new(Some(cache_path.clone()));

    let fingerprint = "test_fingerprint_12345";
    let clauses = vec![
        LearnedClause::new(vec![1, -2], 0.8),
        LearnedClause::new(vec![2, 3], 0.6),
    ];

    // Initially not cached
    assert!(
        cache
            .get(fingerprint)
            .expect("clock should be readable")
            .is_none()
    );

    // Put in cache
    cache
        .put(fingerprint, clauses.clone())
        .expect("clock should be readable");

    // Should be cached now
    let entry = cache
        .get(fingerprint)
        .expect("clock should be readable")
        .expect("key should exist in map");
    assert_eq!(entry.clauses.len(), 2);
    assert_eq!(entry.clauses[0].literals, vec![1, -2]);

    // Cleanup
    let _ = fs::remove_file(&cache_path);
}

#[test]
fn test_lru_eviction() {
    let cache_path = std::env::temp_dir().join(format!(
        "nixie_test_learning_lru_{}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&cache_path);

    let mut cache = LearnedConstraintCache::new(Some(cache_path.clone())).with_max_entries(2);

    // Add 2 entries
    cache
        .put("fp1", vec![LearnedClause::new(vec![1], 0.5)])
        .expect("clock should be readable");
    cache
        .put("fp2", vec![LearnedClause::new(vec![2], 0.5)])
        .expect("clock should be readable");

    assert_eq!(cache.entries.len(), 2);

    // Manually set different access times to ensure deterministic LRU behavior
    // fp1 has more recent access (larger timestamp), fp2 has older access
    if let Some(entry) = cache.entries.get_mut("fp1") {
        entry.last_access = 2000; // More recent
    }
    if let Some(entry) = cache.entries.get_mut("fp2") {
        entry.last_access = 1000; // Older, should be evicted
    }

    // Add 3rd entry - should evict fp2 (least recently used)
    cache
        .put("fp3", vec![LearnedClause::new(vec![3], 0.5)])
        .expect("clock should be readable");

    assert_eq!(cache.entries.len(), 2);
    assert!(cache.entries.contains_key("fp1"));
    assert!(!cache.entries.contains_key("fp2"));
    assert!(cache.entries.contains_key("fp3"));

    // Cleanup
    let _ = fs::remove_file(&cache_path);
}

#[test]
fn test_cache_persistence() {
    let cache_path = std::env::temp_dir().join(format!(
        "nixie_test_learning_persist_{}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&cache_path);

    // Create and populate cache
    {
        let mut cache = LearnedConstraintCache::new(Some(cache_path.clone()));
        cache
            .put(
                "persistent_fp",
                vec![LearnedClause::new(vec![1, 2, 3], 0.9)],
            )
            .expect("clock should be readable");
        cache.save_to_disk().expect("test operation should succeed");
    }

    // Load cache in a new instance
    {
        let mut cache = LearnedConstraintCache::new(Some(cache_path.clone()));
        let entry = cache
            .get("persistent_fp")
            .expect("clock should be readable")
            .expect("key should exist in map");
        assert_eq!(entry.clauses[0].literals, vec![1, 2, 3]);
    }

    // Cleanup
    let _ = fs::remove_file(&cache_path);
}

#[test]
fn test_cache_stats() {
    let cache_path = std::env::temp_dir().join(format!(
        "nixie_test_learning_stats_{}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&cache_path);

    let mut cache = LearnedConstraintCache::new(Some(cache_path.clone()));

    cache
        .put(
            "fp1",
            vec![
                LearnedClause::new(vec![1], 0.5),
                LearnedClause::new(vec![2], 0.5),
            ],
        )
        .expect("clock should be readable");
    cache
        .put("fp2", vec![LearnedClause::new(vec![3], 0.5)])
        .expect("clock should be readable");

    let stats = cache.stats();
    assert_eq!(stats.num_entries, 2);
    assert_eq!(stats.total_clauses, 3);

    // Cleanup
    let _ = fs::remove_file(&cache_path);
}

#[test]
fn test_merge_similar() {
    let cache_path = std::env::temp_dir().join(format!(
        "nixie_test_learning_merge_{}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&cache_path);

    let mut cache = LearnedConstraintCache::new(Some(cache_path.clone()));

    // Add entries with similar structural prefix
    cache
        .put("abc_123", vec![LearnedClause::with_lbd(vec![1, 2], 0.5, 2)])
        .expect("clock should be readable");
    cache
        .put("abc_456", vec![LearnedClause::with_lbd(vec![3, 4], 0.7, 1)])
        .expect("clock should be readable");
    cache
        .put("def_789", vec![LearnedClause::with_lbd(vec![5, 6], 0.6, 3)])
        .expect("clock should be readable");

    let merged = cache.merge_similar("abc_000");
    assert_eq!(merged.len(), 2);
    // Should be sorted by LBD (lower first)
    assert_eq!(merged[0].literals, vec![3, 4]); // LBD 1
    assert_eq!(merged[1].literals, vec![1, 2]); // LBD 2

    // Cleanup
    let _ = fs::remove_file(&cache_path);
}
