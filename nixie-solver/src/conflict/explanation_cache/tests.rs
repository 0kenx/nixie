//! `tests`: tests for `explanation_cache`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_cache_creation() {
    let cache = ExplanationCache::default_config();
    assert!(cache.is_empty());
    assert_eq!(cache.len(), 0);
}

#[test]
fn test_insert_and_get() {
    use nixie_sat::Var;
    let mut cache = ExplanationCache::default_config();
    let key = 42;
    let literals = vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))];

    cache.insert(key, literals.clone(), None);
    assert_eq!(cache.len(), 1);

    let retrieved = cache.get(key).expect("key should exist in map");
    assert_eq!(retrieved.literals.len(), 2);
    assert_eq!(cache.stats().hits, 1);
}

#[test]
fn test_cache_miss() {
    let mut cache = ExplanationCache::default_config();
    let result = cache.get(999);
    assert!(result.is_none());
    assert_eq!(cache.stats().misses, 1);
}

#[test]
fn test_lru_eviction() {
    let config = CacheConfig {
        max_entries: 2,
        ..Default::default()
    };
    let mut cache = ExplanationCache::new(config);

    // Insert 3 entries (should evict first)
    cache.insert(1, vec![], None);
    cache.insert(2, vec![], None);
    cache.insert(3, vec![], None);

    assert_eq!(cache.len(), 2);
    assert_eq!(cache.stats().evictions, 1);

    // First entry should be evicted
    assert!(cache.get(1).is_none());
    assert!(cache.get(2).is_some());
    assert!(cache.get(3).is_some());
}

#[test]
fn test_hit_rate() {
    let mut cache = ExplanationCache::default_config();
    cache.insert(1, vec![], None);

    cache.get(1); // hit
    cache.get(2); // miss
    cache.get(1); // hit

    assert_eq!(cache.stats().hits, 2);
    assert_eq!(cache.stats().misses, 1);
    assert!((cache.stats().hit_rate() - 0.666).abs() < 0.01);
}

#[test]
fn test_clear() {
    let mut cache = ExplanationCache::default_config();
    cache.insert(1, vec![], None);
    cache.insert(2, vec![], None);

    cache.clear();
    assert!(cache.is_empty());
}

#[test]
fn test_proof_caching() {
    let mut cache = ExplanationCache::default_config();
    let key = 100;
    let proof = Some("(proof-term ...)".to_string());

    cache.insert(key, vec![], proof.clone());

    let retrieved = cache.get(key).expect("key should exist in map");
    assert_eq!(retrieved.proof, proof);
}

#[test]
fn test_stats() {
    let mut cache = ExplanationCache::default_config();
    cache.insert(1, vec![], None);
    cache.get(1);

    assert_eq!(cache.stats().cached, 1);
    assert_eq!(cache.stats().hits, 1);

    cache.reset_stats();
    assert_eq!(cache.stats().cached, 0);
    assert_eq!(cache.stats().hits, 0);
}
