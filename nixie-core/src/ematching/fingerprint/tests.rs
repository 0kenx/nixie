//! `tests`: tests for `fingerprint`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

fn setup() -> TermManager {
    TermManager::new()
}

#[test]
fn test_fingerprint_creation() {
    let fp = TermFingerprint::new(12345);
    assert_eq!(fp.hash(), 12345);
}

#[test]
fn test_fingerprint_combine() {
    let fp1 = TermFingerprint::new(111);
    let fp2 = TermFingerprint::new(222);
    let combined = fp1.combine(fp2);

    // Combined fingerprint should be different from originals
    assert_ne!(combined.hash(), fp1.hash());
    assert_ne!(combined.hash(), fp2.hash());
}

#[test]
fn test_fingerprint_config_default() {
    let config = FingerprintConfig::default();
    assert!(config.enable_cache);
    assert_eq!(config.max_cache_size, 100000);
    assert!(config.structural_hashing);
}

#[test]
fn test_cache_creation() {
    let cache = FingerprintCache::new_default();
    assert_eq!(cache.hits, 0);
    assert_eq!(cache.misses, 0);
}

#[test]
fn test_compute_simple_fingerprint() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new(FingerprintConfig {
        enable_cache: false,
        structural_hashing: false,
        ..Default::default()
    });

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let fp = cache.compute(x, &manager);

    // Should get consistent fingerprints
    let fp2 = cache.compute(x, &manager);
    assert_eq!(fp.hash(), fp2.hash());
}

#[test]
fn test_compute_structural_fingerprint() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);

    // Different terms should have different fingerprints
    let fp_x = cache.compute(x, &manager);
    let fp_five = cache.compute(five, &manager);
    assert_ne!(fp_x.hash(), fp_five.hash());

    // Same term should have same fingerprint
    let fp_x2 = cache.compute(x, &manager);
    assert_eq!(fp_x.hash(), fp_x2.hash());
}

#[test]
fn test_fingerprint_caching() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let x = manager.mk_var("x", manager.sorts.int_sort);

    // First access should be a miss
    cache.compute(x, &manager);
    assert_eq!(cache.misses, 1);
    assert_eq!(cache.hits, 0);

    // Second access should be a hit
    cache.compute(x, &manager);
    assert_eq!(cache.misses, 1);
    assert_eq!(cache.hits, 1);
}

#[test]
fn test_cache_invalidation() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let x = manager.mk_var("x", manager.sorts.int_sort);

    // Compute and cache
    cache.compute(x, &manager);
    assert_eq!(cache.cache.len(), 1);

    // Invalidate
    cache.invalidate(x);
    assert_eq!(cache.cache.len(), 0);

    // Next access should be a miss again
    let old_misses = cache.misses;
    cache.compute(x, &manager);
    assert_eq!(cache.misses, old_misses + 1);
}

#[test]
fn test_cache_clear() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    cache.compute(x, &manager);
    cache.compute(y, &manager);

    assert_eq!(cache.cache.len(), 2);
    assert!(cache.misses > 0);

    cache.clear();
    assert_eq!(cache.cache.len(), 0);
    assert_eq!(cache.hits, 0);
    assert_eq!(cache.misses, 0);
}

#[test]
fn test_hit_rate() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let x = manager.mk_var("x", manager.sorts.int_sort);

    // 1 miss
    cache.compute(x, &manager);
    // 2 hits
    cache.compute(x, &manager);
    cache.compute(x, &manager);

    let hit_rate = cache.hit_rate();
    assert!((hit_rate - 2.0 / 3.0).abs() < 0.01);
}

#[test]
fn test_structural_vs_simple() {
    let mut manager = setup();

    let mut cache_structural = FingerprintCache::new(FingerprintConfig {
        structural_hashing: true,
        ..Default::default()
    });

    let mut cache_simple = FingerprintCache::new(FingerprintConfig {
        structural_hashing: false,
        ..Default::default()
    });

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let fp_struct = cache_structural.compute(f_x, &manager);
    let fp_simple = cache_simple.compute(f_x, &manager);

    // They may be different due to different hashing strategies
    // (not guaranteed, but likely in practice)
    // Main point: both should be consistent
    let fp_struct2 = cache_structural.compute(f_x, &manager);
    let fp_simple2 = cache_simple.compute(f_x, &manager);

    assert_eq!(fp_struct.hash(), fp_struct2.hash());
    assert_eq!(fp_simple.hash(), fp_simple2.hash());
}

#[test]
fn test_compute_fingerprint_function() {
    let mut manager = setup();
    let x = manager.mk_var("x", manager.sorts.int_sort);

    let fp1 = compute_fingerprint(x, &manager);
    let fp2 = compute_fingerprint(x, &manager);

    // Should be consistent
    assert_eq!(fp1.hash(), fp2.hash());
}

#[test]
fn test_complex_term_fingerprint() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sum = manager.mk_add([x, y]);
    let product = manager.mk_mul([x, y]);

    let fp_sum = cache.compute(sum, &manager);
    let fp_product = cache.compute(product, &manager);

    // Different operations should have different fingerprints
    assert_ne!(fp_sum.hash(), fp_product.hash());
}

#[test]
fn test_max_cache_size() {
    let mut manager = setup();
    let mut cache = FingerprintCache::new(FingerprintConfig {
        enable_cache: true,
        max_cache_size: 2,
        ..Default::default()
    });

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);

    cache.compute(x, &manager);
    cache.compute(y, &manager);
    assert_eq!(cache.cache.len(), 2);

    // Third term should not be cached (at limit)
    cache.compute(z, &manager);
    assert_eq!(cache.cache.len(), 2);
}
