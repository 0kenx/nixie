//! `tests`: tests for `config`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_default_config() {
    let config = TheoryConfig::default();
    assert_eq!(config.simplex.max_pivots, 100_000);
    assert_eq!(config.lia.max_depth, 1000);
    assert_eq!(config.combination.max_lemma_cache_size, 10_000);
}

#[test]
fn test_fast_config() {
    let config = TheoryConfig::fast();
    assert_eq!(config.simplex.max_pivots, 50_000);
    assert_eq!(config.lia.max_depth, 5000);
}

#[test]
fn test_small_config() {
    let config = TheoryConfig::small();
    assert_eq!(config.simplex.max_pivots, 1_000);
    assert_eq!(config.lia.max_depth, 100);
    assert!(!config.simplex.enable_bound_tightening);
}
