//! `tests`: tests for `multi_pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_config_default() {
    let config = MultiPatternConfig::default();
    assert_eq!(config.max_patterns, 5);
    assert!(config.enable_caching);
}

#[test]
fn test_matcher_creation() {
    let matcher = MultiPatternMatcher::new_default();
    assert_eq!(matcher.pattern_sets.len(), 0);
}

#[test]
fn test_shared_cache() {
    let mut cache = SharedPatternCache::new(100);
    let p = TermId(1);
    let t = TermId(2);

    assert!(cache.get(p, t).is_none());

    cache.insert(p, t, Some(Substitution::new()));
    assert!(cache.get(p, t).is_some());
}
