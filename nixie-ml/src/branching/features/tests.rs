//! `tests`: tests for `features`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_branching_features_normalize() {
    let mut features = BranchingFeatures::from_vec(vec![1.0, 2.0, 3.0, 4.0, 5.0]);
    features.normalize();

    assert!((features.features[0] - 0.0).abs() < 1e-10);
    assert!((features.features[4] - 1.0).abs() < 1e-10);
}

#[test]
fn test_var_stats() {
    let mut stats = VarStats::default();

    stats.update_conflict();
    stats.update_propagation();
    stats.update_decision(true);

    assert_eq!(stats.conflict_count, 1);
    assert_eq!(stats.propagation_count, 1);
    assert_eq!(stats.decision_count, 1);
    assert_eq!(stats.positive_count, 1);
}

#[test]
fn test_var_stats_phase_consistency() {
    let mut stats = VarStats::default();

    stats.update_decision(true);
    stats.update_decision(true);
    stats.update_decision(false);

    let consistency = stats.phase_consistency();
    assert!((consistency - 0.666).abs() < 0.01);
}

#[test]
fn test_feature_extractor() {
    let extractor = FeatureExtractor::new(15);

    let features = extractor.extract(0);
    assert_eq!(features.dim(), 15);
    assert!(features.features.iter().all(|&f| f.is_finite()));
}

#[test]
fn test_feature_extractor_updates() {
    let mut extractor = FeatureExtractor::new(15);

    extractor.update_conflict(0, 3.0);
    extractor.update_propagation(0);
    extractor.update_decision(0, true, 5);

    let stats = extractor
        .get_stats(0)
        .expect("test operation should succeed");
    assert_eq!(stats.conflict_count, 1);
    assert_eq!(stats.propagation_count, 1);
    assert_eq!(stats.decision_count, 1);
}

#[test]
fn test_feature_cache() {
    let mut cache = FeatureCache::new(10);

    let features = BranchingFeatures::from_vec(vec![1.0, 2.0, 3.0]);
    cache.insert(0, features);

    assert!(cache.get(0).is_some());
    assert!(cache.get(1).is_none());

    cache.invalidate(0);
    assert!(cache.get(0).is_none());
}

#[test]
fn test_feature_cache_eviction() {
    let mut cache = FeatureCache::new(2);

    cache.insert(0, BranchingFeatures::from_vec(vec![1.0]));
    cache.insert(1, BranchingFeatures::from_vec(vec![2.0]));
    cache.insert(2, BranchingFeatures::from_vec(vec![3.0]));

    // Cache should have only 2 entries (oldest evicted)
    assert_eq!(cache.cache.len(), 2);
}
