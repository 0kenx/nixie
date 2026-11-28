//! `tests`: tests for `ematching`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_ematching_config_default() {
    let config = EmatchingConfig::default();
    assert_eq!(config.max_instances_per_round, 1000);
    assert_eq!(config.max_total_instances, 100000);
    assert!(config.use_relevancy);
    assert!(config.use_mod_time);
}

#[test]
fn test_ematching_engine_creation() {
    let config = EmatchingConfig::default();
    let _engine = EmatchingEngine::new(config);
    // Just verify it constructs without error
}
