//! `tests`: tests for `heuristics`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_config_default() {
    let config = HeuristicConfig::default();
    assert_eq!(config.strategy, HeuristicStrategy::Hybrid);
}
