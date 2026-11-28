//! `tests`: tests for `elimination_strategies`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_engine_creation() {
    let engine = BvEliminationEngine::default_config();
    assert_eq!(engine.current_strategy(), EliminationStrategy::Hybrid);
}

#[test]
fn test_switch_strategy() {
    let mut engine = BvEliminationEngine::default_config();

    engine.switch_strategy(EliminationStrategy::BitBlast);
    assert_eq!(engine.current_strategy(), EliminationStrategy::BitBlast);
    assert_eq!(engine.stats().strategy_switches, 1);
}

#[test]
fn test_stats() {
    let mut engine = BvEliminationEngine::default_config();
    engine.stats.bitblast_eliminations = 5;

    assert_eq!(engine.stats().bitblast_eliminations, 5);

    engine.reset_stats();
    assert_eq!(engine.stats().bitblast_eliminations, 0);
}
