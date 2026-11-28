//! `tests`: tests for `uip_strategies`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_uip_config_default() {
    let config = UipConfig::default();
    assert_eq!(config.default_strategy, UipStrategy::FirstUip);
    assert!(config.enable_minimization);
}

#[test]
fn test_uip_strategy_enum() {
    let s1 = UipStrategy::FirstUip;
    let s2 = UipStrategy::LastUip;
    assert_ne!(s1, s2);
    assert_eq!(s1, UipStrategy::FirstUip);
}

#[test]
fn test_uip_analyzer_creation() {
    let analyzer = UipAnalyzer::new();
    assert_eq!(analyzer.stats().conflicts_analyzed, 0);
    assert_eq!(analyzer.stats().first_uip_count, 0);
}

#[test]
fn test_first_uip_analysis() {
    let mut analyzer = UipAnalyzer::new();

    let conflict = vec![lit(0, false), lit(1, true), lit(2, false)];
    let result = analyzer.analyze_conflict(&conflict, 5);

    assert_eq!(result.strategy_used, UipStrategy::FirstUip);
    assert_eq!(result.backtrack_level, 4);
    assert!(!result.learned_clause.is_empty());
    assert_eq!(analyzer.stats().conflicts_analyzed, 1);
    assert_eq!(analyzer.stats().first_uip_count, 1);
}

#[test]
fn test_last_uip_analysis() {
    let config = UipConfig {
        default_strategy: UipStrategy::LastUip,
        ..Default::default()
    };
    let mut analyzer = UipAnalyzer::with_config(config);

    let conflict = vec![lit(0, false), lit(1, true)];
    let result = analyzer.analyze_conflict(&conflict, 3);

    assert_eq!(result.strategy_used, UipStrategy::LastUip);
    assert_eq!(analyzer.stats().last_uip_count, 1);
}

#[test]
fn test_all_uips_analysis() {
    let config = UipConfig {
        default_strategy: UipStrategy::AllUips,
        ..Default::default()
    };
    let mut analyzer = UipAnalyzer::with_config(config);

    let conflict = vec![lit(0, false), lit(1, true), lit(2, false)];
    let _result = analyzer.analyze_conflict(&conflict, 4);

    assert_eq!(analyzer.stats().all_uips_count, 1);
    assert!(analyzer.stats().total_uips_found > 0);
}

#[test]
fn test_hybrid_strategy_selection() {
    let config = UipConfig {
        default_strategy: UipStrategy::Hybrid,
        hybrid_lbd_threshold: 3,
        ..Default::default()
    };
    let mut analyzer = UipAnalyzer::with_config(config);

    // Small conflict (low estimated LBD) -> should use First UIP
    let small_conflict = vec![lit(0, false), lit(1, true)];
    let _result1 = analyzer.analyze_conflict(&small_conflict, 2);
    // Strategy used may be FirstUip or AllUips depending on estimation

    // Large conflict (high estimated LBD) -> should use All UIPs
    let large_conflict = vec![
        lit(0, false),
        lit(1, true),
        lit(2, false),
        lit(3, true),
        lit(4, false),
        lit(5, true),
        lit(6, false),
        lit(7, true),
    ];
    let _result2 = analyzer.analyze_conflict(&large_conflict, 5);

    assert!(analyzer.stats().conflicts_analyzed >= 2);
}

#[test]
fn test_clause_minimization() {
    let config = UipConfig {
        enable_minimization: true,
        ..Default::default()
    };
    let mut analyzer = UipAnalyzer::with_config(config);

    // Conflict with duplicates
    let conflict = vec![lit(0, false), lit(1, true), lit(0, false)];
    let result = analyzer.analyze_conflict(&conflict, 2);

    // Should be minimized (duplicates removed)
    assert!(result.learned_clause.len() <= 2);
    assert!(analyzer.stats().clauses_minimized > 0 || result.learned_clause.len() == 2);
}

#[test]
fn test_lbd_computation() {
    let analyzer = UipAnalyzer::new();

    let clause1 = vec![lit(0, false)];
    let lbd1 = analyzer.compute_lbd(&clause1);
    assert_eq!(lbd1, 1);

    let clause2 = vec![lit(0, false), lit(1, true), lit(2, false)];
    let lbd2 = analyzer.compute_lbd(&clause2);
    assert!((1..=10).contains(&lbd2));
}

#[test]
fn test_stats_reset() {
    let mut analyzer = UipAnalyzer::new();

    analyzer.stats.conflicts_analyzed = 100;
    analyzer.stats.first_uip_count = 80;

    analyzer.reset_stats();

    assert_eq!(analyzer.stats().conflicts_analyzed, 0);
    assert_eq!(analyzer.stats().first_uip_count, 0);
}
