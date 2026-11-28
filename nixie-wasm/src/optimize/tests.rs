//! `tests`: tests for `optimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_opt_config_levels() {
    let dev = OptimizationConfig::development();
    assert_eq!(dev.level, OptLevel::None);
    assert!(!dev.dead_code_elimination);

    let prod = OptimizationConfig::production();
    assert_eq!(prod.level, OptLevel::Basic);

    let aggressive = OptimizationConfig::aggressive();
    assert_eq!(aggressive.level, OptLevel::Aggressive);
    assert!(aggressive.dead_code_elimination);
    assert!(aggressive.strip_symbols);
}

#[test]
fn test_cargo_opt_level() {
    assert_eq!(OptimizationConfig::development().cargo_opt_level(), "0");
    assert_eq!(OptimizationConfig::production().cargo_opt_level(), "2");
    assert_eq!(OptimizationConfig::aggressive().cargo_opt_level(), "s");
    assert_eq!(OptimizationConfig::maximum().cargo_opt_level(), "z");
}

#[test]
fn test_optimization_stats() {
    let stats = OptimizationStats {
        original_size: 10_000_000,
        optimized_size: 5_000_000,
        compressed_size: Some(2_000_000),
        optimization_time_ms: 1500.0,
        functions_eliminated: 100,
        symbols_stripped: 500,
    };

    assert_eq!(stats.reduction_percent(), 50.0);
    assert_eq!(stats.compression_ratio(), Some(2.5));
}

#[test]
fn test_format_size() {
    assert_eq!(OptimizationStats::format_size(500), "500 B");
    assert_eq!(OptimizationStats::format_size(2048), "2.00 KB");
    assert_eq!(OptimizationStats::format_size(2_097_152), "2.00 MB");
}
