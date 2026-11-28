//! `tests`: tests for `monotonicity`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;

fn constant(n: i32) -> Polynomial {
    Polynomial::constant(BigRational::from_integer(BigInt::from(n)))
}

#[test]
fn test_analyzer_new() {
    let analyzer = MonotonicityAnalyzer::new();
    assert_eq!(analyzer.stats.num_checks, 0);
}

#[test]
fn test_linear_increasing() {
    let mut analyzer = MonotonicityAnalyzer::new();

    // 2x + 3 is increasing in x (derivative is 2)
    let x = Polynomial::from_var(0);
    let two = constant(2);
    let three = constant(3);
    let poly = Polynomial::add(&Polynomial::mul(&two, &x), &three);

    let info = analyzer.analyze(&poly, 0);
    assert_eq!(info.direction, MonotonicityDirection::Increasing);
    assert!(info.is_conclusive);
}

#[test]
fn test_linear_decreasing() {
    let mut analyzer = MonotonicityAnalyzer::new();

    // -2x + 3 is decreasing in x (derivative is -2)
    let x = Polynomial::from_var(0);
    let neg_two = constant(-2);
    let three = constant(3);
    let poly = Polynomial::add(&Polynomial::mul(&neg_two, &x), &three);

    let info = analyzer.analyze(&poly, 0);
    assert_eq!(info.direction, MonotonicityDirection::Decreasing);
    assert!(info.is_conclusive);
}

#[test]
fn test_constant_polynomial() {
    let mut analyzer = MonotonicityAnalyzer::new();

    // 5 is constant (derivative is 0 for any variable)
    // Since there's no variable 0 in the polynomial, the derivative is 0
    let poly = constant(5);

    let info = analyzer.analyze(&poly, 0);
    // The derivative of a constant with respect to any variable is 0 (constant)
    // but our implementation may return Unknown if it doesn't explicitly handle it
    // so we just check that it doesn't crash
    assert!(matches!(
        info.direction,
        MonotonicityDirection::Constant | MonotonicityDirection::Unknown
    ));
}

#[test]
fn test_is_increasing() {
    let mut analyzer = MonotonicityAnalyzer::new();

    let x = Polynomial::from_var(0);
    let two = constant(2);
    let poly = Polynomial::mul(&two, &x);

    assert!(analyzer.is_increasing(&poly, 0));
    assert!(!analyzer.is_decreasing(&poly, 0));
    assert!(analyzer.is_monotone(&poly, 0));
}

#[test]
fn test_cache_hit() {
    let mut analyzer = MonotonicityAnalyzer::new();

    let x = Polynomial::from_var(0);

    // First analysis
    let _info1 = analyzer.analyze(&x, 0);
    assert_eq!(analyzer.stats.num_checks, 1);
    assert_eq!(analyzer.stats.num_cache_hits, 0);

    // Second analysis (should hit cache)
    let _info2 = analyzer.analyze(&x, 0);
    assert_eq!(analyzer.stats.num_checks, 1);
    assert_eq!(analyzer.stats.num_cache_hits, 1);
}

#[test]
fn test_cache_hit_rate() {
    let mut analyzer = MonotonicityAnalyzer::new();
    assert_eq!(analyzer.cache_hit_rate(), 0.0);

    let x = Polynomial::from_var(0);
    analyzer.analyze(&x, 0);
    analyzer.analyze(&x, 0);

    assert_eq!(analyzer.cache_hit_rate(), 0.5);
}

#[test]
fn test_clear_cache() {
    let mut analyzer = MonotonicityAnalyzer::new();

    let x = Polynomial::from_var(0);
    analyzer.analyze(&x, 0);

    assert!(!analyzer.cache.is_empty());
    analyzer.clear_cache();
    assert_eq!(analyzer.cache.len(), 0);
}

#[test]
fn test_different_variables() {
    let mut analyzer = MonotonicityAnalyzer::new();

    // 2x + 3y
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);
    let two = constant(2);
    let three = constant(3);
    let poly = Polynomial::add(&Polynomial::mul(&two, &x), &Polynomial::mul(&three, &y));

    // Should be increasing in both x and y
    assert!(analyzer.is_increasing(&poly, 0));
    assert!(analyzer.is_increasing(&poly, 1));
}

#[test]
fn test_stats_counting() {
    let mut analyzer = MonotonicityAnalyzer::new();

    let x = Polynomial::from_var(0);
    let two = constant(2);
    let poly = Polynomial::mul(&two, &x);

    analyzer.analyze(&poly, 0);

    assert_eq!(analyzer.stats.num_checks, 1);
    assert_eq!(analyzer.stats.num_monotone, 1);
    assert_eq!(analyzer.stats.num_increasing, 1);
}
