//! `tests`: tests for `detection`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn make_coeffs(pairs: &[(u32, i64)]) -> HashMap<u32, Rational64> {
    pairs
        .iter()
        .map(|&(var, coef)| (var, Rational64::from_integer(coef)))
        .collect()
}

#[test]
fn test_constant_constraint() {
    let mut detector = UtvpiDetector::new();
    let coeffs = make_coeffs(&[]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::Constant);
}

#[test]
fn test_upper_bound() {
    let mut detector = UtvpiDetector::new();
    let coeffs = make_coeffs(&[(1, 1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(10), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::UpperBound);
    assert_eq!(detected.var1, Some(1));
    assert_eq!(detected.coef1, 1);
}

#[test]
fn test_lower_bound() {
    let mut detector = UtvpiDetector::new();
    let coeffs = make_coeffs(&[(1, -1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(10), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::LowerBound);
    assert_eq!(detected.var1, Some(1));
    assert_eq!(detected.coef1, -1);
}

#[test]
fn test_difference_constraint() {
    let mut detector = UtvpiDetector::new();
    // x - y ≤ 5
    let coeffs = make_coeffs(&[(1, 1), (2, -1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::Difference);
}

#[test]
fn test_sum_constraint() {
    let mut detector = UtvpiDetector::new();
    // x + y ≤ 5
    let coeffs = make_coeffs(&[(1, 1), (2, 1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::Sum);
}

#[test]
fn test_negative_sum() {
    let mut detector = UtvpiDetector::new();
    // -x - y ≤ 5
    let coeffs = make_coeffs(&[(1, -1), (2, -1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_some());
    let detected = result.expect("test operation should succeed");
    assert_eq!(detected.kind, UtConstraintKind::NegativeSum);
}

#[test]
fn test_non_utvpi_three_vars() {
    let mut detector = UtvpiDetector::new();
    // x + y + z ≤ 5 (not UTVPI - 3 variables)
    let coeffs = make_coeffs(&[(1, 1), (2, 1), (3, 1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_none());
}

#[test]
fn test_non_utvpi_non_unit_coef() {
    let mut detector = UtvpiDetector::new();
    // 2x + y ≤ 5 (not UTVPI - coefficient is 2)
    let coeffs = make_coeffs(&[(1, 2), (2, 1)]);
    let result = detector.detect(&coeffs, Rational64::from_integer(5), false);

    assert!(result.is_none());
}

#[test]
fn test_is_utvpi() {
    let detector = UtvpiDetector::new();

    assert!(detector.is_utvpi(&make_coeffs(&[])));
    assert!(detector.is_utvpi(&make_coeffs(&[(1, 1)])));
    assert!(detector.is_utvpi(&make_coeffs(&[(1, 1), (2, -1)])));
    assert!(!detector.is_utvpi(&make_coeffs(&[(1, 1), (2, 1), (3, 1)])));
    assert!(!detector.is_utvpi(&make_coeffs(&[(1, 2), (2, 1)])));
}

#[test]
fn test_stats() {
    let mut detector = UtvpiDetector::new();

    detector.detect(&make_coeffs(&[(1, 1)]), Rational64::from_integer(5), false);
    detector.detect(&make_coeffs(&[(1, 2)]), Rational64::from_integer(5), false);
    detector.detect(
        &make_coeffs(&[(1, 1), (2, 1)]),
        Rational64::from_integer(5),
        false,
    );

    let stats = detector.stats();
    assert_eq!(stats.total_checked, 3);
    assert_eq!(stats.utvpi_detected, 2);
    assert_eq!(stats.non_utvpi, 1);
}
