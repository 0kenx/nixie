//! `tests`: tests for `interpolation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_point_creation() {
    let p = Point::from_ints(1, 2);
    assert_eq!(p.x, BigRational::from_integer(1.into()));
    assert_eq!(p.y, BigRational::from_integer(2.into()));
}

#[test]
fn test_lagrange_linear() {
    let mut interpolator = PolynomialInterpolator::default_config();

    let points = vec![Point::from_ints(0, 1), Point::from_ints(1, 3)];

    let poly = interpolator
        .lagrange(&points)
        .expect("interpolation failed");

    // Should get p(x) = 1 + 2x
    let y0 = interpolator.evaluate(&poly, &BigRational::zero());
    let y1 = interpolator.evaluate(&poly, &BigRational::one());

    assert_eq!(y0, BigRational::from_integer(1.into()));
    assert_eq!(y1, BigRational::from_integer(3.into()));
}

#[test]
fn test_lagrange_quadratic() {
    let mut interpolator = PolynomialInterpolator::default_config();

    // Points for x^2: (0,0), (1,1), (2,4)
    let points = vec![
        Point::from_ints(0, 0),
        Point::from_ints(1, 1),
        Point::from_ints(2, 4),
    ];

    let poly = interpolator
        .lagrange(&points)
        .expect("interpolation failed");

    // Verify at interpolation points
    for point in &points {
        let y = interpolator.evaluate(&poly, &point.x);
        assert_eq!(y, point.y);
    }
}

#[test]
fn test_newton_linear() {
    let mut interpolator = PolynomialInterpolator::default_config();

    let points = vec![Point::from_ints(0, 1), Point::from_ints(1, 3)];

    let poly = interpolator.newton(&points).expect("interpolation failed");

    let y0 = interpolator.evaluate(&poly, &BigRational::zero());
    let y1 = interpolator.evaluate(&poly, &BigRational::one());

    assert_eq!(y0, BigRational::from_integer(1.into()));
    assert_eq!(y1, BigRational::from_integer(3.into()));
}

#[test]
fn test_duplicate_x_error() {
    let mut interpolator = PolynomialInterpolator::default_config();

    let points = vec![Point::from_ints(0, 1), Point::from_ints(0, 2)];

    let result = interpolator.lagrange(&points);
    assert!(matches!(result, Err(InterpolationError::DuplicateXValue)));
}

#[test]
fn test_stats() {
    let mut interpolator = PolynomialInterpolator::default_config();
    assert_eq!(interpolator.stats().interpolations, 0);

    let points = vec![Point::from_ints(0, 0), Point::from_ints(1, 1)];
    let _ = interpolator.lagrange(&points);

    assert_eq!(interpolator.stats().interpolations, 1);
}
