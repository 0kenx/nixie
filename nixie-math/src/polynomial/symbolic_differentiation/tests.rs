//! `tests`: tests for `symbolic_differentiation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_symbolic_differentiator() {
    let diff = SymbolicDifferentiator::new();
    assert_eq!(diff.stats.derivatives_computed, 0);
}

#[test]
fn test_derivative_constant() {
    let mut diff = SymbolicDifferentiator::new();

    // f(x) = 5
    let poly = vec![BigRational::from_integer(BigInt::from(5))];
    let deriv = diff.derivative(&poly);

    assert_eq!(deriv.len(), 1);
    assert!(deriv[0].is_zero());
}

#[test]
fn test_derivative_linear() {
    let mut diff = SymbolicDifferentiator::new();

    // f(x) = 3x + 2
    let poly = vec![
        BigRational::from_integer(BigInt::from(3)),
        BigRational::from_integer(BigInt::from(2)),
    ];

    let deriv = diff.derivative(&poly);

    assert_eq!(deriv.len(), 1);
    assert_eq!(deriv[0], BigRational::from_integer(BigInt::from(3)));
}

#[test]
fn test_derivative_quadratic() {
    let mut diff = SymbolicDifferentiator::new();

    // f(x) = x² + 2x + 1 → f'(x) = 2x + 2
    let poly = vec![
        BigRational::one(),
        BigRational::from_integer(BigInt::from(2)),
        BigRational::one(),
    ];

    let deriv = diff.derivative(&poly);

    assert_eq!(deriv.len(), 2);
    assert_eq!(deriv[0], BigRational::from_integer(BigInt::from(2)));
    assert_eq!(deriv[1], BigRational::from_integer(BigInt::from(2)));
}

#[test]
fn test_nth_derivative() {
    let mut diff = SymbolicDifferentiator::new();

    // f(x) = x³ = x³ + 0x² + 0x + 0
    let poly = vec![
        BigRational::one(),
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
    ];

    // f'(x) = 3x²
    let deriv1 = diff.nth_derivative(&poly, 1);
    assert_eq!(deriv1[0], BigRational::from_integer(BigInt::from(3)));

    // f''(x) = 6x
    let deriv2 = diff.nth_derivative(&poly, 2);
    assert_eq!(deriv2[0], BigRational::from_integer(BigInt::from(6)));

    // f'''(x) = 6
    let deriv3 = diff.nth_derivative(&poly, 3);
    assert_eq!(deriv3[0], BigRational::from_integer(BigInt::from(6)));

    // f⁽⁴⁾(x) = 0
    let deriv4 = diff.nth_derivative(&poly, 4);
    assert!(deriv4[0].is_zero());
}

#[test]
fn test_gradient() {
    let mut diff = SymbolicDifferentiator::new();

    // f(x, y) represented as polynomial in x (simplified)
    let poly = vec![
        BigRational::one(),
        BigRational::from_integer(BigInt::from(2)),
    ];

    let grad = diff.gradient(&poly, 2);
    assert_eq!(grad.partials.len(), 2);
}

#[test]
fn test_factorial() {
    let diff = SymbolicDifferentiator::new();

    assert_eq!(diff.factorial(0), BigInt::one());
    assert_eq!(diff.factorial(1), BigInt::one());
    assert_eq!(diff.factorial(5), BigInt::from(120));
}

#[test]
fn test_stats() {
    let mut diff = SymbolicDifferentiator::new();

    let poly = vec![BigRational::one(), BigRational::zero()];
    diff.derivative(&poly);

    assert_eq!(diff.stats().derivatives_computed, 1);

    diff.reset_stats();
    assert_eq!(diff.stats().derivatives_computed, 0);
}
