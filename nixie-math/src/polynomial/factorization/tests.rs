//! `tests`: tests for `factorization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_polynomial_factorizer() {
    let factorizer = PolynomialFactorizer::new();
    assert_eq!(factorizer.stats.factorizations, 0);
}

#[test]
fn test_derivative() {
    // f(x) = x^2 + 2x + 1 -> f'(x) = 2x + 2
    let poly = vec![
        BigRational::one(),
        BigRational::from_integer(BigInt::from(2)),
        BigRational::one(),
    ];

    let deriv = PolynomialFactorizer::derivative(&poly);

    assert_eq!(deriv.len(), 2);
}

#[test]
fn test_evaluate() {
    // f(x) = x^2 - 1
    let poly = vec![
        BigRational::one(),
        BigRational::zero(),
        BigRational::from_integer(BigInt::from(-1)),
    ];

    let val = PolynomialFactorizer::evaluate(&poly, &BigRational::one());
    assert_eq!(val, BigRational::zero()); // f(1) = 0
}
