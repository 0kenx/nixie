//! `tests`: tests for `root_counting`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::{One, Zero};

#[test]
fn test_polynomial_creation() {
    let poly = Polynomial::new(vec![
        BigRational::from_integer(1.into()),
        BigRational::from_integer(2.into()),
        BigRational::from_integer(3.into()),
    ]);
    assert_eq!(poly.degree(), 2);
}

#[test]
fn test_polynomial_eval() {
    // p(x) = 1 + 2x + 3x^2
    let poly = Polynomial::new(vec![
        BigRational::from_integer(1.into()),
        BigRational::from_integer(2.into()),
        BigRational::from_integer(3.into()),
    ]);

    // p(0) = 1
    let val = poly.eval(&BigRational::zero());
    assert_eq!(val, BigRational::from_integer(1.into()));

    // p(1) = 1 + 2 + 3 = 6
    let val = poly.eval(&BigRational::one());
    assert_eq!(val, BigRational::from_integer(6.into()));
}

#[test]
fn test_polynomial_derivative() {
    // p(x) = 1 + 2x + 3x^2
    let poly = Polynomial::new(vec![
        BigRational::from_integer(1.into()),
        BigRational::from_integer(2.into()),
        BigRational::from_integer(3.into()),
    ]);

    // p'(x) = 2 + 6x
    let deriv = poly.derivative();
    assert_eq!(deriv.degree(), 1);
    assert_eq!(deriv.coeffs[0], BigRational::from_integer(2.into()));
    assert_eq!(deriv.coeffs[1], BigRational::from_integer(6.into()));
}

#[test]
fn test_descartes_rule() {
    let mut counter = RootCounter::default_config();

    // p(x) = x^2 - 1 (roots at ±1, one positive root)
    let poly = Polynomial::new(vec![
        BigRational::from_integer((-1).into()),
        BigRational::zero(),
        BigRational::from_integer(1.into()),
    ]);

    let count = counter.count_positive_roots_descartes(&poly);
    assert!(count >= 1); // Upper bound
}

#[test]
fn test_counter_creation() {
    let counter = RootCounter::default_config();
    assert_eq!(counter.stats().sturm_sequences, 0);
}

#[test]
fn test_stats() {
    let mut counter = RootCounter::default_config();
    counter.stats.sturm_sequences = 5;

    assert_eq!(counter.stats().sturm_sequences, 5);

    counter.reset_stats();
    assert_eq!(counter.stats().sturm_sequences, 0);
}
