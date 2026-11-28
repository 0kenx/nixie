//! `tests`: tests for `structure_analyzer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;

fn constant(n: i32) -> Polynomial {
    Polynomial::constant(BigRational::from_integer(BigInt::from(n)))
}

#[test]
fn test_analyzer_new() {
    let analyzer = StructureAnalyzer::new();
    assert_eq!(analyzer.polynomials.len(), 0);
}

#[test]
fn test_linear_detection() {
    let mut analyzer = StructureAnalyzer::new();

    // Linear: 2x + 3y + 5 = 0
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);
    let two = constant(2);
    let three = constant(3);
    let five = constant(5);

    let poly = Polynomial::add(&Polynomial::mul(&two, &x), &Polynomial::mul(&three, &y));
    let poly = Polynomial::add(&poly, &five);

    analyzer.add_polynomial(poly);

    let stats = analyzer.analyze();
    assert!(stats.is_linear());
    assert_eq!(analyzer.classify(), ProblemClass::Linear);
}

#[test]
fn test_quadratic_detection() {
    let mut analyzer = StructureAnalyzer::new();

    // Quadratic: x² + y = 0
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);
    let x_squared = Polynomial::mul(&x, &x);
    let poly = Polynomial::add(&x_squared, &y);

    analyzer.add_polynomial(poly);

    let stats = analyzer.analyze();
    assert!(stats.is_quadratic());
    assert_eq!(analyzer.classify(), ProblemClass::Quadratic);
}

#[test]
fn test_univariate_detection() {
    let mut analyzer = StructureAnalyzer::new();

    // Univariate: x³ - 2x + 1 = 0
    let x = Polynomial::from_var(0);
    let x_cubed = Polynomial::mul(&Polynomial::mul(&x, &x), &x);
    let two = constant(2);
    let one = constant(1);
    let two_x = Polynomial::mul(&two, &x);
    let poly = Polynomial::sub(&x_cubed, &two_x);
    let poly = Polynomial::add(&poly, &one);

    analyzer.add_polynomial(poly);

    let stats = analyzer.analyze();
    assert!(stats.is_univariate());
}

#[test]
fn test_sparsity() {
    let mut analyzer = StructureAnalyzer::new();

    // Add constraints using only 2 variables out of many
    // Create 5 constraints, each using 2 out of 20 total variables
    for i in 0..5 {
        let x = Polynomial::from_var(i * 4);
        let y = Polynomial::from_var(i * 4 + 1);
        let poly = Polynomial::add(&x, &y);
        analyzer.add_polynomial(poly);
    }

    let stats = analyzer.analyze();
    // With 20 variables and average of 2 per constraint, sparsity = 2/20 = 0.1 < 0.3
    assert!(stats.is_sparse());
}
