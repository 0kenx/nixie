//! `tests`: tests for `factor`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = FactorTactic::default_config();
    assert_eq!(tactic.stats().polynomials_factored, 0);
}

#[test]
fn test_monomial_degree() {
    let mut exponents = FxHashMap::default();
    exponents.insert(0, 2); // x^2
    exponents.insert(1, 3); // y^3

    let monomial = Monomial { exponents };
    assert_eq!(monomial.degree(), 5);
}

#[test]
fn test_polynomial_constant() {
    let poly = Polynomial::constant(42);
    assert_eq!(poly.degree(), 0);
    assert!(poly.is_univariate());
}

#[test]
fn test_gcd_coefficients() {
    let mut terms = FxHashMap::default();
    terms.insert(Monomial::one(), 6);

    let mut exponents = FxHashMap::default();
    exponents.insert(0, 1);
    let x = Monomial { exponents };
    terms.insert(x, 9);

    let poly = Polynomial { terms };
    assert_eq!(poly.gcd_coefficients(), 3);
}
