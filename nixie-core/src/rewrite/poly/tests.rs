//! `tests`: tests for `poly`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_monomial_constant() {
    let m = Monomial::constant(rat(5));
    assert!(m.is_constant());
    assert!(!m.is_zero());
    assert_eq!(m.degree(), 0);
}

#[test]
fn test_monomial_var() {
    let m = Monomial::var(0);
    assert!(!m.is_constant());
    assert_eq!(m.degree(), 1);
}

#[test]
fn test_monomial_mul() {
    let m1 = Monomial::var(0); // x
    let m2 = Monomial::var(0); // x
    let prod = m1.mul(&m2); // x^2

    assert_eq!(prod.degree(), 2);
    assert_eq!(prod.vars.get(&0), Some(&2));
}

#[test]
fn test_polynomial_add() {
    let p1 = Polynomial::var(0); // x
    let p2 = Polynomial::var(1); // y
    let sum = p1.add(&p2); // x + y

    assert_eq!(sum.terms.len(), 2);
}

#[test]
fn test_polynomial_sub() {
    let p1 = Polynomial::var(0); // x
    let p2 = Polynomial::var(0); // x
    let diff = p1.sub(&p2); // 0

    assert!(diff.is_zero());
}

#[test]
fn test_polynomial_mul() {
    let p1 = Polynomial::var(0); // x
    let p2 = Polynomial::var(0); // x
    let prod = p1.mul(&p2); // x^2

    assert_eq!(prod.terms.len(), 1);
    assert_eq!(prod.degree(), 2);
}

#[test]
fn test_polynomial_constant() {
    let p = Polynomial::constant(rat(42));
    assert!(p.is_constant());
    assert_eq!(p.get_constant(), Some(rat(42)));
}

#[test]
fn test_polynomial_normalize() {
    // x + x = 2x
    let p1 = Polynomial::var(0);
    let p2 = Polynomial::var(0);
    let sum = p1.add(&p2);

    assert_eq!(sum.terms.len(), 1);
    assert_eq!(sum.leading_coeff(), Some(&rat(2)));
}

#[test]
fn test_polynomial_content() {
    // 6x + 4y has content 2
    let mut p = Polynomial::var(0).scale(&rat(6));
    p = p.add(&Polynomial::var(1).scale(&rat(4)));

    assert_eq!(p.content(), rat(2));
}

#[test]
fn test_polynomial_evaluate() {
    // p = 2x + 3y
    let mut p = Polynomial::var(0).scale(&rat(2));
    p = p.add(&Polynomial::var(1).scale(&rat(3)));

    let mut assignments = FxHashMap::default();
    assignments.insert(0, rat(5)); // x = 5
    assignments.insert(1, rat(7)); // y = 7

    // 2*5 + 3*7 = 10 + 21 = 31
    assert_eq!(p.evaluate(&assignments), rat(31));
}

#[test]
fn test_polynomial_substitute() {
    // p = x^2
    let p = Polynomial::var(0).mul(&Polynomial::var(0));

    // Substitute x -> (y + 1)
    let repl = Polynomial::var(1).add(&Polynomial::constant(rat(1)));
    let result = p.substitute(0, &repl);

    // Should be y^2 + 2y + 1
    assert_eq!(result.degree(), 2);
    assert_eq!(result.terms.len(), 3);
}

#[test]
fn test_polynomial_variables() {
    // p = x + 2y + 3z
    let mut p = Polynomial::var(0);
    p = p.add(&Polynomial::var(1).scale(&rat(2)));
    p = p.add(&Polynomial::var(2).scale(&rat(3)));

    let vars = p.variables();
    assert_eq!(vars, vec![0, 1, 2]);
}

#[test]
fn test_polynomial_neg() {
    let p = Polynomial::var(0).add(&Polynomial::constant(rat(1)));
    let neg = p.neg();

    // Should be -x - 1
    assert_eq!(neg.terms.len(), 2);
}
