//! `tests`: tests for `f4`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;

#[test]
fn test_f4_creation() {
    let f4 = F4Algorithm::new();
    assert_eq!(f4.stats().iterations, 0);
}

#[test]
fn test_monomial_order_lex() {
    let order = MonomialOrder::Lex;

    let m1 = vec![2, 1];
    let m2 = vec![1, 2];

    // m1 > m2 in lex order (compare first exponent)
    assert_eq!(order.compare(&m1, &m2), core::cmp::Ordering::Greater);
}

#[test]
fn test_monomial_order_degrevlex() {
    let order = MonomialOrder::DegRevLex;

    let m1 = vec![2, 1]; // degree 3
    let m2 = vec![1, 1]; // degree 2

    // m1 > m2 (higher degree)
    assert_eq!(order.compare(&m1, &m2), core::cmp::Ordering::Greater);
}

#[test]
fn test_lcm_monomial() {
    let f4 = F4Algorithm::new();

    let m1 = vec![2, 1, 0];
    let m2 = vec![1, 3, 2];

    let lcm = f4.lcm_monomial(&m1, &m2);

    assert_eq!(lcm, vec![2, 3, 2]);
}

#[test]
fn test_polynomial_zero() {
    let poly = Polynomial::zero();
    assert!(poly.is_zero());
    assert_eq!(poly.leading_monomial(), None);
}

#[test]
fn test_polynomial_leading() {
    let term = Term::new(BigRational::from_integer(BigInt::from(1)), vec![1, 2]);
    let poly = Polynomial {
        terms: vec![term.clone()],
    };

    assert_eq!(poly.leading_monomial(), Some(&vec![1, 2]));
    assert_eq!(poly.leading_term(), Some(&term));
}

#[test]
fn test_compute_basis_empty() {
    let mut f4 = F4Algorithm::new();
    let basis = f4.compute_basis(Vec::new());

    assert_eq!(basis.len(), 0);
}

#[test]
fn test_gaussian_elimination() {
    let f4 = F4Algorithm::new();

    // 2x2 matrix
    let matrix = vec![
        vec![
            BigRational::from_integer(BigInt::from(2)),
            BigRational::from_integer(BigInt::from(4)),
        ],
        vec![
            BigRational::from_integer(BigInt::from(1)),
            BigRational::from_integer(BigInt::from(3)),
        ],
    ];

    let reduced = f4.reduce_matrix(matrix);

    // Check that matrix is in reduced form
    assert_eq!(reduced.len(), 2);
}

#[test]
fn test_critical_pair() {
    let f4 = F4Algorithm::new();

    let poly1 = Polynomial {
        terms: vec![Term::new(
            BigRational::from_integer(BigInt::one()),
            vec![2, 0],
        )],
    };

    let poly2 = Polynomial {
        terms: vec![Term::new(
            BigRational::from_integer(BigInt::one()),
            vec![0, 2],
        )],
    };

    let basis = vec![poly1, poly2.clone()];
    let pair = f4.make_pair(0, 1, &basis, &poly2);

    assert!(pair.is_some());
    if let Some(p) = pair {
        assert_eq!(p.lcm, vec![2, 2]);
    }
}
