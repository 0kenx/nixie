//! `tests`: tests for `gcd_advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::polynomial::{Monomial, MonomialOrder, Term};
use num_bigint::BigInt;
use num_rational::BigRational;

#[test]
fn test_gcd_computer_creation() {
    let computer = AdvancedGcdComputer::default_config();
    assert_eq!(computer.stats().gcds_computed, 0);
}

#[test]
fn test_content() {
    let computer = AdvancedGcdComputer::default_config();

    // Polynomial: 6x + 9y (content = 3)
    let terms = vec![
        Term {
            coeff: BigRational::from(BigInt::from(6)),
            monomial: Monomial::from_var_power(0, 1),
        },
        Term {
            coeff: BigRational::from(BigInt::from(9)),
            monomial: Monomial::from_var_power(1, 1),
        },
    ];

    let poly = Polynomial {
        terms,
        order: MonomialOrder::Lex,
    };
    let content = computer.content(&poly);

    assert_eq!(content, BigInt::from(3));
}

#[test]
fn test_gcd_int() {
    assert_eq!(
        gcd_int(&BigInt::from(12), &BigInt::from(18)),
        BigInt::from(6)
    );
    assert_eq!(
        gcd_int(&BigInt::from(7), &BigInt::from(13)),
        BigInt::from(1)
    );
}
