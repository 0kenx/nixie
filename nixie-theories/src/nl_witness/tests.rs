//! `tests`: tests for `nl_witness`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn int(n: i64) -> BigInt {
    BigInt::from(n)
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(int(n), int(d))
}

#[test]
fn approximation_is_the_bracket_midpoint() {
    let value = AlgebraicValue {
        coefficients: vec![int(-2), int(0), int(1)],
        root_index: 2,
        lower: rat(3, 4),
        upper: rat(3, 2),
    };
    assert_eq!(value.approximation(), rat(9, 8));
}

/// The two arms are distinguishable and comparable – the map that carries
/// them is compared for equality inside `NlDispatchResult`.
#[test]
fn witness_values_compare_structurally() {
    let a = NlWitnessValue::Rational(rat(1, 2));
    let b = NlWitnessValue::Rational(rat(2, 4));
    let c = NlWitnessValue::Algebraic(AlgebraicValue {
        coefficients: vec![int(-2), int(0), int(1)],
        root_index: 1,
        lower: rat(-3, 2),
        upper: rat(-3, 4),
    });
    assert_eq!(a, b);
    assert_ne!(a, c);
}
