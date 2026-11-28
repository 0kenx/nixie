//! `tests`: tests for `roots`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn ctx(p: u32) -> FieldCtx {
    FieldCtx::new(BigUint::from(p)).expect("odd prime")
}

fn poly(f: &FieldCtx, ints: &[i64]) -> UniPoly {
    UniPoly::from_coeffs(
        ints.iter()
            .map(|v| f.from_bigint(&num_bigint::BigInt::from(*v)))
            .collect(),
    )
}

fn roots_of(f: &FieldCtx, p: &UniPoly) -> Vec<BigUint> {
    let mut budget = RootBudget::new(1 << 34);
    roots(f, p, &mut budget)
        .expect("budget is huge")
        .expect("same")
        .into_iter()
        .map(|r| f.to_biguint(&r))
        .collect()
}

#[test]
fn linear_root() {
    let f = ctx(7);
    assert_eq!(roots_of(&f, &poly(&f, &[3, 1])), vec![BigUint::from(4u8)]); // x+3=0 → x=4
}

#[test]
fn quadratic_with_two_roots() {
    let f = ctx(7);
    // (x-1)(x-2) = x^2 -3x + 2
    let p = poly(&f, &[2, -3, 1]);
    assert_eq!(
        roots_of(&f, &p),
        vec![BigUint::from(1u8), BigUint::from(2u8)]
    );
}

#[test]
fn irreducible_quadratic_has_no_roots() {
    let f = ctx(7);
    // x^2 + 1 over F_7: -1 is a QR mod 7? 7 ≡ 3 mod 4 → no.
    let p = poly(&f, &[1, 0, 1]);
    assert!(roots_of(&f, &p).is_empty());
}

#[test]
fn roots_with_multiplicity_are_distinct() {
    let f = ctx(7);
    // (x-3)^3 = x^3 - 9x^2 + 27x - 27 ≡ x^3 + 5x^2 + 6x + 1 (mod 7)
    let p = poly(&f, &[-27, 27, -9, 1]);
    assert_eq!(roots_of(&f, &p), vec![BigUint::from(3u8)]);
}

#[test]
fn all_linear_factors_of_large_degree() {
    let f = ctx(11);
    // ∏_{i=0}^{4} (x - i) = x^5 - 10x^4 + 35x^3 - 50x^2 + 24x
    let p = poly(&f, &[0, 24, -50, 35, -10, 1]);
    let expected: Vec<BigUint> = (0..5u8).map(BigUint::from).collect();
    assert_eq!(roots_of(&f, &p), expected);
}

#[test]
fn field_polynomial_xp_minus_x_has_all_roots() {
    // x^p - x over F_7 splits completely: all 7 residues.
    let f = ctx(7);
    let xp = monomial_x(&f, 7);
    let p = xp.sub(&f, &monomial_x(&f, 1));
    let expected: Vec<BigUint> = (0..7u8).map(BigUint::from).collect();
    assert_eq!(roots_of(&f, &p), expected);
}

#[test]
fn deterministic_repeat_calls_agree() {
    let f = ctx(1_000_000_007);
    let p = poly(&f, &[5, 3, 1]); // x^2 + 3x + 5
    let a = roots_of(&f, &p);
    let b = roots_of(&f, &p);
    assert_eq!(a, b);
}

#[test]
fn budget_exhaustion_is_reported_not_guessed() {
    let f = ctx(1_000_000_007);
    let p = poly(&f, &[0, 24, -50, 35, -10, 1]);
    let mut tiny = RootBudget::new(10);
    let result = roots(&f, &p, &mut tiny);
    assert_eq!(result.unwrap_err(), RootError::Budget);
}

#[test]
fn constant_poly_has_no_roots() {
    let f = ctx(7);
    assert!(roots_of(&f, &poly(&f, &[5])).is_empty());
}
