//! `tests`: tests for `poly`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigUint;

fn ctx() -> FieldCtx {
    FieldCtx::new(BigUint::from(97u32)).expect("prime")
}

fn mono(vars: &[(u32, u32)]) -> Monomial {
    Monomial::from_powers(vars.iter().map(|&(v, p)| (v, p)))
}

fn term_poly(f: &FieldCtx, v: i64, m: Monomial) -> MPoly {
    let mut p = MPoly::zero();
    p.add_term(f, m, &f.from_bigint(&num_bigint::BigInt::from(v)));
    p
}

#[test]
fn add_cancels_and_removes() {
    let f = ctx();
    let mut p = MPoly::zero();
    p.add_term(&f, mono(&[(0, 1)]), &f.from_biguint(&BigUint::from(5u8)));
    p.add_term(&f, mono(&[(0, 1)]), &f.from_biguint(&BigUint::from(92u8)));
    assert!(p.is_zero(), "5 + 92 = 0 mod 97 removes the term");
}

#[test]
fn mul_reduces_mod_p() {
    let f = ctx();
    let a = term_poly(&f, 50, mono(&[(0, 1)]));
    let b = term_poly(&f, 2, mono(&[(1, 1)]));
    let c = a.mul(&f, &b);
    // 50*2 = 100 = 3 mod 97
    assert_eq!(
        c.sorted_terms(MonomialOrder::GrLex),
        vec![(mono(&[(0, 1), (1, 1)]), f.from_biguint(&BigUint::from(3u8)))]
    );
}

#[test]
fn distributivity_over_add() {
    let f = ctx();
    let x = term_poly(&f, 1, mono(&[(0, 1)]));
    let y = term_poly(&f, 1, mono(&[(1, 1)]));
    let two = term_poly(&f, 2, Monomial::unit());
    let lhs = x.add(&f, &y).mul(&f, &two);
    let rhs = x.mul(&f, &two).add(&f, &y.mul(&f, &two));
    assert_eq!(lhs, rhs);
}

#[test]
fn leading_monomial_under_orders() {
    let f = ctx();
    let mut p = MPoly::zero();
    p.add_term(&f, mono(&[(0, 3)]), &f.one());
    p.add_term(&f, mono(&[(1, 1), (0, 1)]), &f.one());
    p.add_term(&f, mono(&[(1, 2)]), &f.one());
    // grevlex: x^3 vs x y vs y^2 – all degree-incomparable pairs? x^3
    // is degree 3, the others 2 → x^3 leads in graded orders.
    assert_eq!(p.lm(MonomialOrder::GRevLex), Some(mono(&[(0, 3)])));
    assert_eq!(p.lm(MonomialOrder::GrLex), Some(mono(&[(0, 3)])));
}

#[test]
fn monomial_arithmetic() {
    let a = mono(&[(0, 2), (1, 1)]);
    let b = mono(&[(0, 1), (2, 3)]);
    let prod = a.mul(&b);
    assert_eq!(prod, mono(&[(0, 3), (1, 1), (2, 3)]));
    assert!(monomial_divides(&a, &mono(&[(0, 1)])));
    assert!(!monomial_divides(&a, &mono(&[(0, 3)])));
    assert_eq!(
        monomial_div(&prod, &b),
        Some(mono(&[(0, 2), (1, 1)])),
        "prod / b = a"
    );
    assert_eq!(monomial_lcm(&a, &b), mono(&[(0, 2), (1, 1), (2, 3)]));
}

#[test]
fn eval_var_and_all() {
    let f = ctx();
    // p = 3x^2y + 2x + 1
    let mut p = MPoly::zero();
    p.add_term(
        &f,
        mono(&[(0, 2), (1, 1)]),
        &f.from_biguint(&BigUint::from(3u8)),
    );
    p.add_term(&f, mono(&[(0, 1)]), &f.from_biguint(&BigUint::from(2u8)));
    p.add_term(&f, Monomial::unit(), &f.one());
    // x := 5 → 75y + 11
    let ev = p.eval_var(&f, 0, &f.from_biguint(&BigUint::from(5u8)));
    assert_eq!(ev.n_terms(), 2);
    // full assignment x=5, y=6: 75*6 + 11 = 461 = 461 - 4*97 = 73
    let mut assignment = FxHashMap::default();
    assignment.insert(0u32, f.from_biguint(&BigUint::from(5u8)));
    assignment.insert(1u32, f.from_biguint(&BigUint::from(6u8)));
    assert_eq!(
        p.eval_all(&f, &assignment),
        f.from_biguint(&BigUint::from(73u8))
    );
}

#[test]
fn monic_normalizes_leading_coefficient() {
    let f = ctx();
    let mut p = MPoly::zero();
    p.add_term(&f, mono(&[(0, 2)]), &f.from_biguint(&BigUint::from(5u8)));
    p.add_term(&f, mono(&[(0, 1)]), &f.from_biguint(&BigUint::from(3u8)));
    let m = p.monic(&f, MonomialOrder::GrLex);
    assert_eq!(
        m.lc(MonomialOrder::GrLex),
        Some(&f.one()),
        "monic leading coefficient"
    );
    // and the value is preserved up to the unit 5^{-1}
    let inv5 = f
        .inv(&f.from_biguint(&BigUint::from(5u8)))
        .expect("5 invertible");
    assert_eq!(m, p.scale(&f, &inv5));
}
