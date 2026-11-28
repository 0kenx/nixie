//! `tests`: tests for `uni_poly`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn ctx() -> FieldCtx {
    FieldCtx::new(BigUint::from(97u32)).expect("97 is prime")
}

fn poly(f: &FieldCtx, ints: &[i64]) -> UniPoly {
    UniPoly::from_coeffs(
        ints.iter()
            .map(|&v| f.from_bigint(&num_bigint::BigInt::from(v)))
            .collect(),
    )
}

#[test]
fn degree_and_trim() {
    let f = ctx();
    assert_eq!(poly(&f, &[]).degree(), None);
    assert_eq!(poly(&f, &[0, 0, 5]).degree(), Some(2));
    assert_eq!(poly(&f, &[1, 2, 0, 0]).degree(), Some(1));
}

#[test]
fn add_sub_mul_round_trip() {
    let f = ctx();
    let a = poly(&f, &[1, 2, 3]);
    let b = poly(&f, &[5, 7]);
    let sum = a.add(&f, &b);
    assert_eq!(sum, poly(&f, &[6, 9, 3]));
    // a - (a + b) = -b, and (a - b) + b = a.
    assert_eq!(a.sub(&f, &sum), poly(&f, &[-5, -7]));
    assert_eq!(a.sub(&f, &b).add(&f, &b), a);
    // (1 + 2x + 3x²)(5 + 7x) = 5 + 17x + 29x² + 21x³  (mod 97)
    assert_eq!(a.mul(&f, &b), poly(&f, &[5, 17, 29, 21]));
}

#[test]
fn divrem_is_exact() {
    let f = ctx();
    let a = poly(&f, &[5, 17, 29, 21]);
    let b = poly(&f, &[5, 7]);
    let (q, r) = a.divrem(&f, &b).expect("b is nonzero");
    assert_eq!(q, poly(&f, &[1, 2, 3]));
    assert!(r.is_zero());
    // A remainder case: x^2 + 1 divided by x + 1 gives x - 1 rem 2.
    let a = poly(&f, &[1, 0, 1]);
    let b = poly(&f, &[1, 1]);
    let (q, r) = a.divrem(&f, &b).expect("nonzero divisor");
    assert_eq!(q, poly(&f, &[96, 1])); // x - 1
    assert_eq!(r, poly(&f, &[2]));
    // Reconstruction identity.
    let rebuilt = q.mul(&f, &b).add(&f, &r);
    assert_eq!(rebuilt.monic(&f), a.monic(&f));
}

#[test]
fn divrem_by_zero_is_refused() {
    let f = ctx();
    let a = poly(&f, &[1, 1]);
    assert!(a.divrem(&f, &UniPoly::zero()).is_none());
}

#[test]
fn gcd_of_coprime_is_one() {
    let f = ctx();
    let a = poly(&f, &[1, 1]); // x + 1
    let b = poly(&f, &[2, 1]); // x + 2
    assert_eq!(a.gcd(&f, &b), UniPoly::constant(&f, &f.one()));
    // (x+1) shares a factor with itself.
    assert_eq!(a.gcd(&f, &a), poly(&f, &[1, 1]).monic(&f));
}

#[test]
fn pow_mod_matches_direct_pow_then_reduce() {
    let f = ctx();
    let base = poly(&f, &[3, 1, 4]); // 3 + x + 4x^2
    let m = poly(&f, &[1, 0, 1, 1]); // 1 + x^2 + x^3
    // e = 13
    let via_mod = base.pow_mod(&f, &BigUint::from(13u32), &m);
    let mut direct = UniPoly::constant(&f, &f.one());
    for _ in 0..13 {
        direct = direct.mul(&f, &base);
    }
    assert_eq!(via_mod, direct.reduce_mod(&f, &m));
}

#[test]
fn derivative_and_squarefree() {
    let f = ctx();
    // (x+1)^2 = x^2 + 2x + 1: squarefree part is x+1.
    let a = poly(&f, &[1, 2, 1]);
    assert_eq!(a.squarefree_part(&f), poly(&f, &[1, 1]));
    // A squarefree polynomial is its own squarefree part.
    let b = poly(&f, &[1, 1, 1]);
    assert_eq!(b.squarefree_part(&f), b.monic(&f));
}

#[test]
fn eval_horner() {
    let f = ctx();
    let a = poly(&f, &[1, 2, 3]);
    let x = f.from_biguint(&BigUint::from(5u32));
    // 1 + 2*5 + 3*25 = 86
    assert_eq!(a.eval(&f, &x), f.from_biguint(&BigUint::from(86u32)));
}
