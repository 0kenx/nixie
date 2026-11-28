//! `tests`: tests for `field`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn ctx(p: u64) -> FieldCtx {
    FieldCtx::new(BigUint::from(p)).expect("odd prime")
}

#[test]
fn round_trip_small_primes() {
    for p in [3u64, 5, 7, 11, 13, 97, 7919, 1_000_000_007] {
        let f = ctx(p);
        for x in 0..p.min(50) {
            let mont = f.from_biguint(&BigUint::from(x));
            assert_eq!(f.to_biguint(&mont), BigUint::from(x), "p={p} x={x}");
        }
    }
}

#[test]
fn field_axioms_hold() {
    // Commutativity, identity, inverse, distributivity on F_97.
    let f = ctx(97);
    let v: Vec<Limbs> = (0..20u64)
        .map(|x| f.from_biguint(&BigUint::from(x)))
        .collect();
    for a in &v {
        assert!(f.is_zero(&f.sub(a, a)));
        assert_eq!(f.add(a, &f.zero()), *a);
        assert_eq!(f.mul(a, &f.one()), *a);
        if !f.is_zero(a) {
            let inv = f.inv(a).expect("nonzero invertible");
            assert_eq!(f.mul(a, &inv), f.one());
        }
        for b in &v {
            assert_eq!(f.add(a, b), f.add(b, a));
            assert_eq!(f.mul(a, b), f.mul(b, a));
            for c in &v {
                // distributivity
                assert_eq!(f.mul(a, &f.add(b, c)), f.add(&f.mul(a, b), &f.mul(a, c)));
            }
        }
    }
}

#[test]
fn one_limb_and_four_limb_agree_with_bigint() {
    // Goldilocks p = 2^64 - 2^32 + 1 (1 limb) and BN254 scalar (4 limbs):
    // exactness pinned against BigUint arithmetic.
    let goldilocks: BigUint =
        (BigUint::from(1u8) << 64) - (BigUint::from(1u8) << 32) + BigUint::from(1u8);
    let f = FieldCtx::new(goldilocks.clone()).expect("goldilocks is an odd prime");
    assert_eq!(f.n_limbs(), 1);
    let a = f.from_biguint(&(goldilocks.clone() - 5u8));
    let b = f.from_biguint(&BigUint::from(123456789u64));
    let prod = f.mul(&a, &b);
    let expected = ((goldilocks.clone() - 5u8) * 123456789u64) % &goldilocks;
    assert_eq!(f.to_biguint(&prod), expected);

    let bn254: BigUint =
        "21888242871839275222246405745257275088548364400416034343698204186575808495617"
            .parse()
            .expect("parses");
    let f = FieldCtx::new(bn254.clone()).expect("BN254 scalar is an odd prime");
    assert_eq!(f.n_limbs(), 4);
    let a = f.from_biguint(&(bn254.clone() - 1u8));
    let b = f.from_biguint(&BigUint::from(7u8));
    // (p-1)*7 = -7 = p-7 mod p
    assert_eq!(f.to_biguint(&f.mul(&a, &b)), bn254.clone() - 7u8);
    // (p-1)^2 = 1 mod p
    assert_eq!(f.to_biguint(&f.square(&a)), BigUint::from(1u8));
}

#[test]
fn pow_matches_repeated_squaring() {
    let f = ctx(1_000_000_007);
    let a = f.from_biguint(&BigUint::from(3u8));
    let mut acc = f.one();
    for e in 0..40u64 {
        assert_eq!(f.pow(&a, &BigUint::from(e)), acc);
        acc = f.mul(&acc, &a);
    }
}

#[test]
fn negative_conversion() {
    let f = ctx(97);
    let neg_one = f.from_bigint(&num_bigint::BigInt::from(-1));
    assert_eq!(f.to_biguint(&neg_one), BigUint::from(96u8));
    let neg_big = f.from_bigint(&num_bigint::BigInt::from(-1000));
    // -1000 mod 97: 1000 = 10*97 + 30, so -1000 = -30 = 67
    assert_eq!(f.to_biguint(&neg_big), BigUint::from(67u8));
}

#[test]
fn batch_inversion_agrees_with_individual() {
    let f = ctx(7919);
    let values: Vec<Limbs> = (1..=30u64)
        .map(|x| f.from_biguint(&BigUint::from(x)))
        .chain(core::iter::once(f.zero()))
        .collect();
    let batched = f.batch_inv(&values);
    for (v, inv) in values.iter().zip(&batched) {
        match inv {
            Some(i) => assert_eq!(f.mul(v, i), f.one()),
            None => assert!(f.is_zero(v)),
        }
    }
}

#[test]
fn batch_inversion_with_leading_and_interior_zeros() {
    let f = ctx(13);
    let values: Vec<Limbs> = vec![
        f.zero(),
        f.from_biguint(&BigUint::from(2u8)),
        f.zero(),
        f.from_biguint(&BigUint::from(5u8)),
    ];
    let batched = f.batch_inv(&values);
    assert!(batched[0].is_none());
    assert!(batched[1].is_some());
    assert!(batched[2].is_none());
    assert!(batched[3].is_some());
}

#[test]
fn even_modulus_is_rejected() {
    assert!(FieldCtx::new(BigUint::from(2u8)).is_err());
    assert!(FieldCtx::new(BigUint::from(4u8)).is_err());
    assert!(FieldCtx::new(BigUint::from(1u8)).is_err());
    assert!(FieldCtx::new(BigUint::zero()).is_err());
}

#[test]
fn sub_neg_and_add_cancel_exactly() {
    let f = ctx(1_000_000_007);
    let a = f.from_biguint(&BigUint::from(999_999_999u64));
    let b = f.from_biguint(&BigUint::from(123u64));
    assert_eq!(f.add(&f.sub(&a, &b), &b), a.clone());
    assert_eq!(f.neg(&f.neg(&a)), a.clone());
}
