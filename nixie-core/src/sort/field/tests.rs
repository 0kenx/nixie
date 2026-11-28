//! `tests`: tests for `field`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn prime_fields_intern() {
    let mut t = FieldTable::new();
    let f7 = t.intern_prime(BigUint::from(7u8)).expect("7 is prime");
    let again = t.intern_prime(BigUint::from(7u8)).expect("re-intern");
    assert_eq!(f7, again);
    assert_eq!(t.len(), 1);
    assert_eq!(t.modulus(f7), Some(&BigUint::from(7u8)));
}

#[test]
fn composite_orders_error_honestly() {
    let mut t = FieldTable::new();
    for bad in [0u64, 1, 4, 6, 9, 15, 100, 1_000_000] {
        let err = t
            .intern_prime(BigUint::from(bad))
            .expect_err("composite order must not intern");
        assert!(!err.to_string().is_empty());
    }
    assert!(t.is_empty(), "no composite may be interned");
}

#[test]
fn big_zk_prime_interns_as_probable_prime() {
    // BN254 scalar field modulus (a 254-bit prime).
    let p: BigUint =
        "21888242871839275222246405745257275088548364400416034343698204186575808495617"
            .parse()
            .expect("decimal parses");
    let mut t = FieldTable::new();
    let id = t
        .intern_prime(p.clone())
        .expect("BN254 scalar modulus is prime");
    match t.get(id).expect("interned").primality() {
        Primality::ProbablePrime(rounds) => assert!(rounds >= 32, "many bases used"),
        other => panic!("254-bit prime must be ProbablePrime, got {other:?}"),
    }
}

#[test]
fn deterministic_verdicts_repeat() {
    let p: BigUint =
        "21888242871839275222246405745257275088548364400416034343698204186575808495617"
            .parse()
            .expect("decimal parses");
    let mut a = FieldTable::new();
    let mut b = FieldTable::new();
    assert_eq!(
        a.intern_prime(p.clone()).expect("prime"),
        b.intern_prime(p).expect("prime")
    );
}

#[test]
fn small_primes_are_verified() {
    let mut t = FieldTable::new();
    for p in [2u64, 3, 5, 7, 11, 13, 97, 7919, 1_000_003, 999_999_937] {
        let id = t.intern_prime(BigUint::from(p)).expect("prime");
        assert_eq!(
            t.get(id).expect("interned").primality(),
            Primality::Verified
        );
    }
}

#[test]
fn reduce_is_exact_and_positive() {
    let mut t = FieldTable::new();
    let f7 = t.intern_prime(BigUint::from(7u8)).expect("prime");
    let neg = num_bigint::BigInt::from(-1i64);
    assert_eq!(t.reduce(f7, &neg), Some(num_bigint::BigInt::from(6i64)));
    assert_eq!(
        t.reduce(f7, &num_bigint::BigInt::from(15i64)),
        Some(num_bigint::BigInt::from(1i64))
    );
}
