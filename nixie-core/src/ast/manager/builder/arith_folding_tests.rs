//! `arith_folding_tests`: tests for `builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::Zero;

fn int_const_value(t: TermId, m: &TermManager) -> Option<BigInt> {
    match &m.get(t)?.kind {
        TermKind::IntConst(v) => Some(v.clone()),
        _ => None,
    }
}

fn real_const_value(t: TermId, m: &TermManager) -> Option<Rational64> {
    match &m.get(t)?.kind {
        TermKind::RealConst(v) => Some(*v),
        _ => None,
    }
}

/// The exact wide-literal sum that used to panic inside `num-rational`
/// when the solver's `Ratio<i64>` accumulator folded it at parse time
/// (and to *silently wrap* in release): `i64::MAX + 1` folds to the
/// exact `2^63` `BigInt` constant at construction.
#[test]
fn wide_addition_folds_exactly_in_bigint() {
    let mut m = TermManager::new();
    let max = m.mk_int(i64::MAX);
    let one = m.mk_int(1);
    let sum = m.mk_add([max, one]);
    assert_eq!(int_const_value(sum, &m), Some(BigInt::from(2u32).pow(63)));
    // ...and a wide literal that only fits together as 2^64.
    let wide = m.mk_int(BigInt::from(2u32).pow(64) - 1);
    assert_eq!(
        int_const_value(m.mk_add([wide, one]), &m),
        Some(BigInt::from(2u32).pow(64))
    );
}

#[test]
fn partial_add_folding_collects_numerals_at_the_end() {
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    // (+ x 1 2) -> (+ x 3)
    let t = m.mk_add([x, one, two]);
    match &m.get(t).expect("term").kind {
        TermKind::Add(args) => {
            assert_eq!(args.len(), 2);
            assert_eq!(args[0], x);
            assert_eq!(int_const_value(args[1], &m), Some(BigInt::from(3)));
        }
        other => panic!("expected Add, got {other:?}"),
    }
    // (+ x 1 -1) -> x
    let neg_one = m.mk_int(-1);
    assert_eq!(m.mk_add([x, one, neg_one]), x);
    // (+ 1 -1) -> 0
    let zero_sum = m.mk_add([one, neg_one]);
    assert_eq!(int_const_value(zero_sum, &m), Some(BigInt::zero()));
}

#[test]
fn sub_neg_mul_fold_on_uniform_numerals() {
    let mut m = TermManager::new();
    let five = m.mk_int(5);
    let two = m.mk_int(2);
    assert_eq!(
        int_const_value(m.mk_sub(five, two), &m),
        Some(BigInt::from(3))
    );
    // i64::MIN negation is exact in BigInt.
    let min = m.mk_int(i64::MIN);
    let negated = m.mk_neg(min);
    assert_eq!(int_const_value(negated, &m), Some(-BigInt::from(i64::MIN)));
    // A product past i64 width folds exactly, and with no surviving
    // factors collapses to the numeral itself.
    let f1 = m.mk_int(1i64 << 40);
    let f2 = m.mk_int(1i64 << 40);
    let big = m.mk_mul([f1, f2]);
    assert_eq!(int_const_value(big, &m), Some(BigInt::from(2u32).pow(80)));
    // (* x 1) -> x, (* x 0) -> 0
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let one = m.mk_int(1);
    let zero = m.mk_int(0);
    assert_eq!(m.mk_mul([x, one]), x);
    assert_eq!(
        int_const_value(m.mk_mul([x, zero]), &m),
        Some(BigInt::zero())
    );
}

/// Euclidean `div`/`mod` fold exactly, on every sign combination, and a
/// zero divisor never folds (SMT-LIB: uninterpreted).
#[test]
/// Identity folds for a constant ±1 divisor over a SYMBOLIC dividend
/// (Z3's `arith_rewriter` policy): `div(t, 1) = t`, `div(t, -1) = -t`,
/// `mod(t, ±1) = 0`.  Folding removes the term from the div-axiom feed
/// entirely – the gap survey's pure-equality GCD class stayed `unknown`
/// with the Div node present and refutes by GCD once folded.
fn div_mod_by_pm_one_fold_to_identity_over_symbolic_dividend() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let one = m.mk_int(1);
    let neg_one = m.mk_int(-1);
    // div(x, 1) = x on hash-consed identity.
    assert_eq!(m.mk_div(x, one), x);
    // mod(x, 1) = mod(x, -1) = 0.
    assert_eq!(int_const_value(m.mk_mod(x, one), &m), Some(BigInt::zero()));
    assert_eq!(
        int_const_value(m.mk_mod(x, neg_one), &m),
        Some(BigInt::zero())
    );
    // div(x, -1) = -x: a Neg node over x (not a Div node).
    let dn = m.mk_div(x, neg_one);
    match &m.get(dn).expect("term").kind {
        TermKind::Neg(inner) => assert_eq!(*inner, x),
        other => panic!("expected Neg(x), got {other:?}"),
    }
    // Nested through a sum: the fold composes with arithmetic.
    let three = m.mk_int(3);
    let three_x = m.mk_mul([three, x]);
    let d = m.mk_div(x, one);
    let summed = m.mk_add([three_x, d]);
    match &m.get(summed).expect("term").kind {
        TermKind::Add(args) => {
            assert!(args.contains(&three_x) && args.contains(&x))
        }
        other => panic!("expected Add, got {other:?}"),
    }
}

#[test]
fn div_mod_fold_euclidean_and_never_on_zero() {
    let mut m = TermManager::new();
    for (a, b, q, r) in [
        (7i64, 2i64, 3i64, 1i64), // 7 = 2*3 + 1
        (7, -2, -3, 1),           // 7 = (-2)(-3) + 1
        (-7, 2, -4, 1),           // -7 = 2*(-4) + 1
        (-7, -2, 4, 1),           // -7 = (-2)*4 + 1
    ] {
        let ma = m.mk_int(a);
        let mb = m.mk_int(b);
        assert_eq!(
            int_const_value(m.mk_div(ma, mb), &m),
            Some(BigInt::from(q)),
            "div {a} {b}"
        );
        assert_eq!(
            int_const_value(m.mk_mod(ma, mb), &m),
            Some(BigInt::from(r)),
            "mod {a} {b}"
        );
    }
    // The i64-overflow corner: Euclidean (div i64::MIN -1) = 2^63 with
    // remainder 0 -- exact in `BigInt`, where an i64 path would overflow.
    let min = m.mk_int(i64::MIN);
    let neg_one = m.mk_int(-1);
    assert_eq!(
        int_const_value(m.mk_div(min, neg_one), &m),
        Some(BigInt::from(2u32).pow(63))
    );
    assert_eq!(
        int_const_value(m.mk_mod(min, neg_one), &m),
        Some(BigInt::zero())
    );
    // Zero divisor: the term must survive as a Div/Mod node.
    let five = m.mk_int(5);
    let zero = m.mk_int(0);
    let dz = m.mk_div(five, zero);
    assert!(matches!(
        &m.get(dz).expect("term").kind,
        TermKind::Div(_, _)
    ));
    let mz = m.mk_mod(five, zero);
    assert!(matches!(
        &m.get(mz).expect("term").kind,
        TermKind::Mod(_, _)
    ));
}

/// Real folding is exact where representable and refused (not approximated)
/// where not.
#[test]
fn real_folding_is_exact_or_refused() {
    let mut m = TermManager::new();
    let half = m.mk_real(Rational64::new(1, 2));
    // (+ 0.5 0.5) -> 1.0
    let sum = m.mk_add([half, half]);
    assert_eq!(real_const_value(sum, &m), Some(Rational64::from_integer(1)));
    // (/ 1.0 4.0) -> 0.25
    let one = m.mk_real(Rational64::from_integer(1));
    let four = m.mk_real(Rational64::from_integer(4));
    assert_eq!(
        real_const_value(m.mk_div(one, four), &m),
        Some(Rational64::new(1, 4))
    );
    // A zero real product collapses to the REAL zero (sort preserved).
    let x_real = m.mk_var("xr", m.sorts.real_sort);
    let r_zero = m.mk_real(Rational64::zero());
    let prod = m.mk_mul([x_real, r_zero]);
    assert!(matches!(
        &m.get(prod).expect("term").kind,
        TermKind::RealConst(r) if r.is_zero()
    ));
}
