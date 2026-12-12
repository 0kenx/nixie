//! Unit and exhaustive differential tests for [`super`] (`model::ops`).

use super::*;
use num_rational::BigRational;
use num_traits::{One, Zero};

#[test]
fn bool_ops_cover_truth_tables_and_arity() {
    assert_eq!(eval_bool_op(BoolOp::Not, &[true]), Some(false));
    assert_eq!(eval_bool_op(BoolOp::Not, &[false]), Some(true));
    assert_eq!(eval_bool_op(BoolOp::Not, &[]), None);

    assert_eq!(eval_bool_op(BoolOp::And, &[]), Some(true));
    assert_eq!(eval_bool_op(BoolOp::And, &[true, true]), Some(true));
    assert_eq!(eval_bool_op(BoolOp::And, &[true, false]), Some(false));

    assert_eq!(eval_bool_op(BoolOp::Or, &[]), Some(false));
    assert_eq!(eval_bool_op(BoolOp::Or, &[false, true]), Some(true));
    assert_eq!(eval_bool_op(BoolOp::Or, &[false, false]), Some(false));

    for a in [false, true] {
        for b in [false, true] {
            assert_eq!(eval_bool_op(BoolOp::Xor, &[a, b]), Some(a ^ b));
            assert_eq!(eval_bool_op(BoolOp::Implies, &[a, b]), Some(!a || b));
        }
    }
    assert_eq!(eval_bool_op(BoolOp::Xor, &[true]), None);
    assert_eq!(eval_bool_op(BoolOp::Implies, &[true]), None);
}

#[test]
fn cmp_ops_respect_exact_and_boundary_ambiguous_policies() {
    for (op, expected_lt, expected_eq_exact, expected_eq_ambig, expected_gt) in [
        (CmpOp::Lt, Some(true), Some(false), None, Some(false)),
        (CmpOp::Le, Some(true), Some(true), Some(true), Some(false)),
        (CmpOp::Gt, Some(false), Some(false), None, Some(true)),
        (CmpOp::Ge, Some(false), Some(true), Some(true), Some(true)),
    ] {
        assert_eq!(eval_cmp(op, Ordering::Less, Some(false)), expected_lt);
        assert_eq!(eval_cmp(op, Ordering::Less, None), expected_lt);
        assert_eq!(
            eval_cmp(op, Ordering::Equal, Some(false)),
            expected_eq_exact
        );
        assert_eq!(eval_cmp(op, Ordering::Equal, None), expected_eq_ambig);
        assert_eq!(eval_cmp(op, Ordering::Greater, Some(false)), expected_gt);
        assert_eq!(eval_cmp(op, Ordering::Greater, None), expected_gt);
    }
}

#[test]
fn int_div_mod_euclid_exhaustive_small_and_wide() {
    for a in -12i64..=12 {
        assert_eq!(
            eval_int_div_euclid(IntDivOp::Div, &BigInt::from(a), &BigInt::ZERO),
            None
        );
        assert_eq!(
            eval_int_div_euclid(IntDivOp::Mod, &BigInt::from(a), &BigInt::ZERO),
            None
        );
        for b in -12i64..=12 {
            if b == 0 {
                continue;
            }
            let ab = BigInt::from(a);
            let bb = BigInt::from(b);
            let q = eval_int_div_euclid(IntDivOp::Div, &ab, &bb).expect("nonzero divisor");
            let r = eval_int_div_euclid(IntDivOp::Mod, &ab, &bb).expect("nonzero divisor");
            assert_eq!(&q * &bb + &r, ab, "a={a}, b={b}");
            assert!(r >= BigInt::ZERO && r < BigInt::from(b.unsigned_abs()));
            assert_eq!(q, BigInt::from(a.div_euclid(b)));
            assert_eq!(r, BigInt::from(a.rem_euclid(b)));
        }
    }

    // Wide 128-bit negative dividend/divisor case.
    let big_a: BigInt = -(BigInt::from(1u128 << 100) + BigInt::from(7));
    let big_b = -BigInt::from(5);
    let q = eval_int_div_euclid(IntDivOp::Div, &big_a, &big_b).expect("wide div");
    let r = eval_int_div_euclid(IntDivOp::Mod, &big_a, &big_b).expect("wide mod");
    assert_eq!(&q * &big_b + &r, big_a);
    assert!(r >= BigInt::ZERO && r < BigInt::from(5));
}

#[test]
fn distinct_detects_duplicates_and_propagates_errors() {
    assert_eq!(
        eval_distinct(&[1, 2, 3], |a, b| Ok::<_, ()>(a == b)),
        Ok(true)
    );
    assert_eq!(
        eval_distinct(&[1, 2, 1], |a, b| Ok::<_, ()>(a == b)),
        Ok(false)
    );
    assert_eq!(
        eval_distinct(&[1, 2, 3], |a, b| if *a == 1 && *b == 3 {
            Err("boom")
        } else {
            Ok(a == b)
        }),
        Err("boom")
    );
}

#[test]
fn bv_ops_exhaustive_width_four_and_edge_cases() {
    let w = 4u32;
    for a in 0u64..16 {
        let ab = BigInt::from(a);
        assert_eq!(eval_bv_not(&ab, w), Some((BigInt::from((!a) & 0xf), w)));
        for b in 0u64..16 {
            let bb = BigInt::from(b);
            assert_eq!(
                eval_bv_binary(BvOp::Add, &ab, w, &bb, w),
                Some((BigInt::from((a + b) & 0xf), w))
            );
            assert_eq!(
                eval_bv_binary(BvOp::Sub, &ab, w, &bb, w),
                Some((BigInt::from(a.wrapping_sub(b) & 0xf), w))
            );
            assert_eq!(
                eval_bv_binary(BvOp::Mul, &ab, w, &bb, w),
                Some((BigInt::from((a * b) & 0xf), w))
            );
            assert_eq!(eval_bv_compare(BvCmpOp::Ult, &ab, w, &bb, w), Some(a < b));
            assert_eq!(eval_bv_compare(BvCmpOp::Ule, &ab, w, &bb, w), Some(a <= b));
            let sa = if a >= 8 { a as i64 - 16 } else { a as i64 };
            let sb = if b >= 8 { b as i64 - 16 } else { b as i64 };
            assert_eq!(eval_bv_compare(BvCmpOp::Slt, &ab, w, &bb, w), Some(sa < sb));
            assert_eq!(
                eval_bv_compare(BvCmpOp::Sle, &ab, w, &bb, w),
                Some(sa <= sb)
            );
            assert_eq!(eval_bv_equal(&ab, w, &bb, w), Some(a == b));
        }
    }
    // Width mismatches and invalid extracts decline cleanly.
    assert_eq!(
        eval_bv_binary(BvOp::Add, &BigInt::from(1), 4, &BigInt::from(1), 8),
        None
    );
    assert_eq!(
        eval_bv_binary(BvOp::Concat, &BigInt::from(0xa), 4, &BigInt::from(0x5), 4),
        Some((BigInt::from(0xa5), 8))
    );
    assert_eq!(eval_bv_extract(4, 0, &BigInt::from(0xf), 4), None);
    assert_eq!(eval_bv_extract(1, 2, &BigInt::from(0xf), 4), None);
    assert_eq!(
        eval_bv_extract(3, 1, &BigInt::from(0b1011), 4),
        Some((BigInt::from(0b101), 3))
    );
}

#[test]
fn eval_arith_folds_under_exact_policy() {
    struct ExactPolicy;
    impl NumericPolicy for ExactPolicy {
        type Num = BigRational;
        type Error = &'static str;

        fn zero(&self, _: bool) -> BigRational {
            BigRational::zero()
        }
        fn one(&self, _: bool) -> BigRational {
            BigRational::one()
        }
        fn neg(&self, a: &BigRational, _: bool) -> Result<BigRational, &'static str> {
            Ok(-a)
        }
        fn add(
            &self,
            a: &BigRational,
            b: &BigRational,
            _: bool,
        ) -> Result<BigRational, &'static str> {
            Ok(a + b)
        }
        fn sub(
            &self,
            a: &BigRational,
            b: &BigRational,
            _: bool,
        ) -> Result<BigRational, &'static str> {
            Ok(a - b)
        }
        fn mul(
            &self,
            a: &BigRational,
            b: &BigRational,
            _: bool,
        ) -> Result<BigRational, &'static str> {
            Ok(a * b)
        }
        fn div_euclid(
            &self,
            a: &BigRational,
            b: &BigRational,
        ) -> Result<BigRational, &'static str> {
            if !a.is_integer() || !b.is_integer() {
                return Err("not int");
            }
            eval_int_div_euclid(IntDivOp::Div, a.numer(), b.numer())
                .map(BigRational::from)
                .ok_or("div zero")
        }
        fn mod_euclid(
            &self,
            a: &BigRational,
            b: &BigRational,
        ) -> Result<BigRational, &'static str> {
            if !a.is_integer() || !b.is_integer() {
                return Err("not int");
            }
            eval_int_div_euclid(IntDivOp::Mod, a.numer(), b.numer())
                .map(BigRational::from)
                .ok_or("mod zero")
        }
        fn div_real(&self, a: &BigRational, b: &BigRational) -> Result<BigRational, &'static str> {
            if b.is_zero() {
                return Err("div zero");
            }
            Ok(a / b)
        }
        fn arity_error(&self, _: ArithOp, _: usize) -> &'static str {
            "arity"
        }
    }

    let r = |n: i64| BigRational::from(BigInt::from(n));
    assert_eq!(
        eval_arith(&ExactPolicy, ArithOp::Add, &[r(2), r(3), r(-1)], false),
        Ok(r(4))
    );
    assert_eq!(
        eval_arith(&ExactPolicy, ArithOp::Mul, &[r(2), r(3), r(-4)], false),
        Ok(r(-24))
    );
    assert_eq!(
        eval_arith(
            &ExactPolicy,
            ArithOp::Div { int_sorted: true },
            &[r(-7), r(2)],
            false
        ),
        Ok(r(-4))
    );
    assert_eq!(
        eval_arith(
            &ExactPolicy,
            ArithOp::Div { int_sorted: false },
            &[r(-7), r(2)],
            true
        ),
        Ok(BigRational::new(BigInt::from(-7), BigInt::from(2)))
    );
    assert_eq!(
        eval_arith(&ExactPolicy, ArithOp::Mod, &[r(-7), r(2)], false),
        Ok(r(1))
    );
    assert_eq!(
        eval_arith(&ExactPolicy, ArithOp::Neg, &[r(5)], false),
        Ok(r(-5))
    );
}
