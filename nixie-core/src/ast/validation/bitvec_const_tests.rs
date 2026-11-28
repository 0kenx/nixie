//! `bitvec_const_tests`: tests for `validation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::{Model, TermManager};

fn bv(value: u128, width: u32) -> ModelValue {
    ModelValue::from_bitvec_bits(BigUint::from(value), width)
}

#[test]
fn test_bitvec_const_wider_than_64_is_not_truncated() {
    // `2^64 + 5` in 128 bits shares its low 64 bits with plain `5`.
    // Truncating to the low 64 bits made the two constants equal, so a
    // model could be certified against an assertion it does not satisfy.
    let mut manager = TermManager::new();
    let big = BigInt::from(1u128 << 64) + BigInt::from(5);
    let wide = manager.mk_bitvec(big, 128);

    // The constant now evaluates exactly instead of being squeezed into
    // a `u64` (or refused for being too wide).
    let model = Model::new();
    assert_eq!(
        eval_term(wide, &manager, &model),
        Some(bv((1u128 << 64) + 5, 128))
    );

    // The wrong-certification path: a model claiming `x = 5` used to
    // satisfy `x = 2^64 + 5`, because the constant was truncated to its
    // low 64 bits before the comparison. It is now decisively refuted.
    let bv128 = manager.sorts.bitvec(128);
    let x = manager.mk_var("x", bv128);
    let eq = manager.mk_eq(x, wide);
    let mut wrong = Model::new();
    wrong.assign_bitvec(x, 5, 128);

    assert_eq!(
        eval_term(eq, &manager, &wrong),
        Some(ModelValue::Bool(false))
    );
    // The assertion is now decided, and decided *against* the model:
    // `Ok(false)`, not the "cannot evaluate" error it used to be.
    assert_eq!(validate_assertion(eq, &manager, &wrong).ok(), Some(false));
    assert_eq!(validate_model(&[eq], &manager, &wrong).ok(), Some(false));

    // ... and the model that really does assign `2^64 + 5` validates.
    let mut right = Model::new();
    right.assign_bitvec_big(x, (BigUint::one() << 64u32) + BigUint::from(5u32), 128);
    assert_eq!(
        eval_term(eq, &manager, &right),
        Some(ModelValue::Bool(true))
    );
    assert_eq!(validate_assertion(eq, &manager, &right).ok(), Some(true));
    assert_eq!(validate_model(&[eq], &manager, &right).ok(), Some(true));
}

#[test]
fn test_bitvec_const_is_reduced_modulo_width() {
    let mut manager = TermManager::new();
    let model = Model::new();

    // 260 mod 2^8 = 4
    let over = manager.mk_bitvec(BigInt::from(260), 8);
    assert_eq!(eval_term(over, &manager, &model), Some(bv(4, 8)));

    // -1 mod 2^8 = 255 (two's-complement bit pattern)
    let neg = manager.mk_bitvec(BigInt::from(-1), 8);
    assert_eq!(eval_term(neg, &manager, &model), Some(bv(255, 8)));

    // -1 in 128 bits is 128 one-bits, not 64.
    let neg_wide = manager.mk_bitvec(BigInt::from(-1), 128);
    assert_eq!(
        eval_term(neg_wide, &manager, &model),
        Some(ModelValue::BitVec {
            value: crate::ast::model::bitvec_mask(128),
            width: 128
        })
    );
}

#[test]
fn test_bitvec_const_width_64_is_exact() {
    let mut manager = TermManager::new();
    let model = Model::new();
    let value = BigInt::from(u64::MAX);
    let term = manager.mk_bitvec(value, 64);
    assert_eq!(
        eval_term(term, &manager, &model),
        Some(bv(u128::from(u64::MAX), 64))
    );
}

#[test]
fn test_bitvec_width_mask_rejects_only_width_zero() {
    assert_eq!(bitvec_width_mask(0), None);
    assert_eq!(bitvec_width_mask(1), Some(BigUint::one()));
    assert_eq!(bitvec_width_mask(64), Some(BigUint::from(u64::MAX)));
    assert_eq!(bitvec_width_mask(128), Some(BigUint::from(u128::MAX)));
    // Widths past 64 are masks, not failures, any more.
    assert_eq!(bitvec_width_mask(256).map(|m| m.count_ones()), Some(256));
}

#[test]
fn test_bv_not_of_wide_value_is_exact() {
    let mut manager = TermManager::new();
    let bv128 = manager.sorts.bitvec(128);
    let x = manager.mk_var("x", bv128);
    let not_x = manager.mk_bv_not(x);

    let mut model = Model::new();
    model.assign_bitvec(x, 0, 128);
    // `!0` at 128 bits is 128 one-bits – the full width, not the low 64.
    assert_eq!(
        eval_term(not_x, &manager, &model),
        Some(ModelValue::BitVec {
            value: crate::ast::model::bitvec_mask(128),
            width: 128
        })
    );
}

#[test]
fn test_bv_and_of_wide_values_is_exact() {
    let mut manager = TermManager::new();
    let bv128 = manager.sorts.bitvec(128);
    let x = manager.mk_var("x", bv128);
    let y = manager.mk_var("y", bv128);
    let and = manager.mk_bv_and(x, y);

    let mut model = Model::new();
    let high = BigUint::one() << 100u32;
    model.assign_bitvec_big(x, high.clone() + BigUint::from(3u32), 128);
    model.assign_bitvec_big(y, high.clone() + BigUint::from(1u32), 128);
    assert_eq!(
        eval_term(and, &manager, &model),
        Some(ModelValue::BitVec {
            value: high + BigUint::one(),
            width: 128
        })
    );
}

#[test]
fn test_wide_bitvec_arithmetic_and_signed_operations_are_exact() {
    let mut manager = TermManager::new();
    let bv128 = manager.sorts.bitvec(128);
    let x = manager.mk_var("x", bv128);
    let one = manager.mk_bitvec(BigInt::one(), 128);
    let zero = manager.mk_bitvec(BigInt::zero(), 128);
    let max = manager.mk_bitvec(BigInt::from(-1), 128);
    let min_bits = BigUint::one() << 127u32;

    let mut model = Model::new();
    model.assign_bitvec_big(x, min_bits.clone(), 128);

    let wrap = manager.mk_bv_add(max, one);
    assert_eq!(eval_term(wrap, &manager, &model), Some(bv(0, 128)));

    let signed_lt = manager.mk_bv_slt(x, one);
    assert_eq!(
        eval_term(signed_lt, &manager, &model),
        Some(ModelValue::Bool(true))
    );

    let shift = manager.mk_bitvec(BigInt::from(127), 128);
    let ashr = manager.mk_bv_ashr(x, shift);
    assert_eq!(
        eval_term(ashr, &manager, &model),
        Some(ModelValue::BitVec {
            value: crate::ast::model::bitvec_mask(128),
            width: 128,
        })
    );

    // SMT-LIB's totalized signed division maps a negative dividend divided
    // by zero to one (the negation of the unsigned all-ones quotient).
    let sdiv_zero = manager.mk_bv_sdiv(x, zero);
    assert_eq!(eval_term(sdiv_zero, &manager, &model), Some(bv(1, 128)));
}

#[test]
fn test_wide_bitvec_concat_and_extract_are_exact() {
    let mut manager = TermManager::new();
    let hi = manager.mk_bitvec(BigInt::from(0x12_3456_789au64), 40);
    let lo = manager.mk_bitvec(BigInt::from(0xbc_def0_1234u64), 40);
    let concat = manager.mk_bv_concat(hi, lo);
    let extracted = manager.mk_bv_extract(75, 36, concat);
    let expected =
        ((BigUint::from(0x12_3456_789au64) << 40u32) | BigUint::from(0xbc_def0_1234u64)) >> 36u32;

    assert_eq!(
        eval_term(extracted, &manager, &Model::new()),
        Some(ModelValue::from_bitvec_bits(expected, 40))
    );
}

#[test]
fn test_ast_validator_uses_euclidean_integer_division() {
    let mut manager = TermManager::new();
    let minus_seven = manager.mk_int(-7);
    let two = manager.mk_int(2);
    let div = manager.mk_div(minus_seven, two);
    let modulo = manager.mk_mod(minus_seven, two);

    assert_eq!(
        eval_term(div, &manager, &Model::new()),
        Some(ModelValue::Int(BigInt::from(-4)))
    );
    assert_eq!(
        eval_term(modulo, &manager, &Model::new()),
        Some(ModelValue::Int(BigInt::one()))
    );
}
