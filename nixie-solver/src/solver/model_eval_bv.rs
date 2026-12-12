//! Exact bit-vector values for the shared iterative model evaluator.
//!
//! The fork already checked BV atoms through a separate evaluator. Migrating
//! upstream's value representation lets mixed Boolean/BV DAGs use one heap
//! stack and one memo, including certificate equalities. Arithmetic stays in
//! `nixie_core::ast::bv_fold`; malformed width combinations decline.

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
use super::EvalVal;
use super::model_eval::EvalOutcome;
#[cfg(not(feature = "std"))]
use crate::prelude::*;
use nixie_core::ast::bv_fold;
use nixie_core::ast::eval_ops;
use num_bigint::BigInt;

pub(super) use nixie_core::ast::eval_ops::{BvCmpOp as BvCompareOp, BvOp as BvBinaryOp};

/// A bit-vector leaf: an interned `BitVecConst`, or a model witness read back
/// for a variable or an opaque application.
pub(super) fn leaf(value: &BigInt, width: u32) -> EvalOutcome {
    if width == 0 {
        return EvalOutcome::UNDETERMINED;
    }
    EvalOutcome::bits(bv_fold::bv_wrap_unsigned(value, width), width)
}

/// `bvnot`: flip every bit within the width.
pub(super) fn complement(value: &BigInt, width: u32) -> EvalOutcome {
    eval_ops::eval_bv_not(value, width)
        .map_or(EvalOutcome::UNDETERMINED, |(v, w)| EvalOutcome::bits(v, w))
}

/// `(_ extract high low)`: the bits `high ..= low`, right-aligned, in a sort
/// of `high - low + 1` bits.
pub(super) fn extract(high: u32, low: u32, value: &BigInt, width: u32) -> EvalOutcome {
    eval_ops::eval_bv_extract(high, low, value, width)
        .map_or(EvalOutcome::UNDETERMINED, |(v, w)| EvalOutcome::bits(v, w))
}

/// Apply a binary bit-vector operator to two folded operands via
/// [`nixie_core::ast::eval_ops::eval_bv_binary`].
pub(super) fn binary(
    op: BvBinaryOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    eval_ops::eval_bv_binary(op, left, left_width, right, right_width)
        .map_or(EvalOutcome::UNDETERMINED, |(v, w)| EvalOutcome::bits(v, w))
}

/// Compare two folded bit-vector operands via
/// [`nixie_core::ast::eval_ops::eval_bv_compare`].
pub(super) fn compare(
    op: BvCompareOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    eval_ops::eval_bv_compare(op, left, left_width, right, right_width)
        .map_or(EvalOutcome::UNDETERMINED, EvalOutcome::boolean)
}

/// `=` between two bit-vector operands via
/// [`nixie_core::ast::eval_ops::eval_bv_equal`].
pub(super) fn equal(
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    eval_ops::eval_bv_equal(left, left_width, right, right_width)
        .map_or(EvalOutcome::UNDETERMINED, EvalOutcome::boolean)
}

/// `distinct` over operands that are **all** bit-vector values of the same
/// width.
///
/// The caller ([`super::model_eval`]'s `Op::BvDistinct` frame) only reaches here
/// when every operand folded to an [`EvalVal::Bv`]; anything else ends the
/// frame as `Undetermined` before this is called. Arithmetic `distinct`
/// retains the fork's separate certificate policy.
///
/// Fewer than two operands is `Undetermined` rather than the vacuous `true`:
/// there is nothing to refute either way, and the parser never builds one.
pub(super) fn all_distinct(values: &[EvalVal]) -> EvalOutcome {
    if values.len() < 2 {
        return EvalOutcome::UNDETERMINED;
    }
    let mut seen: Vec<&BigInt> = Vec::with_capacity(values.len());
    let mut common_width: Option<u32> = None;
    for value in values {
        let EvalVal::Bv { value, width } = value else {
            return EvalOutcome::UNDETERMINED;
        };
        if *width == 0 {
            return EvalOutcome::UNDETERMINED;
        }
        match common_width {
            None => common_width = Some(*width),
            Some(known) if known == *width => {}
            Some(_) => return EvalOutcome::UNDETERMINED,
        }
        seen.push(value);
    }
    // Sorting and scanning for an adjacent repeat is O(n log n) and needs no
    // hasher; `n` is the arity of one `distinct`, so this is never hot.
    seen.sort_unstable();
    EvalOutcome::boolean(seen.windows(2).all(|pair| pair[0] != pair[1]))
}

#[cfg(test)]
mod tests;
