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
use num_bigint::BigInt;

/// A binary operator whose two operands and whose result are bit-vectors.
///
/// The four comparisons are [`BvCompareOp`] instead, because their result is a
/// truth value and not a bit-vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BvBinaryOp {
    /// `bvand`
    And,
    /// `bvor`
    Or,
    /// `bvxor`
    Xor,
    /// `bvadd`
    Add,
    /// `bvsub`
    Sub,
    /// `bvmul`
    Mul,
    /// `bvudiv`
    Udiv,
    /// `bvsdiv`
    Sdiv,
    /// `bvurem`
    Urem,
    /// `bvsrem`
    Srem,
    /// `bvshl`
    Shl,
    /// `bvlshr`
    Lshr,
    /// `bvashr`
    Ashr,
    /// `concat`
    Concat,
}

/// A comparison between two bit-vector operands, producing a truth value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum BvCompareOp {
    /// `bvult`
    Ult,
    /// `bvule`
    Ule,
    /// `bvslt`
    Slt,
    /// `bvsle`
    Sle,
}

/// A bit-vector leaf: an interned `BitVecConst`, or a model witness read back
/// for a variable or an opaque application.
///
/// Reduction establishes [`EvalVal::Bv`]'s unsigned residue invariant
/// independently of the term manager's numeral canonicalization. No negative
/// or oversized input is passed to a folding rule that expects a residue.
pub(super) fn leaf(value: &BigInt, width: u32) -> EvalOutcome {
    if width == 0 {
        return EvalOutcome::UNDETERMINED;
    }
    EvalOutcome::bits(bv_fold::bv_wrap_unsigned(value, width), width)
}

/// `bvnot`: flip every bit within the width.  The width is unchanged.
pub(super) fn complement(value: &BigInt, width: u32) -> EvalOutcome {
    if width == 0 {
        return EvalOutcome::UNDETERMINED;
    }
    EvalOutcome::bits(bv_fold::bv_not(value, width), width)
}

/// `(_ extract high low)`: the bits `high ..= low`, right-aligned, in a sort
/// of `high - low + 1` bits.
///
/// Malformed indices (`high` at or past the operand's width, or `low` above
/// `high`) produce no value.  That matches `TermManager::mk_bv_extract`, which
/// leaves them "for the parser's sort check rather than silently folding to a
/// fabricated value", and the arithmetic is checked so a malformed pair can
/// only reach `Undetermined`, never a wrapped width.
pub(super) fn extract(high: u32, low: u32, value: &BigInt, width: u32) -> EvalOutcome {
    if high >= width {
        return EvalOutcome::UNDETERMINED;
    }
    let Some(span) = high.checked_sub(low).and_then(|span| span.checked_add(1)) else {
        return EvalOutcome::UNDETERMINED;
    };
    EvalOutcome::bits(bv_fold::bv_extract(value, high, low), span)
}

/// Apply a binary bit-vector operator to two folded operands.
///
/// Two width rules, not one:
///
/// * `concat` produces the *sum* of the two widths and so requires no
///   agreement (the checked addition is what keeps a pathological pair of
///   widths from wrapping `u32` into a narrow result);
/// * **every other operator, the three shifts included, requires the two
///   widths to agree.**  SMT-LIB requires it of all of them – a shift distance
///   is a bit-vector of the shifted operand's own sort – so a disagreement
///   means the term was never well sorted and no answer for it would be
///   meaningful.  This is deliberately stricter than
///   [`super::check_array::eval_bv`], which folds a mismatched shift from the
///   left operand's width: that evaluator's answers feed a conflict check
///   where declining costs a conflict, while these answers feed the *gate*,
///   where guessing can invent one.
pub(super) fn binary(
    op: BvBinaryOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    if left_width == 0 || right_width == 0 {
        return EvalOutcome::UNDETERMINED;
    }
    if op == BvBinaryOp::Concat {
        let Some(joined) = left_width.checked_add(right_width) else {
            return EvalOutcome::UNDETERMINED;
        };
        return EvalOutcome::bits(bv_fold::bv_concat(left, right, right_width), joined);
    }
    if left_width == 0 || right_width == 0 || left_width != right_width {
        return EvalOutcome::UNDETERMINED;
    }
    let width = left_width;
    let value = match op {
        BvBinaryOp::And => bv_fold::bv_and(left, right, width),
        BvBinaryOp::Or => bv_fold::bv_or(left, right, width),
        BvBinaryOp::Xor => bv_fold::bv_xor(left, right, width),
        BvBinaryOp::Add => bv_fold::bv_add(left, right, width),
        BvBinaryOp::Sub => bv_fold::bv_sub(left, right, width),
        BvBinaryOp::Mul => bv_fold::bv_mul(left, right, width),
        BvBinaryOp::Udiv => bv_fold::bv_udiv(left, right, width),
        BvBinaryOp::Sdiv => bv_fold::bv_sdiv(left, right, width),
        BvBinaryOp::Urem => bv_fold::bv_urem(left, right, width),
        BvBinaryOp::Srem => bv_fold::bv_srem(left, right, width),
        BvBinaryOp::Shl => bv_fold::bv_shl(left, right, width),
        BvBinaryOp::Lshr => bv_fold::bv_lshr(left, right, width),
        BvBinaryOp::Ashr => bv_fold::bv_ashr(left, right, width),
        // Handled above, before the width check, because it is the one
        // operator whose operands need not agree.
        BvBinaryOp::Concat => return EvalOutcome::UNDETERMINED,
    };
    EvalOutcome::bits(value, width)
}

/// Compare two folded operands.
///
/// The unsigned comparisons compare the reduced values directly; the signed
/// ones reinterpret both through [`bv_fold::to_signed`] first, so `#xff < #x01`
/// is false unsigned and true signed.  Unequal widths produce no value.
pub(super) fn compare(
    op: BvCompareOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    if left_width == 0 || right_width == 0 || left_width != right_width {
        return EvalOutcome::UNDETERMINED;
    }
    let width = left_width;
    EvalOutcome::boolean(match op {
        BvCompareOp::Ult => left < right,
        BvCompareOp::Ule => left <= right,
        BvCompareOp::Slt => bv_fold::to_signed(left, width) < bv_fold::to_signed(right, width),
        BvCompareOp::Sle => bv_fold::to_signed(left, width) <= bv_fold::to_signed(right, width),
    })
}

/// `=` between two bit-vector operands.
///
/// Definite in both directions at equal widths – see the module documentation
/// for why a bit-vector collision is evidence where a numeric one is not – and
/// [`EvalOutcome::Undetermined`] at unequal widths, which is an ill-sorted term
/// and therefore the parser's problem rather than the gate's.
pub(super) fn equal(
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> EvalOutcome {
    if left_width == 0 || right_width == 0 || left_width != right_width {
        return EvalOutcome::UNDETERMINED;
    }
    EvalOutcome::boolean(left == right)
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
