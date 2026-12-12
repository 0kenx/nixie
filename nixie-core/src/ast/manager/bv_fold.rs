//! Constant evaluation for the SMT-LIB `FixedSizeBitVectors` operations.
//!
//! Every function here works on *unsigned* values already reduced into the
//! range `[0, 2^width)` and returns a result in the same range, so the results
//! can be handed straight to `TermManager::mk_bitvec`.  Keeping the numeric
//! core separate from the term builders makes each rule directly unit
//! testable and keeps `builder.rs` focused on term construction.
//!
//! # Reducing operands first
//!
//! That range is a **precondition**, not a check.  A `BitVecConst` is not
//! guaranteed to satisfy it – `TermManager::mk_bitvec` interns whatever value
//! it is given, so a negative or oversized literal is reachable through the
//! public API – and handing an unreduced operand to, say, [`bv_lshr`] produces
//! a result that is not a bit-vector value.  Reduce every operand through
//! [`bv_wrap_unsigned`] before folding, which is what the term builder's own
//! `bv_const_unsigned` does and what makes a negative literal mean the same
//! thing here, in the SMT-LIB printer, and in the model builder.
//!
//! # Single definition
//!
//! This module is public so that every consumer in the workspace routes
//! through *one* definition of each operator's semantics rather than keeping
//! its own copy – the term builder, the rewriter, the bit-blaster, the model
//! evaluator and the solver's early-conflict checks.  Independent copies have
//! diverged in practice: a duplicate in the array cross-theory check read a
//! shift distance out of its low 64-bit limb and so folded
//! `bvshl x (_ bv18446744073709551616 65)` to `x` where [`bv_shl`] gives zero.
//! Prefer adapting at the boundary (width agreement, "not a constant") over
//! reimplementing an operator.
//!
//! Reference: Z3's `bv_rewriter.cpp`, which folds exactly these operations.
//! The two subtleties it also encodes, and that are easy to get wrong, are:
//!
//! * **Division and remainder are total.**  SMT-LIB defines every member of
//!   the division family at a zero divisor, so folding must produce the
//!   specified value rather than skip the rewrite or panic.  See
//!   [`bv_udiv`], [`bv_urem`], [`bv_sdiv`], [`bv_srem`] and [`bv_smod`].
//! * **Shifts by at least the width are specified, not undefined.**  See
//!   [`bv_shl`], [`bv_lshr`] and [`bv_ashr`].
//!
//! `bvneg` has no entry of its own: `TermManager::mk_bv_neg` lowers it to
//! `0 - t`, so [`bv_sub`] folds it.

use num_bigint::{BigInt, Sign};

/// Reduce `value` into the unsigned bit-vector range `[0, 2^width)`.
///
/// A bit-vector value is unsigned by definition, so anything outside that
/// range – a negative literal written by the user, an oversized constant, or
/// a value handed back by a theory whose relaxation carries no domain bound –
/// must wrap two's-complement style before it can be interned or printed.
/// This is the single canonical implementation of that wrap; the term
/// builder, the SMT-LIB printer and the solver's model builder all route
/// through it so they cannot drift apart.
///
/// `width == 0` is not a legal SMT-LIB bit-vector sort and has only one
/// possible value, so it maps to zero.
#[must_use]
pub fn bv_wrap_unsigned(value: &BigInt, width: u32) -> BigInt {
    if width == 0 {
        return BigInt::ZERO;
    }
    // In-range fast paths (the overwhelmingly common case for fold
    // results): |value| < 2^width needs no `modulus` allocation and no
    // BigInt division – the substitution fixpoints re-wrap thousands of
    // small constants per round (bzip2recover-class cells spent 15 % of
    // the run in exactly the modulus alloc + `%` this skips).
    let bits = value.bits();
    if !matches!(value.sign(), Sign::Minus) {
        if bits <= width as u64 {
            return value.clone();
        }
    } else if bits <= width as u64 {
        // -2^width < value < 0: one add instead of a division.
        return value + modulus(width);
    }
    let modulus = modulus(width);
    let mut wrapped = value % &modulus;
    if wrapped < BigInt::ZERO {
        wrapped += &modulus;
    }
    wrapped
}

/// The owned form of [`bv_wrap_unsigned`] for callers that just built the
/// value in a temporary (`bv_wrap_unsigned_owned(lhs + rhs, width)` instead
/// of `bv_wrap_unsigned(&(lhs + rhs), width)`): the in-range fast path
/// returns the value unchanged – no allocation at all, where the borrowed
/// form must clone it.  Identical results by construction.
#[must_use]
pub(crate) fn bv_wrap_unsigned_owned(value: BigInt, width: u32) -> BigInt {
    if width == 0 {
        return BigInt::ZERO;
    }
    let bits = value.bits();
    if !matches!(value.sign(), Sign::Minus) {
        if bits <= width as u64 {
            return value;
        }
    } else if bits <= width as u64 {
        return value + modulus(width);
    }
    let modulus = modulus(width);
    let mut wrapped = value % &modulus;
    if wrapped < BigInt::ZERO {
        wrapped += &modulus;
    }
    wrapped
}

/// `2^width`, the modulus of `width`-bit arithmetic.
fn modulus(width: u32) -> BigInt {
    BigInt::from(1u8) << width as usize
}

/// The all-ones `width`-bit value, `2^width - 1`.
#[must_use]
pub(crate) fn all_ones(width: u32) -> BigInt {
    modulus(width) - 1
}

/// Reinterpret an unsigned `width`-bit value as a two's-complement integer.
#[must_use]
pub fn to_signed(value: &BigInt, width: u32) -> BigInt {
    if width == 0 {
        return BigInt::ZERO;
    }
    // Fast path: `value < 2^(width-1)` (and non-negative – callers pass
    // wrapped unsigned values) is already its own signed value; `bits()`
    // is the magnitude's bit length, so `bits() < width` skips both the
    // `1 << (width-1)` allocation and the comparison's bignum path.
    if !matches!(value.sign(), Sign::Minus) && (value.bits()) < width as u64 {
        return value.clone();
    }
    if *value >= (BigInt::from(1u8) << (width - 1) as usize) {
        value - modulus(width)
    } else {
        value.clone()
    }
}

/// Whether the sign (most significant) bit of an unsigned `width`-bit value
/// is set.
fn is_negative(value: &BigInt, width: u32) -> bool {
    width > 0 && *value >= (BigInt::from(1u8) << (width - 1) as usize)
}

/// A shift distance, interpreted as an unsigned bit-vector value.
///
/// Returns `None` when the distance is at least `width`, which every SMT-LIB
/// shift treats as a saturating case rather than as an out-of-range index.
fn shift_distance(amount: &BigInt, width: u32) -> Option<usize> {
    if *amount >= BigInt::from(width) {
        return None;
    }
    usize::try_from(amount).ok()
}

/// `bvadd` – addition modulo `2^width`.
#[must_use]
pub fn bv_add(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    bv_wrap_unsigned_owned(lhs + rhs, width)
}

/// `bvsub` – subtraction modulo `2^width`.
#[must_use]
pub fn bv_sub(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    bv_wrap_unsigned_owned(lhs - rhs, width)
}

/// `bvmul` – multiplication modulo `2^width`.
#[must_use]
pub fn bv_mul(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    bv_wrap_unsigned_owned(lhs * rhs, width)
}

/// `bvand` – bitwise conjunction.
#[must_use]
pub fn bv_and(lhs: &BigInt, rhs: &BigInt, _width: u32) -> BigInt {
    lhs & rhs
}

/// `bvor` – bitwise disjunction.
#[must_use]
pub fn bv_or(lhs: &BigInt, rhs: &BigInt, _width: u32) -> BigInt {
    lhs | rhs
}

/// `bvxor` – bitwise exclusive disjunction.
#[must_use]
pub fn bv_xor(lhs: &BigInt, rhs: &BigInt, _width: u32) -> BigInt {
    lhs ^ rhs
}

/// `bvnot` – bitwise complement.
///
/// Computed as `all_ones - value` rather than `!value`: `BigInt`'s `Not` is
/// the infinite-precision two's-complement `-value - 1`, which is negative
/// for every non-negative input and would have to be wrapped back anyway.
#[must_use]
pub fn bv_not(value: &BigInt, width: u32) -> BigInt {
    all_ones(width) - value
}

/// `bvshl` – left shift by an unsigned distance.
///
/// A distance of `width` or more shifts every bit out, so the result is zero
/// (Reference: Z3's `bv_rewriter::mk_bv_shl`, which returns `mk_zero` for
/// `r2 >= bv_size`).
#[must_use]
pub fn bv_shl(value: &BigInt, amount: &BigInt, width: u32) -> BigInt {
    match shift_distance(amount, width) {
        None => BigInt::ZERO,
        Some(shift) => bv_wrap_unsigned_owned(value << shift, width),
    }
}

/// `bvlshr` – logical (zero-filling) right shift by an unsigned distance.
///
/// A distance of `width` or more yields zero (Reference: Z3's
/// `bv_rewriter::mk_bv_lshr`).
#[must_use]
pub fn bv_lshr(value: &BigInt, amount: &BigInt, width: u32) -> BigInt {
    match shift_distance(amount, width) {
        None => BigInt::ZERO,
        Some(shift) => value >> shift,
    }
}

/// `bvashr` – arithmetic (sign-filling) right shift by an unsigned distance.
///
/// A distance of `width` or more leaves only copies of the sign bit, so the
/// result is all-ones for a negative value and zero otherwise (Reference:
/// Z3's `bv_rewriter::mk_bv_ashr`, which tests `has_sign_bit`).
#[must_use]
pub fn bv_ashr(value: &BigInt, amount: &BigInt, width: u32) -> BigInt {
    let negative = is_negative(value, width);
    let Some(shift) = shift_distance(amount, width) else {
        return if negative {
            all_ones(width)
        } else {
            BigInt::ZERO
        };
    };
    let shifted = value >> shift;
    if negative {
        // Re-introduce the `shift` sign bits the logical shift dropped.
        let keep = all_ones(width.saturating_sub(shift as u32));
        (all_ones(width) - keep) | shifted
    } else {
        shifted
    }
}

/// `bvudiv` – unsigned division.
///
/// **Division by zero is total**: SMT-LIB defines `(bvudiv s (_ bv0 m))` as
/// the all-ones vector, so folding must produce `2^width - 1` rather than
/// leave the term alone (Reference: Z3's `bv_rewriter::mk_bv_udiv_core`,
/// whose `hi_div0` branch returns `power_of_two(bv_size) - 1`).
#[must_use]
pub fn bv_udiv(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    if *rhs == BigInt::ZERO {
        all_ones(width)
    } else {
        lhs / rhs
    }
}

/// `bvurem` – unsigned remainder.
///
/// **Remainder by zero is total**: SMT-LIB defines `(bvurem s (_ bv0 m))` as
/// `s` (Reference: Z3's `bv_rewriter::mk_bv_urem_core`, whose `hi_div0`
/// branch returns `arg1`).
#[must_use]
pub fn bv_urem(lhs: &BigInt, rhs: &BigInt, _width: u32) -> BigInt {
    if *rhs == BigInt::ZERO {
        lhs.clone()
    } else {
        lhs % rhs
    }
}

/// `bvsdiv` – signed division, truncating towards zero.
///
/// **Division by zero is total**: unfolding the SMT-LIB definition of
/// `bvsdiv` at `t = 0` gives `bvudiv s 0 = all-ones = -1` for a non-negative
/// `s` and `bvneg (bvudiv (bvneg s) 0) = bvneg (-1) = 1` for a negative `s`
/// (Reference: Z3's `bv_rewriter::mk_bv_sdiv_core`, whose `hi_div0` branch
/// builds `(ite (bvslt x 0) 1 #xff..f)`).
#[must_use]
pub fn bv_sdiv(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    let signed_lhs = to_signed(lhs, width);
    let signed_rhs = to_signed(rhs, width);
    if signed_rhs == BigInt::ZERO {
        return if signed_lhs < BigInt::ZERO {
            BigInt::from(1u8)
        } else {
            all_ones(width)
        };
    }
    // `BigInt`'s division truncates towards zero, which is the rounding
    // SMT-LIB's `bvsdiv` prescribes.
    bv_wrap_unsigned_owned(signed_lhs / signed_rhs, width)
}

/// `bvsrem` – signed remainder, taking the sign of the *dividend*.
///
/// **Remainder by zero is total**: unfolding the SMT-LIB definition at
/// `t = 0` gives `s` for both signs of `s` (Reference: Z3's
/// `bv_rewriter::mk_bv_srem_core`, whose `hi_div0` branch returns `arg1`).
#[must_use]
pub fn bv_srem(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    let signed_lhs = to_signed(lhs, width);
    let signed_rhs = to_signed(rhs, width);
    if signed_rhs == BigInt::ZERO {
        return lhs.clone();
    }
    // `BigInt`'s remainder follows the dividend's sign, matching `bvsrem`.
    bv_wrap_unsigned_owned(signed_lhs % signed_rhs, width)
}

/// `bvsmod` – signed modulus, taking the sign of the *divisor*.
///
/// **Modulus by zero is total**: unfolding the SMT-LIB definition at `t = 0`
/// gives `s` (the `abs_t` is zero, so `u = bvurem abs_s 0 = abs_s`, and each
/// surviving branch reduces back to `s`) – matching Z3's
/// `bv_rewriter::mk_bv_smod_core`, whose `hi_div0` branch returns `arg1`.
#[must_use]
pub fn bv_smod(lhs: &BigInt, rhs: &BigInt, width: u32) -> BigInt {
    let signed_lhs = to_signed(lhs, width);
    let signed_rhs = to_signed(rhs, width);
    if signed_rhs == BigInt::ZERO {
        return lhs.clone();
    }
    let abs_lhs = if signed_lhs < BigInt::ZERO {
        -&signed_lhs
    } else {
        signed_lhs.clone()
    };
    let abs_rhs = if signed_rhs < BigInt::ZERO {
        -&signed_rhs
    } else {
        signed_rhs.clone()
    };
    let unsigned_rem = abs_lhs % abs_rhs;
    if unsigned_rem == BigInt::ZERO {
        return BigInt::ZERO;
    }
    let result = match (signed_lhs < BigInt::ZERO, signed_rhs < BigInt::ZERO) {
        (false, false) => unsigned_rem,
        (true, false) => -unsigned_rem + &signed_rhs,
        (false, true) => unsigned_rem + &signed_rhs,
        (true, true) => -unsigned_rem,
    };
    bv_wrap_unsigned_owned(result, width)
}

/// `concat` – `lhs` occupies the high bits, `rhs` the low `rhs_width` bits.
#[must_use]
pub fn bv_concat(lhs: &BigInt, rhs: &BigInt, rhs_width: u32) -> BigInt {
    (lhs << rhs_width as usize) | rhs
}

/// `(_ extract high low)` – the bits `high ..= low`, right-aligned.
///
/// The caller must have checked `low <= high`.
#[must_use]
pub fn bv_extract(value: &BigInt, high: u32, low: u32) -> BigInt {
    let span = high - low + 1;
    (value >> low as usize) & all_ones(span)
}

#[cfg(test)]
mod tests;
