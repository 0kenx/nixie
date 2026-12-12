//! Shared pure SMT-LIB operator-evaluation primitives.
//!
//! All three value-level model evaluators – `nixie-core`'s `ModelEvaluator`,
//! `nixie-solver`'s `model_eval` verification gate, and `nixie-solver`'s
//! `mbqi::model_certify` exhaustive evaluator – share SMT-LIB operator
//! SMT-LIB operator semantics for Boolean connectives, ordered comparisons,
//! `distinct`, exact Euclidean `div`/`mod`, parametric arithmetic, and
//! bit-vector operations while keeping their own value representations and
//! magnitude/overflow policies.
//!
//! Placing the pure operator dispatch here keeps every SMT-LIB edge case
//! (Euclidean `div`/`mod` on negative operands, zero divisors, signed vs.
//! unsigned bit-vector division/shifts, and ordered comparison rules) defined
//! once across the workspace.

use crate::ast::bv_fold;
use core::cmp::Ordering;
use num_bigint::BigInt;
use num_traits::Zero;

/// Boolean connective evaluated over already-evaluated truth values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoolOp {
    /// Logical negation (`not`, arity 1).
    Not,
    /// Logical conjunction (`and`, n-ary; empty yields `true`).
    And,
    /// Logical disjunction (`or`, n-ary; empty yields `false`).
    Or,
    /// Exclusive disjunction (`xor`, arity 2).
    Xor,
    /// Material implication (`=>`, arity 2).
    Implies,
}

/// Evaluate a pure Boolean connective over `args`; returns `None` on arity
/// mismatch for fixed-arity connectives.
#[must_use]
pub fn eval_bool_op(op: BoolOp, args: &[bool]) -> Option<bool> {
    match (op, args) {
        (BoolOp::Not, [a]) => Some(!a),
        (BoolOp::And, xs) => Some(xs.iter().all(|&b| b)),
        (BoolOp::Or, xs) => Some(xs.iter().any(|&b| b)),
        (BoolOp::Xor, [a, b]) => Some(a ^ b),
        (BoolOp::Implies, [a, b]) => Some(!a || *b),
        _ => None,
    }
}

/// Ordered comparison operator (`<`, `<=`, `>`, `>=`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    /// Strict less-than (`<`).
    Lt,
    /// Non-strict less-than-or-equal (`<=`).
    Le,
    /// Strict greater-than (`>`).
    Gt,
    /// Non-strict greater-than-or-equal (`>=`).
    Ge,
}

/// Evaluate an ordered comparison from an [`Ordering`].
///
/// `strict_equal` controls what strict `<` / `>` returns when `ord == Equal`:
/// * `Some(false)` for exact SMT-LIB comparisons (`a < a` is `false`);
/// * `None` when equal-at-boundary is ambiguous (e.g., an LP model that drops
///   a symbolic strict-inequality δ).
#[must_use]
pub fn eval_cmp(op: CmpOp, ord: Ordering, strict_equal: Option<bool>) -> Option<bool> {
    match op {
        CmpOp::Lt => match ord {
            Ordering::Less => Some(true),
            Ordering::Greater => Some(false),
            Ordering::Equal => strict_equal,
        },
        CmpOp::Le => Some(ord != Ordering::Greater),
        CmpOp::Gt => match ord {
            Ordering::Greater => Some(true),
            Ordering::Less => Some(false),
            Ordering::Equal => strict_equal,
        },
        CmpOp::Ge => Some(ord != Ordering::Less),
    }
}

/// Evaluate pairwise `distinct` over `items` using caller-supplied equality
/// predicate `eq`.
///
/// Returns `Ok(true)` iff no pair `(items[i], items[j])` (`i < j`) satisfies
/// `eq`; propagates the first error from `eq` immediately.
pub fn eval_distinct<T, E>(
    items: &[T],
    mut eq: impl FnMut(&T, &T) -> Result<bool, E>,
) -> Result<bool, E> {
    for (i, left) in items.iter().enumerate() {
        for right in &items[i + 1..] {
            if eq(left, right)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// SMT-LIB Euclidean integer division or remainder operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntDivOp {
    /// Euclidean quotient `(div a b)`.
    Div,
    /// Euclidean remainder `(mod a b)`, always in `[0, |b|)`.
    Mod,
}

/// Exact arbitrary-precision SMT-LIB Euclidean `div` / `mod` on [`BigInt`].
///
/// Delegates to [`nixie_math::rational`] so every evaluator shares the
/// workspace's single Euclidean definition. Returns `None` when `b == 0`
/// (uninterpreted in SMT-LIB).
#[must_use]
pub fn eval_int_div_euclid(op: IntDivOp, a: &BigInt, b: &BigInt) -> Option<BigInt> {
    if b.is_zero() {
        return None;
    }
    Some(match op {
        IntDivOp::Div => nixie_math::rational::div_euclid(a, b),
        IntDivOp::Mod => nixie_math::rational::mod_euclid(a, b),
    })
}

/// Pure arithmetic operator tag shared across value-level model evaluators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithOp {
    /// Unary negation (`- a`).
    Neg,
    /// N-ary addition (`+ a_0 ... a_k`).
    Add,
    /// Binary subtraction (`- a b`).
    Sub,
    /// N-ary multiplication (`* a_0 ... a_k`).
    Mul,
    /// Division: Euclidean integer `div` when `int_sorted`, exact rational `/`
    /// otherwise.
    Div {
        /// Whether the operator's sort is `Int` (Euclidean) rather than `Real`.
        int_sorted: bool,
    },
    /// Euclidean integer remainder (`mod a b`).
    Mod,
}

/// Parametric numeric representation and overflow/budget policy for
/// [`eval_arith`].
///
/// Each value-level evaluator implements this trait once for its own numeric
/// value type and overflow/budget contract (`i64`/`Rational64` with error,
/// checked `Rational64` with `BigRational` fallback, or 4,096-bit budgeted
/// `BigInt`/`BigRational`), while [`eval_arith`] owns the shared operator
/// dispatch and fold structure.
pub trait NumericPolicy {
    /// The evaluator's numeric value representation.
    type Num;
    /// Error / non-value outcome produced on overflow, budget exhaustion,
    /// zero divisor, or arity/sort mismatch.
    type Error;

    /// Additive identity (`0`) in the requested domain.
    fn zero(&self, real_domain: bool) -> Self::Num;
    /// Multiplicative identity (`1`) in the requested domain.
    fn one(&self, real_domain: bool) -> Self::Num;
    /// Unary negation (`-a`).
    fn neg(&self, a: &Self::Num, real_domain: bool) -> Result<Self::Num, Self::Error>;
    /// Addition (`a + b`).
    fn add(
        &self,
        a: &Self::Num,
        b: &Self::Num,
        real_domain: bool,
    ) -> Result<Self::Num, Self::Error>;
    /// Subtraction (`a - b`).
    fn sub(
        &self,
        a: &Self::Num,
        b: &Self::Num,
        real_domain: bool,
    ) -> Result<Self::Num, Self::Error>;
    /// Multiplication (`a * b`).
    fn mul(
        &self,
        a: &Self::Num,
        b: &Self::Num,
        real_domain: bool,
    ) -> Result<Self::Num, Self::Error>;
    /// Euclidean integer division `(div a b)`; must fail on zero divisor or
    /// non-integer operands.
    fn div_euclid(&self, a: &Self::Num, b: &Self::Num) -> Result<Self::Num, Self::Error>;
    /// Euclidean integer remainder `(mod a b)`; must fail on zero divisor or
    /// non-integer operands.
    fn mod_euclid(&self, a: &Self::Num, b: &Self::Num) -> Result<Self::Num, Self::Error>;
    /// Exact rational division `(/ a b)`; must fail on zero divisor.
    fn div_real(&self, a: &Self::Num, b: &Self::Num) -> Result<Self::Num, Self::Error>;
    /// Error produced when `args.len()` does not match `op`'s fixed arity.
    fn arity_error(&self, op: ArithOp, got: usize) -> Self::Error;
}

/// Evaluate a pure arithmetic operator over `args` under `policy`.
pub fn eval_arith<P: NumericPolicy>(
    policy: &P,
    op: ArithOp,
    args: &[P::Num],
    real_domain: bool,
) -> Result<P::Num, P::Error> {
    match op {
        ArithOp::Neg => match args {
            [a] => policy.neg(a, real_domain),
            _ => Err(policy.arity_error(op, args.len())),
        },
        ArithOp::Add => {
            let mut acc = policy.zero(real_domain);
            for arg in args {
                acc = policy.add(&acc, arg, real_domain)?;
            }
            Ok(acc)
        }
        ArithOp::Sub => match args {
            [a, b] => policy.sub(a, b, real_domain),
            _ => Err(policy.arity_error(op, args.len())),
        },
        ArithOp::Mul => {
            let mut acc = policy.one(real_domain);
            for arg in args {
                acc = policy.mul(&acc, arg, real_domain)?;
            }
            Ok(acc)
        }
        ArithOp::Div { int_sorted } => match args {
            [a, b] if int_sorted => policy.div_euclid(a, b),
            [a, b] => policy.div_real(a, b),
            _ => Err(policy.arity_error(op, args.len())),
        },
        ArithOp::Mod => match args {
            [a, b] => policy.mod_euclid(a, b),
            _ => Err(policy.arity_error(op, args.len())),
        },
    }
}

/// Binary bit-vector operator producing a bit-vector result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BvOp {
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

/// Binary bit-vector comparison operator producing a truth value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BvCmpOp {
    /// `bvult`
    Ult,
    /// `bvule`
    Ule,
    /// `bvslt`
    Slt,
    /// `bvsle`
    Sle,
}

/// Evaluate `bvnot` on an unsigned `width`-bit residue. Returns `None` on
/// zero width.
#[must_use]
pub fn eval_bv_not(value: &BigInt, width: u32) -> Option<(BigInt, u32)> {
    if width == 0 {
        return None;
    }
    Some((bv_fold::bv_not(value, width), width))
}

/// Evaluate `(_ extract high low)` on an unsigned `width`-bit residue.
/// Returns `None` when `high >= width`, `low > high`, or the resulting span
/// overflows `u32`.
#[must_use]
pub fn eval_bv_extract(high: u32, low: u32, value: &BigInt, width: u32) -> Option<(BigInt, u32)> {
    if high >= width {
        return None;
    }
    let span = high.checked_sub(low)?.checked_add(1)?;
    Some((bv_fold::bv_extract(value, high, low), span))
}

/// Evaluate a binary bit-vector operator on two unsigned residues via
/// [`bv_fold`].
///
/// `Concat` sums widths (checked for `u32` overflow); every other operator
/// requires non-zero, equal operand widths.
#[must_use]
pub fn eval_bv_binary(
    op: BvOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> Option<(BigInt, u32)> {
    if left_width == 0 || right_width == 0 {
        return None;
    }
    if op == BvOp::Concat {
        let joined = left_width.checked_add(right_width)?;
        return Some((bv_fold::bv_concat(left, right, right_width), joined));
    }
    if left_width != right_width {
        return None;
    }
    let width = left_width;
    let value = match op {
        BvOp::And => bv_fold::bv_and(left, right, width),
        BvOp::Or => bv_fold::bv_or(left, right, width),
        BvOp::Xor => bv_fold::bv_xor(left, right, width),
        BvOp::Add => bv_fold::bv_add(left, right, width),
        BvOp::Sub => bv_fold::bv_sub(left, right, width),
        BvOp::Mul => bv_fold::bv_mul(left, right, width),
        BvOp::Udiv => bv_fold::bv_udiv(left, right, width),
        BvOp::Sdiv => bv_fold::bv_sdiv(left, right, width),
        BvOp::Urem => bv_fold::bv_urem(left, right, width),
        BvOp::Srem => bv_fold::bv_srem(left, right, width),
        BvOp::Shl => bv_fold::bv_shl(left, right, width),
        BvOp::Lshr => bv_fold::bv_lshr(left, right, width),
        BvOp::Ashr => bv_fold::bv_ashr(left, right, width),
        BvOp::Concat => return None,
    };
    Some((value, width))
}

/// Evaluate a bit-vector comparison on two unsigned residues. Returns `None`
/// on zero or mismatched widths.
#[must_use]
pub fn eval_bv_compare(
    op: BvCmpOp,
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> Option<bool> {
    if left_width == 0 || right_width == 0 || left_width != right_width {
        return None;
    }
    let width = left_width;
    let ord = match op {
        BvCmpOp::Ult | BvCmpOp::Ule => left.cmp(right),
        BvCmpOp::Slt | BvCmpOp::Sle => {
            bv_fold::to_signed(left, width).cmp(&bv_fold::to_signed(right, width))
        }
    };
    let cmp = match op {
        BvCmpOp::Ult | BvCmpOp::Slt => CmpOp::Lt,
        BvCmpOp::Ule | BvCmpOp::Sle => CmpOp::Le,
    };
    eval_cmp(cmp, ord, Some(false))
}

/// Evaluate bit-vector equality on two unsigned residues. Returns `None` on
/// zero or mismatched widths.
#[must_use]
pub fn eval_bv_equal(
    left: &BigInt,
    left_width: u32,
    right: &BigInt,
    right_width: u32,
) -> Option<bool> {
    if left_width == 0 || right_width == 0 || left_width != right_width {
        return None;
    }
    Some(left == right)
}

#[cfg(test)]
mod tests;
