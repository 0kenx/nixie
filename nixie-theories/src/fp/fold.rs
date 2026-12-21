//! Floating-point constant folding through EUF class pins.
//!
//! Holds both the pure term-level folding (values, operator shapes, rational
//! conversions) and the lemma driver ([`FpFoldState::instantiate_fp_folds`])
//! that walks the assertions, resolves each operand to a pin through the
//! e-graph and definitional equalities, and asserts each folded identity as a
//! guarded ground lemma through [`FpFoldHost`] (ADR 0030).

use crate::euf::EufSolver;
use crate::fp::ieee754_full::{Ieee754Engine, convert_format};
use crate::goal::{LemmaSink, LemmaTrailEntry};
use crate::prelude::*;
use crate::{FpFormat, FpRoundingMode, FpValue};
use nixie_core::ast::traversal::structural_children as collect_structural_children;
use nixie_core::ast::{RoundingMode, TermId, TermKind, TermManager};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::ToPrimitive;
use num_traits::{Signed, Zero};
use smallvec::SmallVec;

/// The bit-pattern key of an [`FpValue`]: `(eb, sb, sign, biased exponent,
/// significand)`.  Two floats are `=` – datum identity, the SMT-LIB `=` on
/// Floats – exactly when this tuple is equal.
pub type FpConstKey = (u32, u32, bool, u64, u64);

/// Decode an FP literal term into its exact [`FpValue`].  `None` for any
/// non-literal kind (or a sort that is not a float format): those terms are
/// not constants and pin nothing.
pub fn fp_const_value(term: TermId, manager: &TermManager) -> Option<FpValue> {
    let td = manager.get(term)?;
    match &td.kind {
        TermKind::FpLit {
            sign,
            exp,
            sig,
            eb,
            sb,
        } => {
            let (eb, sb) = (*eb, *sb);
            let format = FpFormat::new(eb, sb);
            // Raw biased exponent / significand fields.  A field wider than
            // 64 bits cannot occur in a format the engine supports, but the
            // term graph is untrusted input: refuse rather than truncate.
            let exponent = exp.to_u64()?;
            let significand = sig.to_u64()?;
            // NaN canonicalization: SMT-LIB `=` on floats treats every NaN
            // of a format as ONE datum (z3: `(= nan1 nan2)` over different
            // payloads is `sat`), and the payload-less `(_ NaN e s)` literal
            // carries no sign – so every NaN bit pattern decodes to the
            // same canonical value.  Without this, two NaN spellings got
            // distinct value keys and their equality was refuted (false
            // `unsat`).
            let emax = (1u64 << eb) - 1;
            if exponent == emax && significand != 0 {
                return Some(FpValue {
                    sign: false,
                    exponent: emax,
                    significand: 1,
                    format,
                });
            }
            let _ = sign;
            Some(FpValue {
                sign: *sign,
                exponent,
                significand,
                format,
            })
        }
        TermKind::FpPlusZero { eb, sb } => Some(FpValue::pos_zero(FpFormat::new(*eb, *sb))),
        TermKind::FpMinusZero { eb, sb } => Some(FpValue::neg_zero(FpFormat::new(*eb, *sb))),
        TermKind::FpPlusInfinity { eb, sb } => Some(FpValue::pos_infinity(FpFormat::new(*eb, *sb))),
        TermKind::FpMinusInfinity { eb, sb } => {
            Some(FpValue::neg_infinity(FpFormat::new(*eb, *sb)))
        }
        TermKind::FpNaN { eb, sb } => {
            // The payload-less NaN literal decodes to the canonical NaN of
            // its format – the one datum every NaN bit pattern shares (see
            // the FpLit arm).  Sign false: the literal carries no sign bit,
            // and `fp.isNegative` of it is false in the reference solvers.
            let format = FpFormat::new(*eb, *sb);
            Some(FpValue {
                sign: false,
                exponent: (1u64 << *eb) - 1,
                significand: 1,
                format,
            })
        }
        _ => None,
    }
}

/// The bit-pattern key of a decoded value.  Every spelling of one datum –
/// `FpLit` with those bits, the dedicated zero/infinity/NaN kinds, a literal
/// minted by this pass – decodes to the same key.
pub fn fp_const_key(value: &FpValue) -> FpConstKey {
    (
        value.format.exponent_bits,
        value.format.significand_bits,
        value.sign,
        value.exponent,
        value.significand,
    )
}

/// Mint (intern) the canonical `FpLit` term of an exact value.  The caller
/// marks it (the solver's `mark_fp_const`) before its first intern so it is
/// born carrying the bit pattern's shared distinctness id.
pub(crate) fn mint_fp_lit(value: &FpValue, manager: &mut TermManager) -> TermId {
    manager.mk_fp_lit(
        value.sign,
        BigInt::from(value.exponent),
        BigInt::from(value.significand),
        value.format.exponent_bits,
        value.format.significand_bits,
    )
}

/// Which operation a collected term is, with its operand terms copied out so
/// the term-data borrow ends before operand resolution (which needs
/// `&mut TermManager` to mint guard atoms).
#[derive(Clone, Copy)]
/// The operand shape of an `fp.*` operator as the fold sees it: the rounding mode, the operand terms and the arithmetic.
pub(crate) enum FpOpShape {
    /// A two-operand arithmetic operation under a rounding mode.
    Binary(RoundingMode, TermId, TermId, BinOp),
    /// `fp.fma`.
    Fma(RoundingMode, TermId, TermId, TermId),
    /// A one-operand operation.
    Unary(TermId, UnOp),
    /// `((_ to_fp eb sb) rm x)`: convert a real or bit-vector term.
    ToFp(RoundingMode, u32, u32, TermId),
    /// `((_ to_fp eb sb) rm real)`: the operand is a REAL-sorted term whose
    /// exact rational value the fold rounds itself (it never pins through
    /// the FP machinery).
    FromReal(RoundingMode, u32, u32, TermId),
    /// `((_ to_fp eb sb) rm bv)` / `((_ to_fp_unsigned eb sb) rm bv)`: the
    /// operand is a BIT-VECTOR pinned to a constant (itself, or its
    /// e-graph class's distinguished BV constant).
    FromBv(RoundingMode, u32, u32, TermId, bool),
    /// `((_ fp.to_sbv m) rm x)` / `((_ fp.to_ubv m) rm x)`: the operand is
    /// FP-sorted (resolved through the pin machinery); the result is the
    /// exact per-mode integer rounding encoded at the target width.
    /// `true` = signed (`fp.to_sbv`).
    ToBv(RoundingMode, u32, TermId, bool),
    /// A two-operand predicate.
    Pred(TermId, TermId, PredOp),
    /// A one-operand class predicate.
    Classify(TermId, ClassOp),
}

#[derive(Clone, Copy)]
/// The arithmetic of an `fp.*` operator with two operand slots.
pub(crate) enum BinOp {
    /// `fp.add`.
    Add,
    /// `fp.sub`.
    Sub,
    /// `fp.mul`.
    Mul,
    /// `fp.div`.
    Div,
    /// `fp.rem`.
    Rem,
    /// `fp.min`.
    Min,
    /// `fp.max`.
    Max,
    /// `FpSqrt(rm, a)` rides the Binary shape with both operand slots = `a`
    /// so the rounding mode travels with it; only `vals[0]` participates.
    Sqrt,
}

#[derive(Clone, Copy)]
/// The arithmetic of a unary `fp.*` operator.
pub(crate) enum UnOp {
    /// `fp.abs`.
    Abs,
    /// `fp.neg`.
    Neg,
}

#[derive(Clone, Copy)]
/// The comparison of an `fp.*` predicate.
pub(crate) enum PredOp {
    /// `fp.eq`.
    Eq,
    /// `fp.lt`.
    Lt,
    /// `fp.leq`.
    Leq,
    /// `fp.gt`.
    Gt,
    /// `fp.geq`.
    Geq,
}

#[derive(Clone, Copy)]
/// The IEEE-754 class an `fp.is*` predicate tests.
pub(crate) enum ClassOp {
    /// `fp.isNormal`.
    IsNormal,
    /// `fp.isSubnormal`.
    IsSubnormal,
    /// `fp.isZero`.
    IsZero,
    /// `fp.isInfinite`.
    IsInfinite,
    /// `fp.isNaN`.
    IsNaN,
    /// `fp.isNegative`.
    IsNegative,
    /// `fp.isPositive`.
    IsPositive,
}

impl FpOpShape {
    /// The operand terms of this operation, in declaration order.
    fn operands(&self) -> SmallVec<[TermId; 3]> {
        match *self {
            Self::Binary(_, a, b, _) => smallvec::smallvec![a, b],
            Self::Fma(_, a, b, c) => smallvec::smallvec![a, b, c],
            Self::Unary(a, _) => smallvec::smallvec![a],
            Self::ToFp(_, _, _, a)
            | Self::FromReal(_, _, _, a)
            | Self::FromBv(_, _, _, a, _)
            | Self::ToBv(_, _, a, _) => smallvec::smallvec![a],
            Self::Pred(a, b, _) => smallvec::smallvec![a, b],
            Self::Classify(a, _) => smallvec::smallvec![a],
        }
    }

    /// The exact value/truth of the operation at concrete operand values.
    fn evaluate(&self, engine: &mut Ieee754Engine, vals: &[FpValue]) -> FpValueOrBool {
        match *self {
            // Intercepted in `fold_one` before evaluation (the operand is
            // Real-sorted; `vals` never carries it).  The placeholder keeps
            // this match exhaustive without a partial arm.
            Self::FromReal(_, _, _, _) | Self::FromBv(_, _, _, _, _) | Self::ToBv(_, _, _, _) => {
                FpValueOrBool::Bool(false)
            }
            Self::Binary(rm, _, _, op) => {
                engine.set_rounding_mode(engine_rm(rm));
                let value = match op {
                    BinOp::Add => engine.add(&vals[0], &vals[1]),
                    BinOp::Sub => engine.sub(&vals[0], &vals[1]),
                    BinOp::Mul => engine.mul(&vals[0], &vals[1]),
                    BinOp::Div => engine.div(&vals[0], &vals[1]),
                    BinOp::Rem => engine.rem(&vals[0], &vals[1]),
                    BinOp::Min => engine.min(&vals[0], &vals[1]),
                    BinOp::Max => engine.max(&vals[0], &vals[1]),
                    BinOp::Sqrt => engine.sqrt(&vals[0]),
                };
                FpValueOrBool::Value(value)
            }
            Self::Fma(rm, _, _, _) => {
                engine.set_rounding_mode(engine_rm(rm));
                FpValueOrBool::Value(engine.fma(&vals[0], &vals[1], &vals[2]))
            }
            Self::Unary(_, op) => {
                let value = match op {
                    UnOp::Abs => engine.abs(&vals[0]),
                    UnOp::Neg => engine.neg(&vals[0]),
                };
                FpValueOrBool::Value(value)
            }
            Self::ToFp(rm, eb, sb, _) => {
                engine.set_rounding_mode(engine_rm(rm));
                FpValueOrBool::Value(convert_format(engine, &vals[0], FpFormat::new(eb, sb)))
            }
            Self::Pred(_, _, op) => {
                // IEEE-754 comparisons: every ordering predicate is false
                // when either operand is NaN, and `±0` compare equal.
                let b = match op {
                    PredOp::Eq => engine.eq(&vals[0], &vals[1]),
                    PredOp::Lt => engine.lt(&vals[0], &vals[1]),
                    PredOp::Leq => engine.eq(&vals[0], &vals[1]) || engine.lt(&vals[0], &vals[1]),
                    PredOp::Gt => engine.gt(&vals[0], &vals[1]),
                    PredOp::Geq => engine.eq(&vals[0], &vals[1]) || engine.gt(&vals[0], &vals[1]),
                };
                FpValueOrBool::Bool(b)
            }
            Self::Classify(_, op) => {
                let class = engine.classify(&vals[0]);
                use crate::fp::ieee754_full::FpClass;
                let sign = vals[0].sign;
                let b = match op {
                    ClassOp::IsNormal => {
                        matches!(class, FpClass::NegativeNormal | FpClass::PositiveNormal)
                    }
                    ClassOp::IsSubnormal => {
                        matches!(
                            class,
                            FpClass::NegativeSubnormal | FpClass::PositiveSubnormal
                        )
                    }
                    ClassOp::IsZero => {
                        matches!(class, FpClass::NegativeZero | FpClass::PositiveZero)
                    }
                    ClassOp::IsInfinite => class.is_infinite(),
                    ClassOp::IsNaN => class.is_nan(),
                    // The sign bit.  NaN decodes with the canonical sign
                    // `false` above, so `isNegative (NaN)` is false and
                    // `isPositive (NaN)` is true – the reference semantics of
                    // the payload-less `(_ NaN e s)` literal.
                    ClassOp::IsNegative => sign && !class.is_nan(),
                    ClassOp::IsPositive => !sign && !class.is_nan(),
                };
                FpValueOrBool::Bool(b)
            }
        }
    }
}

/// What evaluating an operator shape yields: a value, or a Boolean for a predicate.
pub(crate) enum FpValueOrBool {
    /// A computed value.
    Value(FpValue),
    /// A predicate's truth value.
    Bool(bool),
}

/// Classify a collected term into its foldable shape, or `None` for the
/// deliberately unfolded kinds (`FpRoundToIntegral` – no exact engine
/// implementation) and non-operations.
pub(crate) fn fp_op_shape(kind: &TermKind) -> Option<FpOpShape> {
    match kind {
        TermKind::FpAdd(rm, a, b) => Some(FpOpShape::Binary(*rm, *a, *b, BinOp::Add)),
        TermKind::FpSub(rm, a, b) => Some(FpOpShape::Binary(*rm, *a, *b, BinOp::Sub)),
        TermKind::FpMul(rm, a, b) => Some(FpOpShape::Binary(*rm, *a, *b, BinOp::Mul)),
        TermKind::FpDiv(rm, a, b) => Some(FpOpShape::Binary(*rm, *a, *b, BinOp::Div)),
        TermKind::FpRem(a, b) => {
            // `fp.rem` is exact: no rounding mode participates.
            Some(FpOpShape::Binary(RoundingMode::RNE, *a, *b, BinOp::Rem))
        }
        TermKind::FpMin(a, b) => Some(FpOpShape::Binary(RoundingMode::RNE, *a, *b, BinOp::Min)),
        TermKind::FpMax(a, b) => Some(FpOpShape::Binary(RoundingMode::RNE, *a, *b, BinOp::Max)),
        TermKind::FpFma(rm, a, b, c) => Some(FpOpShape::Fma(*rm, *a, *b, *c)),
        TermKind::FpAbs(a) => Some(FpOpShape::Unary(*a, UnOp::Abs)),
        TermKind::FpNeg(a) => Some(FpOpShape::Unary(*a, UnOp::Neg)),
        TermKind::FpSqrt(rm, a) => Some(FpOpShape::Binary(*rm, *a, *a, BinOp::Sqrt)),
        TermKind::FpToFp { rm, eb, sb, arg } => Some(FpOpShape::ToFp(*rm, *eb, *sb, *arg)),
        TermKind::RealToFp { rm, eb, sb, arg } => Some(FpOpShape::FromReal(*rm, *eb, *sb, *arg)),
        TermKind::SBVToFp { rm, eb, sb, arg } => Some(FpOpShape::FromBv(*rm, *eb, *sb, *arg, true)),
        TermKind::UBVToFp { rm, eb, sb, arg } => {
            Some(FpOpShape::FromBv(*rm, *eb, *sb, *arg, false))
        }
        TermKind::FpToSBV { rm, arg, width } => Some(FpOpShape::ToBv(*rm, *width, *arg, true)),
        TermKind::FpToUBV { rm, arg, width } => Some(FpOpShape::ToBv(*rm, *width, *arg, false)),
        TermKind::FpEq(a, b) => Some(FpOpShape::Pred(*a, *b, PredOp::Eq)),
        TermKind::FpLt(a, b) => Some(FpOpShape::Pred(*a, *b, PredOp::Lt)),
        TermKind::FpLeq(a, b) => Some(FpOpShape::Pred(*a, *b, PredOp::Leq)),
        TermKind::FpGt(a, b) => Some(FpOpShape::Pred(*a, *b, PredOp::Gt)),
        TermKind::FpGeq(a, b) => Some(FpOpShape::Pred(*a, *b, PredOp::Geq)),
        TermKind::FpIsNormal(a) => Some(FpOpShape::Classify(*a, ClassOp::IsNormal)),
        TermKind::FpIsSubnormal(a) => Some(FpOpShape::Classify(*a, ClassOp::IsSubnormal)),
        TermKind::FpIsZero(a) => Some(FpOpShape::Classify(*a, ClassOp::IsZero)),
        TermKind::FpIsInfinite(a) => Some(FpOpShape::Classify(*a, ClassOp::IsInfinite)),
        TermKind::FpIsNaN(a) => Some(FpOpShape::Classify(*a, ClassOp::IsNaN)),
        TermKind::FpIsNegative(a) => Some(FpOpShape::Classify(*a, ClassOp::IsNegative)),
        TermKind::FpIsPositive(a) => Some(FpOpShape::Classify(*a, ClassOp::IsPositive)),
        _ => None,
    }
}

/// Assemble `¬g1 ∨ … ∨ ¬gk ∨ conclusion` (just `conclusion` when no guard
/// survives – the operation's operands were all class-pinned constants).
pub(crate) fn build_fold_lemma(
    guards: &[TermId],
    conclusion: TermId,
    manager: &mut TermManager,
) -> TermId {
    if guards.is_empty() {
        return conclusion;
    }
    let mut disjuncts: Vec<TermId> = Vec::with_capacity(guards.len() + 1);
    for &g in guards {
        disjuncts.push(manager.mk_not(g));
    }
    disjuncts.push(conclusion);
    manager.mk_or(disjuncts)
}

/// The rounding mode as the IEEE-754 engine spells it.
pub(crate) fn engine_rm(rm: RoundingMode) -> FpRoundingMode {
    match rm {
        RoundingMode::RNE => FpRoundingMode::RoundNearestTiesToEven,
        RoundingMode::RNA => FpRoundingMode::RoundNearestTiesToAway,
        RoundingMode::RTP => FpRoundingMode::RoundTowardPositive,
        RoundingMode::RTN => FpRoundingMode::RoundTowardNegative,
        RoundingMode::RTZ => FpRoundingMode::RoundTowardZero,
    }
}

/// The exact rational value of an Int/Real-sorted ground term: numeric
/// literals and the exact arithmetic connectives.  `None` for anything else
/// (variables, `div`/`mod`, quantifiers, …) – the callers fold/refine
/// honestly without it.  Iterative post-order walk (the explicit-stack rule
/// over user-controlled DAG depth), memoized on `TermId`.  The combine step
/// re-derives its operand ids from the term kind and reads their values
/// back from the memo, so no values travel through the stack.
pub fn eval_rational(root: TermId, manager: &TermManager) -> Option<BigRational> {
    nixie_core::stack_guard!(None);
    enum Step {
        Open(TermId),
        Combine(TermId),
    }
    let mut memo: FxHashMap<TermId, Option<BigRational>> = FxHashMap::default();
    let mut stack = vec![Step::Open(root)];
    while let Some(step) = stack.pop() {
        let term = match step {
            Step::Open(term) => {
                if memo.contains_key(&term) {
                    continue;
                }
                let Some(td) = manager.get(term) else {
                    memo.insert(term, None);
                    continue;
                };
                // Collect the operand ids for the combinators; everything
                // else is either a literal (emitted) or unsupported (None).
                let operands: Option<SmallVec<[TermId; 4]>> = match &td.kind {
                    TermKind::IntConst(n) => {
                        memo.insert(term, Some(BigRational::from(n.clone())));
                        None
                    }
                    TermKind::RealConst(r) => {
                        memo.insert(
                            term,
                            Some(BigRational::new(
                                num_bigint::BigInt::from(*r.numer()),
                                num_bigint::BigInt::from(*r.denom()),
                            )),
                        );
                        None
                    }
                    TermKind::Neg(a) => Some(smallvec::smallvec![*a]),
                    TermKind::Sub(a, b) => Some(smallvec::smallvec![*a, *b]),
                    TermKind::Div(a, b) => Some(smallvec::smallvec![*a, *b]),
                    TermKind::Add(args) => Some(args.iter().copied().collect()),
                    TermKind::Mul(args) => Some(args.iter().copied().collect()),
                    _ => {
                        memo.insert(term, None);
                        None
                    }
                };
                if let Some(ops) = operands {
                    stack.push(Step::Combine(term));
                    for &op in ops.iter().rev() {
                        stack.push(Step::Open(op));
                    }
                }
                continue;
            }
            Step::Combine(term) => term,
        };
        // Combine: pull the operands' values from the memo.  A child that
        // could not be evaluated poisons this term (None), never a default.
        let Some(td) = manager.get(term) else {
            memo.insert(term, None);
            continue;
        };
        let value: Option<BigRational> = match &td.kind {
            TermKind::Neg(a) => memo.get(a).cloned().flatten().map(|v| -v),
            TermKind::Sub(a, b) => match (
                memo.get(a).cloned().flatten(),
                memo.get(b).cloned().flatten(),
            ) {
                (Some(x), Some(y)) => Some(x - y),
                _ => None,
            },
            TermKind::Div(a, b) => match (
                memo.get(a).cloned().flatten(),
                memo.get(b).cloned().flatten(),
            ) {
                (Some(x), Some(y)) if !y.is_zero() => Some(x / y),
                _ => None,
            },
            TermKind::Add(args) => {
                let mut acc = BigRational::zero();
                for &a in args {
                    match memo.get(&a).cloned().flatten() {
                        Some(v) => acc += v,
                        None => {
                            acc = BigRational::zero();
                            break;
                        }
                    }
                }
                // Distinguish "all-zero sum" from "poisoned": use the same
                // Option flow as the other arms via a flag.
                let poisoned = args
                    .iter()
                    .any(|a| memo.get(a).cloned().flatten().is_none());
                if poisoned { None } else { Some(acc) }
            }
            TermKind::Mul(args) => {
                let mut acc = BigRational::from(BigInt::from(1));
                let mut poisoned = false;
                for &a in args {
                    match memo.get(&a).cloned().flatten() {
                        Some(v) => acc *= v,
                        None => {
                            poisoned = true;
                            break;
                        }
                    }
                }
                if poisoned { None } else { Some(acc) }
            }
            _ => None,
        };
        memo.insert(term, value);
    }
    memo.get(&root).cloned().flatten()
}

/// The `Rational64` view of an exact rational, when both parts fit – used
/// only to MINT guard atoms (`mk_real` takes a `Rational64`); the rounding
/// itself always stays on `BigRational`.
pub(crate) fn rat64(r: &BigRational) -> Option<num_rational::Rational64> {
    let n = r.numer().to_i64()?;
    let d = r.denom().to_i64()?;
    Some(num_rational::Rational64::new(n, d))
}

/// Round the exact rational `r` to the IEEE-754 `(eb, sb)` grid under `rm`
/// – a single correctly-rounded step, from first principles (the exact
/// `BigInt` analogue of the generator-side oracle in `bench/obligation`'s
/// `fpboundary` family). Every rational has a correctly-rounded image for
/// supported formats (2–15 exponent bits, 2–64 significand bits), including
/// overflow (per-mode ±inf / max-finite) and underflow (subnormal grid,
/// per-mode ±0 / ±min-subnormal). Unsupported formats return `None`.
pub fn rational_to_fp(r: &BigRational, eb: u32, sb: u32, rm: RoundingMode) -> Option<FpValue> {
    if !(2..=15).contains(&eb) || !(2..=64).contains(&sb) {
        return None;
    }
    let format = FpFormat::new(eb, sb);
    if r.is_zero() {
        // The exact zero converts to +0 (the real 0 has no sign; z3 agrees).
        return Some(FpValue::pos_zero(format));
    }
    let neg = r.is_negative();
    let n = r.numer().abs();
    let d = r.denom();

    // bias and exponent bounds of the target format
    let bias: i64 = (1i64 << (eb - 1)) - 1;
    let p: i64 = sb as i64; // significand bits incl. implicit
    let e_min_unit: i64 = 1 - bias - (p - 1); // binary exp of the subnormal LSB
    let e_max: i64 = bias; // max normal binary exponent

    // floor(log2(n/d)) via bit lengths, corrected by one comparison.
    let bits = |x: &BigInt| (x.bits() as i64) - 1; // floor(log2 x) for x>0
    let mut bin_exp = bits(&n) - bits(d);
    // Compare n/d against 2^bin_exp: n ? d << bin_exp (or n << -bin_exp).
    if bin_exp >= 0 {
        if n < (d.clone() << bin_exp) {
            bin_exp -= 1;
        }
    } else if (n.clone() << (-bin_exp)) < d.clone() {
        bin_exp -= 1;
    }

    // Far overflow: beyond max normal + 1 full exponent step – no rounding
    // can come back inside more than one ulp, so saturate per mode.
    if bin_exp > e_max + 1 {
        return Some(saturate_overflow(neg, rm, format));
    }
    // Grid: the normal grid's LSB sits at bin_exp - (p-1), but never below
    // the subnormal unit.
    let unit_exp = (bin_exp - (p - 1)).max(e_min_unit);
    // cell = floor(|r| / 2^unit_exp) and the exact remainder, via BigInt
    // division: |r| = n/d; cell = floor(n / (d·2^unit_exp)) when unit_exp ≥ 0,
    // else floor(n·2^-unit_exp / d).
    let (cell, rem_num, rem_den) = if unit_exp >= 0 {
        let den = d.clone() << unit_exp;
        let q = &n / &den;
        let rem = &n - &q * &den;
        (q, rem, den)
    } else {
        let num = n.clone() << (-unit_exp);
        let q = &num / d;
        let rem = &num - &q * d;
        (q, rem, d.clone())
    };
    let inexact = !rem_num.is_zero();
    // The halfway mark: |r| - cell·2^unit_exp vs 2^(unit_exp-1) ⟺
    // rem/den vs 1/2 ⟺ 2·rem vs den.
    let twice_rem = rem_num << 1;
    let (above_half, at_half) = if inexact {
        (twice_rem > rem_den, twice_rem == rem_den)
    } else {
        (false, false)
    };
    let lsb = (&cell & BigInt::from(1)) == BigInt::from(1);
    let round_away = match rm {
        RoundingMode::RNE => above_half || (at_half && lsb),
        RoundingMode::RNA => above_half || at_half,
        RoundingMode::RTP => !neg && inexact,
        RoundingMode::RTN => neg && inexact,
        RoundingMode::RTZ => false,
    };
    let mut cell = cell;
    if round_away {
        cell += 1u32;
    }
    // Assemble.  Subnormal grid: cells are the significand field (≤ 2^(p-1)-1,
    // a carry reaching 2^(p-1) is the smallest normal).
    let subnormal_grid = bin_exp - (p - 1) < e_min_unit;
    if subnormal_grid {
        let smallest_normal = BigInt::from(1u8) << (p - 1);
        if cell >= smallest_normal {
            return Some(FpValue {
                sign: neg,
                exponent: 1,
                significand: 0,
                format,
            });
        }
        return Some(FpValue {
            sign: neg,
            exponent: 0,
            // p-1 = sb-1 ≤ 63 for every real format; checked for safety.
            significand: cell.to_u64()?,
            format,
        });
    }
    let normal_max = BigInt::from(1u8) << p;
    if cell >= normal_max {
        // Carry out of the normal grid: one exponent up (possibly overflow).
        let bin_exp_after = unit_exp + (p - 1) + 1;
        if bin_exp_after > e_max {
            return Some(saturate_overflow(neg, rm, format));
        }
        return Some(FpValue {
            sign: neg,
            exponent: u64::try_from(bin_exp_after + bias).ok()?,
            significand: 0,
            format,
        });
    }
    let bin_exp_final = unit_exp + (p - 1);
    if bin_exp_final > e_max {
        // Rounding carried into the overflow range from below.
        return Some(saturate_overflow(neg, rm, format));
    }
    let biased = bin_exp_final + bias;
    let implicit = BigInt::from(1u8) << (p - 1);
    let frac = cell - implicit;
    Some(FpValue {
        sign: neg,
        exponent: u64::try_from(biased).ok()?,
        significand: frac.to_u64()?,
        format,
    })
}

/// Saturate a beyond-range value per mode (the exact analogue of the
/// engine's `overflow_result`).
pub(crate) fn saturate_overflow(neg: bool, rm: RoundingMode, format: FpFormat) -> FpValue {
    match rm {
        RoundingMode::RTP if neg => FpValue {
            sign: neg,
            exponent: (1u64 << format.exponent_bits) - 2,
            significand: (1u64 << (format.significand_bits - 1)) - 1,
            format,
        },
        RoundingMode::RTN if !neg => FpValue {
            sign: neg,
            exponent: (1u64 << format.exponent_bits) - 2,
            significand: (1u64 << (format.significand_bits - 1)) - 1,
            format,
        },
        RoundingMode::RTZ => FpValue {
            sign: neg,
            exponent: (1u64 << format.exponent_bits) - 2,
            significand: (1u64 << (format.significand_bits - 1)) - 1,
            format,
        },
        _ => {
            if neg {
                FpValue::neg_infinity(format)
            } else {
                FpValue::pos_infinity(format)
            }
        }
    }
}

/// Whether a Real/Int-sorted ground term contains no `div` / `mod` /
/// numeric-`ite` sub-term – the kinds whose defining axioms exist only in
/// integer mode.  Iterative structural scan.
pub(crate) fn real_term_arith_clean(root: TermId, manager: &TermManager) -> bool {
    let mut stack = vec![root];
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        let Some(td) = manager.get(term) else {
            continue;
        };
        match &td.kind {
            TermKind::Div(..) | TermKind::Mod(..) => return false,
            TermKind::Ite(..) => {
                // Only NUMERIC ites are axiom-bearing kinds; a Bool ite
                // (e.g. a rounding-mode case split) is harmless, but
                // distinguishing needs the sort – treat any ite under a
                // real term as numeric (the conservative, honest choice).
                return false;
            }
            _ => {}
        }
        nixie_core::ast::traversal::structural_children(&td.kind, &mut stack);
    }
    true
}

/// The exact rational value of a `BitVecConst` term under `signed`
/// (two's-complement) or unsigned interpretation.  `None` for any other
/// kind.
pub(crate) fn bv_term_rational(
    term: TermId,
    signed: bool,
    manager: &TermManager,
) -> Option<BigRational> {
    let td = manager.get(term)?;
    let (value, width) = match &td.kind {
        TermKind::BitVecConst { value, width } => (value.clone(), *width),
        _ => return None,
    };
    let value = if signed && width > 0 && value.bits() == u64::from(width) {
        // MSB set: two's complement value − 2^width
        value - (num_bigint::BigInt::from(1) << width)
    } else {
        value
    };
    Some(BigRational::from(value))
}

/// The exact rational value of a finite `FpValue` (`None` for NaN and the
/// infinities): `mant · 2^exp2` with the implicit bit in place for normals.
pub fn fp_value_rational(v: &FpValue) -> Option<BigRational> {
    let f = v.format;
    if !(2..=15).contains(&f.exponent_bits) || !(2..=64).contains(&f.significand_bits) {
        return None;
    }
    let emax = (1u64 << f.exponent_bits) - 1;
    let hidden = 1u64 << (f.significand_bits - 1);
    if v.exponent >= emax || v.significand >= hidden {
        return None;
    }
    let mant = BigInt::from(if v.exponent == 0 {
        v.significand
    } else {
        v.significand | hidden
    });
    let bias = (1i64 << (f.exponent_bits - 1)) - 1;
    // Subnormal and zero encodings use the minimum normal exponent, with
    // no hidden bit. Scale by 2^exp2, not its reciprocal.
    let exp2 = v.exponent.max(1) as i64 - bias - (i64::from(f.significand_bits) - 1);
    let mag = if exp2 >= 0 {
        BigRational::from(mant << exp2)
    } else {
        BigRational::new(mant, BigInt::from(1) << (-exp2))
    };
    Some(if v.sign { -mag } else { mag })
}

#[cfg(test)]
mod rational_value_tests;

/// Round a finite fp value's exact rational to the INTEGER grid under
/// `rm` – the single rounding step of `fp.to_sbv`/`fp.to_ubv`.
pub(crate) fn fp_value_rounded_to_integer(v: &FpValue, rm: RoundingMode) -> Option<BigInt> {
    let r = fp_value_rational(v)?;
    let neg = r.is_negative();
    let n = r.numer().abs();
    let d = r.denom();
    let floor = &n / d;
    let rem = &n % d;
    if rem.is_zero() {
        return Some(if neg { -floor } else { floor });
    }
    let round_away = match rm {
        RoundingMode::RNE => {
            // nearest, ties to even on the integer grid
            let twice = &rem << 1;
            twice > *d || (twice == *d && (&floor & BigInt::from(1)) == BigInt::from(1))
        }
        RoundingMode::RNA => (&rem << 1) >= *d,
        RoundingMode::RTP => !neg,
        RoundingMode::RTN => neg,
        RoundingMode::RTZ => false,
    };
    let cell = if round_away { floor + 1 } else { floor };
    Some(if neg { -cell } else { cell })
}

#[cfg(test)]
mod conv_tests;

/// Cap on distinct operations folded per pass. A cap trip defers the
/// remaining folds to the next `check`; it never half-folds an operation.
const MAX_FP_FOLD_OPS: usize = 512;

/// Orchestrator view for the floating-point fold pass (ADR 0030): read the
/// asserted goal and the e-graph's constant pins, declare newly minted
/// literal bit-patterns in EUF, and emit guarded ground lemmas through
/// [`LemmaSink`].
pub trait FpFoldHost: LemmaSink {
    /// The asserted formulas, in assertion order.
    fn assertions(&self) -> &[TermId];

    /// Read-only access to the e-graph for class constant witnesses.
    fn euf(&self) -> &EufSolver;

    /// Register a minted FP literal's bit-pattern key in the e-graph.
    fn declare_fp_const(&mut self, lit: TermId, key: FpConstKey);
}

/// Scoped ledger for ground floating-point fold lemmas.
#[derive(Debug, Default)]
pub struct FpFoldState {
    /// Ground FP fold lemmas already emitted (hash-consed term ids), scoped
    /// by the trail (`LemmaTrailEntry::FpFoldLemma`) in lockstep with the SAT
    /// clauses `pop` retracts.
    pub fp_fold_lemmas: FxHashSet<TermId>,
}

/// One resolved pin: an exact value, the literal term that carries it (the
/// guard atoms' right-hand side), and the guard atoms that force the pinned
/// term to that value in the theory.
#[derive(Clone)]
struct FpPin {
    value: FpValue,
    witness: TermId,
    guards: Vec<TermId>,
}

impl FpFoldState {
    /// An empty fold-lemma ledger.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// One round of FP constant folding. Runs in the early `check_core` phase
    /// alongside the other theory-lemma instantiation passes; the clauses it
    /// asserts join the problem the upcoming search solves.
    pub fn instantiate_fp_folds(
        &mut self,
        host: &mut dyn FpFoldHost,
        manager: &mut TermManager,
    ) -> bool {
        let mut ops: Vec<TermId> = Vec::new();
        {
            let mut visited: FxHashSet<TermId> = FxHashSet::default();
            let mut stack: Vec<TermId> = host.assertions().to_vec();
            while let Some(term) = stack.pop() {
                if !visited.insert(term) {
                    continue;
                }
                let Some(td) = manager.get(term) else {
                    continue;
                };
                if matches!(td.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                    continue;
                }
                if fp_op_shape(&td.kind).is_some() {
                    ops.push(term);
                }
                collect_structural_children(&td.kind, &mut stack);
            }
        }
        if ops.is_empty() {
            return false;
        }

        let mut added_any = false;
        let mut engine = Ieee754Engine::new();
        let mut pinned: FxHashMap<TermId, FpPin> = FxHashMap::default();
        let mut folded: FxHashSet<TermId> = FxHashSet::default();
        let mut folded_ops = 0usize;
        loop {
            let mut progress = fp_define_pass(host, &mut pinned, manager);
            for &op in &ops {
                if folded.contains(&op) || folded_ops >= MAX_FP_FOLD_OPS {
                    continue;
                }
                let Some((pin, added)) = self.fold_one(op, &mut engine, &pinned, host, manager)
                else {
                    continue;
                };
                progress = true;
                folded_ops += 1;
                folded.insert(op);
                added_any = true;
                let _ = added;
                if let Some(pin) = pin {
                    pinned.insert(op, pin);
                }
            }
            if !progress || folded_ops >= MAX_FP_FOLD_OPS {
                break;
            }
        }
        added_any
    }

    /// Fold `op` under the current pins, emitting its guarded lemma when the
    /// operation and all its operands are foldable.
    fn fold_one(
        &mut self,
        op: TermId,
        engine: &mut Ieee754Engine,
        pinned: &FxHashMap<TermId, FpPin>,
        host: &mut dyn FpFoldHost,
        manager: &mut TermManager,
    ) -> Option<(Option<FpPin>, bool)> {
        let mut added_any = false;
        let shape = {
            let td = manager.get(op)?;
            fp_op_shape(&td.kind)?
        };
        if let FpOpShape::ToBv(rm, width, arg, signed) = shape {
            let pin = resolve_fp_operand(host, arg, pinned, manager)?;
            let cell = fp_value_rounded_to_integer(&pin.value, rm)?;
            let fits = if signed {
                let lo = -(BigInt::from(1) << (width - 1));
                let hi = BigInt::from(1) << (width - 1);
                cell >= lo && cell < hi
            } else {
                cell >= BigInt::from(0) && cell < (BigInt::from(1) << width)
            };
            if !fits {
                return None;
            }
            let encoded = if cell.sign() == num_bigint::Sign::Minus {
                cell.clone() + (BigInt::from(1) << width)
            } else {
                cell.clone()
            };
            let lit = manager.mk_bitvec(encoded, width);
            let guards = pin.guards.clone();
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp_fold_lemmas.insert(lemma);
            if added {
                host.record_trail(LemmaTrailEntry::FpFoldLemma(lemma));
                host.assert_ground_lemma(lemma, manager);
            }
            return Some((None, added));
        }
        if let FpOpShape::FromBv(rm, eb, sb, arg, signed) = shape {
            let (rational, witness) = if let Some(r) = bv_term_rational(arg, signed, manager) {
                (r, arg)
            } else if let Some(w) = bv_pin_witness(host, arg, manager)
                && let Some(r) = bv_term_rational(w, signed, manager)
            {
                (r, w)
            } else {
                return None;
            };
            let value = rational_to_fp(&rational, eb, sb, rm)?;
            let guards = if witness == arg {
                Vec::new()
            } else {
                vec![manager.mk_eq(arg, witness)]
            };
            let lit = mint_fp_lit(&value, manager);
            host.declare_fp_const(lit, fp_const_key(&value));
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp_fold_lemmas.insert(lemma);
            if added {
                host.record_trail(LemmaTrailEntry::FpFoldLemma(lemma));
                host.assert_ground_lemma(lemma, manager);
            }
            return Some((
                Some(FpPin {
                    value,
                    witness: lit,
                    guards,
                }),
                added,
            ));
        }
        if let FpOpShape::FromReal(rm, eb, sb, arg) = shape {
            let rational = eval_rational(arg, manager)?;
            let value = rational_to_fp(&rational, eb, sb, rm)?;
            let mut guards: Vec<TermId> = Vec::new();
            let is_literal = manager.get(arg).is_some_and(|td| {
                matches!(td.kind, TermKind::IntConst(_) | TermKind::RealConst(_))
            });
            if !is_literal {
                let r64 = rat64(&rational)?;
                if !real_term_arith_clean(arg, manager) {
                    return None;
                }
                let lit_real = manager.mk_real(r64);
                guards.push(manager.mk_eq(arg, lit_real));
            }
            let lit = mint_fp_lit(&value, manager);
            host.declare_fp_const(lit, fp_const_key(&value));
            let conclusion = manager.mk_eq(op, lit);
            let lemma = build_fold_lemma(&guards, conclusion, manager);
            let added = self.fp_fold_lemmas.insert(lemma);
            if added {
                host.record_trail(LemmaTrailEntry::FpFoldLemma(lemma));
                host.assert_ground_lemma(lemma, manager);
            }
            return Some((
                Some(FpPin {
                    value,
                    witness: lit,
                    guards,
                }),
                added,
            ));
        }
        let mut values: SmallVec<[FpValue; 3]> = SmallVec::new();
        let mut guard_atoms: Vec<TermId> = Vec::new();
        for operand in shape.operands() {
            let pin = resolve_fp_operand(host, operand, pinned, manager)?;
            values.push(pin.value);
            for g in pin.guards {
                if !guard_atoms.contains(&g) {
                    guard_atoms.push(g);
                }
            }
        }
        let result = shape.evaluate(engine, &values);
        let fold_pin = match result {
            FpValueOrBool::Value(value) => {
                let lit = mint_fp_lit(&value, manager);
                host.declare_fp_const(lit, fp_const_key(&value));
                Some(FpPin {
                    value,
                    witness: lit,
                    guards: guard_atoms.clone(),
                })
            }
            FpValueOrBool::Bool(_) => None,
        };
        let lemma = match result {
            FpValueOrBool::Value(_) => {
                let conclusion = manager.mk_eq(op, fold_pin.as_ref().map_or(op, |p| p.witness));
                build_fold_lemma(&guard_atoms, conclusion, manager)
            }
            FpValueOrBool::Bool(b) => {
                let conclusion = if b { op } else { manager.mk_not(op) };
                build_fold_lemma(&guard_atoms, conclusion, manager)
            }
        };
        if self.fp_fold_lemmas.insert(lemma) {
            added_any = true;
            host.record_trail(LemmaTrailEntry::FpFoldLemma(lemma));
            host.assert_ground_lemma(lemma, manager);
        }
        let _ = shape;
        Some((fold_pin, added_any))
    }
}

/// Pin `(= term literal)` conjuncts of the assertion set: an equality reached
/// at positive polarity whose one side decodes to an FP literal (or is already
/// pinned) pins the other side.
fn fp_define_pass(
    host: &dyn FpFoldHost,
    pinned: &mut FxHashMap<TermId, FpPin>,
    manager: &mut TermManager,
) -> bool {
    let mut progress = false;
    let mut stack: Vec<TermId> = host.assertions().to_vec();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) {
            continue;
        }
        let step: Option<(TermId, TermId)> = {
            let Some(td) = manager.get(term) else {
                continue;
            };
            match &td.kind {
                TermKind::And(args) => {
                    stack.extend(args.iter().copied());
                    None
                }
                TermKind::Eq(l, r) => Some((*l, *r)),
                _ => None,
            }
        };
        if let Some((l, r)) = step {
            if !pinned.contains_key(&l)
                && let Some(pin) = resolve_fp_operand(host, r, pinned, manager)
            {
                let mut guards = pin.guards;
                guards.push(term);
                pinned.insert(l, FpPin { guards, ..pin });
                progress = true;
            }
            if !pinned.contains_key(&r)
                && let Some(pin) = resolve_fp_operand(host, l, pinned, manager)
            {
                let mut guards = pin.guards;
                guards.push(term);
                pinned.insert(r, FpPin { guards, ..pin });
                progress = true;
            }
        }
    }
    progress
}

/// Resolve `term` to a concrete pin.
fn resolve_fp_operand(
    host: &dyn FpFoldHost,
    term: TermId,
    pinned: &FxHashMap<TermId, FpPin>,
    manager: &mut TermManager,
) -> Option<FpPin> {
    if let Some(value) = fp_const_value(term, manager) {
        return Some(FpPin {
            value,
            witness: term,
            guards: Vec::new(),
        });
    }
    if let Some(pin) = pinned.get(&term) {
        return Some(pin.clone());
    }
    let euf = host.euf();
    if !pinned.is_empty()
        && let Some(node) = euf.term_to_node(term)
    {
        for (other, pin) in pinned {
            if let Some(other_node) = euf.term_to_node(*other)
                && euf.are_equal_immutable(other_node, node)
            {
                return Some(pin.clone());
            }
        }
    }
    let witness = euf.class_const_witness(term)?;
    let value = fp_const_value(witness, manager)?;
    Some(FpPin {
        value,
        witness,
        guards: vec![manager.mk_eq(term, witness)],
    })
}

/// The `BitVecConst` term a bit-vector operand is pinned to.
fn bv_pin_witness(host: &dyn FpFoldHost, term: TermId, manager: &TermManager) -> Option<TermId> {
    if let Some(w) = host.euf().class_const_witness(term) {
        return Some(w);
    }
    let is_bv_const = |t: TermId| {
        manager
            .get(t)
            .is_some_and(|d| matches!(d.kind, TermKind::BitVecConst { .. }))
    };
    let mut stack: Vec<TermId> = host.assertions().to_vec();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    while let Some(t) = stack.pop() {
        if !visited.insert(t) {
            continue;
        }
        let Some(td) = manager.get(t) else {
            continue;
        };
        match &td.kind {
            TermKind::And(args) => stack.extend(args.iter().copied()),
            TermKind::Eq(l, r) => {
                if *l == term && is_bv_const(*r) {
                    return Some(*r);
                }
                if *r == term && is_bv_const(*l) {
                    return Some(*l);
                }
            }
            _ => {}
        }
    }
    None
}
