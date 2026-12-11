//! Model validation utilities
//!
//! This module provides functionality to validate that a model satisfies
//! a set of assertions, which is crucial for correctness checking.

use crate::ast::{Model, ModelValue, TermId, TermKind, TermManager};
use crate::error::{NixieError, Result};
use crate::prelude::*;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};

/// Work item of the iterative model evaluator.
enum EvalFrame {
    /// Classify a term and schedule whatever operands it needs.
    Enter(TermId),
    /// Sequential, short-circuiting fold of an `and`/`or` operand list.
    BoolFold {
        /// The `and`/`or` term being folded.
        id: TermId,
        /// Index of the operand whose value is now available.
        idx: usize,
        /// `true` for `and` (neutral value `true`), `false` for `or`.
        conjunction: bool,
    },
    /// The condition of an `ite` has been evaluated; pick a branch.
    IteBranch(TermId),
    /// Copy the value of the taken `ite` branch to the `ite` itself.
    IteResult {
        /// The `ite` term.
        id: TermId,
        /// The branch that was taken.
        branch: TermId,
    },
    /// Combine the values of all (strictly evaluated) operands.
    Combine(TermId),
}

/// Evaluate a term under a model with an explicit stack and a value cache.
///
/// This is the single implementation behind both [`eval_term`] and
/// [`CachedEvaluator`]. It replaces two structurally identical recursive
/// evaluators that had no depth bound at all – and the public `eval_term`
/// had no cache either, so it re-evaluated shared sub-terms once per path,
/// which is exponential on a hash-consed DAG.
///
/// The lazy evaluation order of the recursive form is preserved exactly:
/// `and`/`or` stop at the first decisive operand (so a `false` conjunct
/// still yields `false` even when a later conjunct is not evaluable), and
/// `ite` evaluates only the branch its condition selects.
fn eval_cached(
    root: TermId,
    manager: &TermManager,
    model: &Model,
    cache: &mut FxHashMap<TermId, Option<ModelValue>>,
) -> Option<ModelValue> {
    let mut stack = vec![EvalFrame::Enter(root)];

    while let Some(frame) = stack.pop() {
        match frame {
            EvalFrame::Enter(id) => {
                if cache.contains_key(&id) {
                    continue;
                }
                let Some(term) = manager.get(id) else {
                    cache.insert(id, None);
                    continue;
                };

                match &term.kind {
                    // Constants
                    TermKind::True => {
                        cache.insert(id, Some(ModelValue::Bool(true)));
                    }
                    TermKind::False => {
                        cache.insert(id, Some(ModelValue::Bool(false)));
                    }
                    TermKind::IntConst(n) => {
                        cache.insert(id, Some(ModelValue::Int(n.clone())));
                    }
                    TermKind::RealConst(r) => {
                        // Convert Rational<i64> to BigRational
                        let numer = BigInt::from(*r.numer());
                        let denom = BigInt::from(*r.denom());
                        cache.insert(id, Some(ModelValue::Real(BigRational::new(numer, denom))));
                    }
                    // A field numeral is already normalized into [0, p)
                    // at construction; carried exactly (`BigInt` – the ZK
                    // moduli are 254 bits, and this value feeds certified
                    // mode, where truncation would certify wrong models).
                    TermKind::FfConst { value, field } => {
                        let value = ModelValue::FiniteField {
                            value: value.clone(),
                            field: *field,
                        };
                        let valid = valid_field_leaf(&value, term.sort, manager);
                        cache.insert(id, valid.then_some(value));
                    }
                    TermKind::BitVecConst { value, width } => {
                        // `ModelValue::BitVec` carries a `BigUint`, so every
                        // width is representable exactly. An earlier form took
                        // `value.iter_u64_digits().next()` – the *low 64 bits*
                        // – regardless of the declared width, so a 128-bit
                        // constant silently became a different value of the
                        // same declared width, and `validate_assertion` could
                        // certify a model that does not satisfy the assertion.
                        cache.insert(id, bitvec_const_value(value, *width));
                    }

                    // Variables - look up in model
                    TermKind::Var(_) => {
                        let value = model
                            .get_assignment(id)
                            .cloned()
                            .filter(|value| valid_field_leaf(value, term.sort, manager));
                        cache.insert(id, value);
                    }

                    // Uninterpreted function application: its value is
                    // whatever the model assigns to the application term
                    // (per-application lookup). As a *certificate* this is
                    // sound only together with the caller's congruence
                    // check: the lookups define the function's graph, which
                    // must be well-defined on equal argument values (see
                    // the certified-mode gate in nixie-solver, which runs
                    // exactly that check before accepting a `Sat`).
                    TermKind::Apply { .. } => {
                        let value = model
                            .get_assignment(id)
                            .cloned()
                            .filter(|value| valid_field_leaf(value, term.sort, manager));
                        cache.insert(id, value);
                    }

                    // Distinct: evaluate every operand; the pairwise check
                    // happens in `Combine`. Zero or one operand is trivially
                    // distinct (SMT-LIB semantics).
                    TermKind::Distinct(args) => match args.first() {
                        None => {
                            cache.insert(id, Some(ModelValue::Bool(true)));
                        }
                        Some(_) => {
                            stack.push(EvalFrame::Combine(id));
                            for &arg in args.iter() {
                                stack.push(EvalFrame::Enter(arg));
                            }
                        }
                    },

                    // Short-circuiting boolean connectives
                    TermKind::And(args) | TermKind::Or(args) => {
                        let conjunction = matches!(&term.kind, TermKind::And(_));
                        match args.first() {
                            None => {
                                cache.insert(id, Some(ModelValue::Bool(conjunction)));
                            }
                            Some(&first) => {
                                stack.push(EvalFrame::BoolFold {
                                    id,
                                    idx: 0,
                                    conjunction,
                                });
                                stack.push(EvalFrame::Enter(first));
                            }
                        }
                    }

                    TermKind::Ite(cond, _, _) => {
                        stack.push(EvalFrame::IteBranch(id));
                        stack.push(EvalFrame::Enter(*cond));
                    }

                    // Strictly evaluated operators
                    TermKind::Not(arg)
                    | TermKind::Neg(arg)
                    | TermKind::BvNot(arg)
                    | TermKind::BvExtract { arg, .. } => {
                        stack.push(EvalFrame::Combine(id));
                        stack.push(EvalFrame::Enter(*arg));
                    }
                    TermKind::Implies(lhs, rhs)
                    | TermKind::Xor(lhs, rhs)
                    | TermKind::Eq(lhs, rhs)
                    | TermKind::Lt(lhs, rhs)
                    | TermKind::Le(lhs, rhs)
                    | TermKind::Gt(lhs, rhs)
                    | TermKind::Ge(lhs, rhs)
                    | TermKind::Sub(lhs, rhs)
                    | TermKind::Div(lhs, rhs)
                    | TermKind::Mod(lhs, rhs)
                    | TermKind::BvConcat(lhs, rhs)
                    | TermKind::BvAnd(lhs, rhs)
                    | TermKind::BvOr(lhs, rhs)
                    | TermKind::BvXor(lhs, rhs)
                    | TermKind::BvAdd(lhs, rhs)
                    | TermKind::BvSub(lhs, rhs)
                    | TermKind::BvMul(lhs, rhs)
                    | TermKind::BvUdiv(lhs, rhs)
                    | TermKind::BvSdiv(lhs, rhs)
                    | TermKind::BvUrem(lhs, rhs)
                    | TermKind::BvSrem(lhs, rhs)
                    | TermKind::BvShl(lhs, rhs)
                    | TermKind::BvLshr(lhs, rhs)
                    | TermKind::BvAshr(lhs, rhs)
                    | TermKind::BvUlt(lhs, rhs)
                    | TermKind::BvUle(lhs, rhs)
                    | TermKind::BvSlt(lhs, rhs)
                    | TermKind::BvSle(lhs, rhs) => {
                        stack.push(EvalFrame::Combine(id));
                        stack.push(EvalFrame::Enter(*lhs));
                        stack.push(EvalFrame::Enter(*rhs));
                    }
                    // Finite-field operators: every operand evaluates,
                    // the modular arithmetic happens in `Combine`.
                    TermKind::FfAdd(args) | TermKind::FfMul(args) | TermKind::FfBitsum(args) => {
                        stack.push(EvalFrame::Combine(id));
                        for &arg in args.iter() {
                            stack.push(EvalFrame::Enter(arg));
                        }
                    }
                    TermKind::FfNeg(arg) => {
                        stack.push(EvalFrame::Combine(id));
                        stack.push(EvalFrame::Enter(*arg));
                    }
                    TermKind::Add(args) | TermKind::Mul(args) => {
                        stack.push(EvalFrame::Combine(id));
                        for &arg in args.iter() {
                            stack.push(EvalFrame::Enter(arg));
                        }
                    }
                    // `Distinct` operands are scheduled the same way; its
                    // `Combine` case performs the pairwise comparison.

                    // For other operations, we can't evaluate without more
                    // information: an honest "unknown", never a default value.
                    _ => {
                        cache.insert(id, None);
                    }
                }
            }

            EvalFrame::BoolFold {
                id,
                idx,
                conjunction,
            } => {
                let Some(term) = manager.get(id) else {
                    cache.insert(id, None);
                    continue;
                };
                let args = match &term.kind {
                    TermKind::And(args) | TermKind::Or(args) => args,
                    // `BoolFold` is only ever scheduled for `and`/`or`.
                    _ => {
                        cache.insert(id, None);
                        continue;
                    }
                };
                let Some(&current) = args.get(idx) else {
                    cache.insert(id, Some(ModelValue::Bool(conjunction)));
                    continue;
                };

                match cache.get(&current).cloned().flatten() {
                    Some(ModelValue::Bool(b)) if b != conjunction => {
                        // Decisive operand: `false` in a conjunction, `true`
                        // in a disjunction.
                        cache.insert(id, Some(ModelValue::Bool(b)));
                    }
                    Some(ModelValue::Bool(_)) => match args.get(idx + 1) {
                        Some(&next) => {
                            stack.push(EvalFrame::BoolFold {
                                id,
                                idx: idx + 1,
                                conjunction,
                            });
                            stack.push(EvalFrame::Enter(next));
                        }
                        None => {
                            cache.insert(id, Some(ModelValue::Bool(conjunction)));
                        }
                    },
                    _ => {
                        cache.insert(id, None);
                    }
                }
            }

            EvalFrame::IteBranch(id) => {
                let Some(term) = manager.get(id) else {
                    cache.insert(id, None);
                    continue;
                };
                let TermKind::Ite(cond, then_branch, else_branch) = &term.kind else {
                    cache.insert(id, None);
                    continue;
                };
                let branch = match cache.get(cond).cloned().flatten() {
                    Some(ModelValue::Bool(true)) => *then_branch,
                    Some(ModelValue::Bool(false)) => *else_branch,
                    _ => {
                        cache.insert(id, None);
                        continue;
                    }
                };
                stack.push(EvalFrame::IteResult { id, branch });
                stack.push(EvalFrame::Enter(branch));
            }

            EvalFrame::IteResult { id, branch } => {
                let value = cache.get(&branch).cloned().flatten();
                cache.insert(id, value);
            }

            EvalFrame::Combine(id) => {
                let Some(term) = manager.get(id) else {
                    cache.insert(id, None);
                    continue;
                };
                let operand = |child: &TermId,
                               cache: &FxHashMap<TermId, Option<ModelValue>>|
                 -> Option<ModelValue> {
                    cache.get(child).cloned().flatten()
                };

                let value = match &term.kind {
                    TermKind::Not(arg) => match operand(arg, cache) {
                        Some(ModelValue::Bool(b)) => Some(ModelValue::Bool(!b)),
                        _ => None,
                    },
                    TermKind::Implies(lhs, rhs) => {
                        match (operand(lhs, cache), operand(rhs, cache)) {
                            (Some(ModelValue::Bool(a)), Some(ModelValue::Bool(b))) => {
                                Some(ModelValue::Bool(!a || b))
                            }
                            _ => None,
                        }
                    }
                    TermKind::Xor(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(ModelValue::Bool(a)), Some(ModelValue::Bool(b))) => {
                            Some(ModelValue::Bool(a != b))
                        }
                        _ => None,
                    },
                    TermKind::Eq(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => Some(ModelValue::Bool(a == b)),
                        _ => None,
                    },
                    TermKind::Distinct(args) => {
                        // Every operand must be fully evaluated – no partial
                        // judgement on a partial table. The comparison is
                        // structural over `ModelValue` (derived `Eq`):
                        // uninterpreted values compare by (sort, id), so two
                        // witnesses are equal exactly when they denote the
                        // same domain element.
                        let values: Option<Vec<ModelValue>> =
                            args.iter().map(|a| operand(a, cache)).collect();
                        values.map(|vs| {
                            ModelValue::Bool((1..vs.len()).all(|i| (0..i).all(|j| vs[i] != vs[j])))
                        })
                    }
                    TermKind::Lt(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => compare_lt(&a, &b).map(ModelValue::Bool),
                        _ => None,
                    },
                    TermKind::Le(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => compare_le(&a, &b).map(ModelValue::Bool),
                        _ => None,
                    },
                    TermKind::Gt(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => compare_lt(&b, &a).map(ModelValue::Bool),
                        _ => None,
                    },
                    TermKind::Ge(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => compare_le(&b, &a).map(ModelValue::Bool),
                        _ => None,
                    },
                    TermKind::FfAdd(args) => {
                        // The neutral element depends on the field, so the
                        // fold starts at the first operand (an empty sum
                        // cannot occur: the builders keep ≥ 2).
                        fold_operands_from_first(args, |a, b| ff_pair(a, b, manager, true), cache)
                    }
                    TermKind::FfMul(args) => {
                        fold_operands_from_first(args, |a, b| ff_pair(a, b, manager, false), cache)
                    }
                    TermKind::FfBitsum(args) => ff_bitsum_value(args, manager, cache),
                    TermKind::FfNeg(arg) => {
                        operand(arg, cache).and_then(|v| ff_neg_value(v, manager))
                    }
                    TermKind::Add(args) => {
                        fold_operands(args, ModelValue::Int(BigInt::zero()), add_values, cache)
                    }
                    TermKind::Mul(args) => {
                        fold_operands(args, ModelValue::Int(BigInt::one()), mul_values, cache)
                    }
                    TermKind::Sub(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => sub_values(&a, &b),
                        _ => None,
                    },
                    TermKind::Neg(arg) => operand(arg, cache).and_then(|v| neg_value(&v)),
                    TermKind::Div(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => div_values(&a, &b),
                        _ => None,
                    },
                    TermKind::Mod(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (Some(a), Some(b)) => mod_values(&a, &b),
                        _ => None,
                    },
                    // Bit-vector operations (simplified - full implementation
                    // would be more complex)
                    TermKind::BvNot(arg) => match operand(arg, cache) {
                        // Complementing within the declared width is exact at
                        // any width: XOR with the all-ones mask. Only width 0
                        // (not a legal bit-vector sort) is refused.
                        Some(ModelValue::BitVec { value, width }) => {
                            bitvec_width_mask(width).map(|mask| ModelValue::BitVec {
                                value: (value & &mask) ^ mask,
                                width,
                            })
                        }
                        _ => None,
                    },
                    TermKind::BvAnd(lhs, rhs) => match (operand(lhs, cache), operand(rhs, cache)) {
                        (
                            Some(ModelValue::BitVec {
                                value: v1,
                                width: w1,
                            }),
                            Some(ModelValue::BitVec {
                                value: v2,
                                width: w2,
                            }),
                        ) if w1 == w2 => bitvec_width_mask(w1).map(|mask| ModelValue::BitVec {
                            value: v1 & v2 & mask,
                            width: w1,
                        }),
                        _ => None,
                    },
                    TermKind::BvOr(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Or)
                    }
                    TermKind::BvXor(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Xor)
                    }
                    TermKind::BvAdd(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Add)
                    }
                    TermKind::BvSub(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Sub)
                    }
                    TermKind::BvMul(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Mul)
                    }
                    TermKind::BvUdiv(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Udiv)
                    }
                    TermKind::BvSdiv(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Sdiv)
                    }
                    TermKind::BvUrem(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Urem)
                    }
                    TermKind::BvSrem(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Srem)
                    }
                    TermKind::BvShl(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Shl)
                    }
                    TermKind::BvLshr(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Lshr)
                    }
                    TermKind::BvAshr(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Ashr)
                    }
                    TermKind::BvUlt(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Ult)
                    }
                    TermKind::BvUle(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Ule)
                    }
                    TermKind::BvSlt(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Slt)
                    }
                    TermKind::BvSle(lhs, rhs) => {
                        bv_binary(operand(lhs, cache), operand(rhs, cache), ExactBvOp::Sle)
                    }
                    TermKind::BvConcat(lhs, rhs) => {
                        bv_concat(operand(lhs, cache), operand(rhs, cache))
                    }
                    TermKind::BvExtract { high, low, arg } => {
                        bv_extract(operand(arg, cache), *high, *low)
                    }
                    // `Combine` is only ever scheduled for the kinds above.
                    _ => None,
                };
                cache.insert(id, value);
            }
        }
    }

    cache.get(&root).cloned().flatten()
}

/// The all-ones mask for `width` bits, or `None` if `width` is 0.
///
/// [`ModelValue::BitVec`] stores an arbitrary-precision bit pattern, so every
/// legal width is representable exactly. `width == 0` is not a legal
/// bit-vector sort, and refusing it is an honest failure rather than a
/// silently clamped mask.
fn bitvec_width_mask(width: u32) -> Option<BigUint> {
    match width {
        0 => None,
        w => Some(crate::ast::model::bitvec_mask(w)),
    }
}

/// Convert a bit-vector constant into a model value.
///
/// The mathematical value is reduced modulo `2^width` (the standard SMT-LIB
/// bit-vector interpretation, which also gives negative literals their
/// two's-complement bit pattern). The reduction is exact at every width, so
/// wide constants are evaluated rather than reported as unknown; only the
/// illegal `width == 0` sort yields `None`.
fn bitvec_const_value(value: &BigInt, width: u32) -> Option<ModelValue> {
    if width == 0 {
        return None;
    }
    Some(ModelValue::from_bitvec_int(value, width))
}

#[derive(Clone, Copy)]
enum ExactBvOp {
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    Shl,
    Lshr,
    Ashr,
    Ult,
    Ule,
    Slt,
    Sle,
}

fn bv_binary(
    lhs: Option<ModelValue>,
    rhs: Option<ModelValue>,
    op: ExactBvOp,
) -> Option<ModelValue> {
    let (
        ModelValue::BitVec { value: lhs, width },
        ModelValue::BitVec {
            value: rhs,
            width: rhs_width,
        },
    ) = (lhs?, rhs?)
    else {
        return None;
    };
    if width == 0 || width != rhs_width {
        return None;
    }

    let mask = bitvec_width_mask(width)?;
    let modulus = &mask + BigUint::one();
    let lhs = lhs & &mask;
    let rhs = rhs & &mask;
    let lhs_negative = bv_is_negative(&lhs, width);
    let rhs_negative = bv_is_negative(&rhs, width);
    let bits = |value: BigUint| Some(ModelValue::from_bitvec_bits(value, width));
    let signed_cmp = || match (lhs_negative, rhs_negative) {
        (false, false) | (true, true) => lhs.cmp(&rhs),
        (true, false) => core::cmp::Ordering::Less,
        (false, true) => core::cmp::Ordering::Greater,
    };

    match op {
        ExactBvOp::Or => bits(lhs | rhs),
        ExactBvOp::Xor => bits(lhs ^ rhs),
        ExactBvOp::Add => bits((lhs + rhs) % &modulus),
        ExactBvOp::Sub => bits((&lhs + &modulus - rhs) % &modulus),
        ExactBvOp::Mul => bits((lhs * rhs) % &modulus),
        ExactBvOp::Udiv => {
            if rhs.is_zero() {
                bits(mask)
            } else {
                bits(lhs / rhs)
            }
        }
        ExactBvOp::Urem => {
            if rhs.is_zero() {
                bits(lhs)
            } else {
                bits(lhs % rhs)
            }
        }
        ExactBvOp::Sdiv => {
            if rhs.is_zero() {
                return if lhs_negative {
                    bits(BigUint::one())
                } else {
                    bits(mask)
                };
            }
            let abs_lhs = if lhs_negative {
                bv_negate(&lhs, &modulus)
            } else {
                lhs
            };
            let abs_rhs = if rhs_negative {
                bv_negate(&rhs, &modulus)
            } else {
                rhs
            };
            let quotient = abs_lhs / abs_rhs;
            bits(if lhs_negative != rhs_negative {
                bv_negate(&quotient, &modulus)
            } else {
                quotient
            })
        }
        ExactBvOp::Srem => {
            if rhs.is_zero() {
                return bits(lhs);
            }
            let abs_lhs = if lhs_negative {
                bv_negate(&lhs, &modulus)
            } else {
                lhs
            };
            let abs_rhs = if rhs_negative {
                bv_negate(&rhs, &modulus)
            } else {
                rhs
            };
            let remainder = abs_lhs % abs_rhs;
            bits(if lhs_negative {
                bv_negate(&remainder, &modulus)
            } else {
                remainder
            })
        }
        ExactBvOp::Shl | ExactBvOp::Lshr | ExactBvOp::Ashr => {
            if rhs >= BigUint::from(width) {
                return match op {
                    ExactBvOp::Ashr if lhs_negative => bits(mask),
                    _ => bits(BigUint::ZERO),
                };
            }
            let shift = rhs.to_u32()?;
            match op {
                ExactBvOp::Shl => bits((lhs << shift) & mask),
                ExactBvOp::Lshr => bits(lhs >> shift),
                ExactBvOp::Ashr if lhs_negative => {
                    let shifted = &lhs >> shift;
                    let fill = &mask ^ (&mask >> shift);
                    bits(shifted | fill)
                }
                ExactBvOp::Ashr => bits(lhs >> shift),
                _ => None,
            }
        }
        ExactBvOp::Ult => Some(ModelValue::Bool(lhs < rhs)),
        ExactBvOp::Ule => Some(ModelValue::Bool(lhs <= rhs)),
        ExactBvOp::Slt => Some(ModelValue::Bool(signed_cmp() == core::cmp::Ordering::Less)),
        ExactBvOp::Sle => Some(ModelValue::Bool(
            signed_cmp() != core::cmp::Ordering::Greater,
        )),
    }
}

fn bv_is_negative(value: &BigUint, width: u32) -> bool {
    width != 0 && ((value >> (width - 1)) & BigUint::one()) == BigUint::one()
}

fn bv_negate(value: &BigUint, modulus: &BigUint) -> BigUint {
    if value.is_zero() {
        BigUint::ZERO
    } else {
        modulus - value
    }
}

fn bv_concat(lhs: Option<ModelValue>, rhs: Option<ModelValue>) -> Option<ModelValue> {
    let (
        ModelValue::BitVec {
            value: lhs,
            width: lhs_width,
        },
        ModelValue::BitVec {
            value: rhs,
            width: rhs_width,
        },
    ) = (lhs?, rhs?)
    else {
        return None;
    };
    if lhs_width == 0 || rhs_width == 0 {
        return None;
    }
    let width = lhs_width.checked_add(rhs_width)?;
    Some(ModelValue::from_bitvec_bits(
        (lhs << rhs_width) | rhs,
        width,
    ))
}

fn bv_extract(value: Option<ModelValue>, high: u32, low: u32) -> Option<ModelValue> {
    let ModelValue::BitVec {
        value,
        width: source_width,
    } = value?
    else {
        return None;
    };
    if high < low || high >= source_width {
        return None;
    }
    let width = high.checked_sub(low)?.checked_add(1)?;
    Some(ModelValue::from_bitvec_bits(value >> low, width))
}

/// Left-fold the already-evaluated operands of an n-ary arithmetic term.
///
/// Check representation identity and canonical encoding before trusting a
/// field-valued model leaf, even when no arithmetic operator consumes it.
fn valid_field_leaf(value: &ModelValue, sort: crate::sort::SortId, manager: &TermManager) -> bool {
    let Some(crate::sort::SortKind::FiniteField(expected)) =
        manager.sorts.get(sort).map(|s| &s.kind)
    else {
        return !matches!(value, ModelValue::FiniteField { .. });
    };
    let ModelValue::FiniteField { value, field } = value else {
        return false;
    };
    if field != expected {
        return false;
    }
    let Some(desc) = manager.sorts.field_desc(*field) else {
        return false;
    };
    let Some(encoded) = value.to_biguint() else {
        return false;
    };
    &encoded < desc.modulus()
}

/// Modular addition over one `BigInt` pair.
fn ff_add_mod(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    use num_integer::Integer;
    (a + b).mod_floor(p)
}

/// Modular multiplication over one `BigInt` pair.
fn ff_mul_mod(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    use num_integer::Integer;
    (a * b).mod_floor(p)
}

/// One modular field operation over a same-field pair; mixed fields are a
/// type error (the parser rejects them) and evaluate to `None`, so the
/// certified verdict fails closed.
fn ff_pair(
    lhs: &ModelValue,
    rhs: &ModelValue,
    manager: &TermManager,
    add: bool,
) -> Option<ModelValue> {
    match (lhs, rhs) {
        (
            ModelValue::FiniteField {
                value: a,
                field: fa,
            },
            ModelValue::FiniteField {
                value: b,
                field: fb,
            },
        ) if fa == fb => {
            let value = if let Some(binary) = manager.sorts.field_desc(*fa)?.binary() {
                let (a, b) = (a.to_biguint()?, b.to_biguint()?);
                BigInt::from(if add {
                    binary.add(&a, &b)?
                } else {
                    binary.mul(&a, &b)?
                })
            } else {
                let modulus = ff_modulus(fa, manager)?;
                if add {
                    ff_add_mod(a, b, &modulus)
                } else {
                    ff_mul_mod(a, b, &modulus)
                }
            };
            Some(ModelValue::FiniteField { value, field: *fa })
        }
        _ => None,
    }
}

/// Field negation: `p − v` (exact for `v ∈ [0, p)`; `0` maps to `0`).
fn ff_neg_value(v: ModelValue, manager: &TermManager) -> Option<ModelValue> {
    match v {
        ModelValue::FiniteField { value, field } => {
            if let Some(binary) = manager.sorts.field_desc(field)?.binary() {
                if !binary.contains(&value.to_biguint()?) {
                    return None;
                }
                return Some(ModelValue::FiniteField { value, field });
            }
            let modulus = ff_modulus(&field, manager)?;
            let negated = if value.is_zero() {
                value
            } else {
                modulus - value
            };
            Some(ModelValue::FiniteField {
                value: negated,
                field,
            })
        }
        _ => None,
    }
}

/// The little-endian bit-sum `Σ 2ⁱ·bᵢ`, exact mod `p`.
fn ff_bitsum_value(
    args: &[TermId],
    manager: &TermManager,
    cache: &FxHashMap<TermId, Option<ModelValue>>,
) -> Option<ModelValue> {
    let mut acc = BigInt::zero();
    let mut power = BigInt::one();
    let mut field: Option<crate::sort::field::FieldId> = None;
    for arg in args {
        match cache.get(arg).cloned().flatten()? {
            ModelValue::FiniteField { value, field: f } => {
                match field {
                    None => field = Some(f),
                    Some(seen) if seen == f => {}
                    Some(_) => return None, // mixed fields: type error
                }
                if let Some(binary) = manager.sorts.field_desc(f)?.binary() {
                    if !binary.contains(&value.to_biguint()?) {
                        return None;
                    }
                    if power.is_one() {
                        acc = value;
                    }
                    power = BigInt::zero(); // integer 2 embeds as zero
                } else {
                    acc += &power * &value;
                }
            }
            _ => return None,
        }
        power *= 2;
    }
    let field = field?;
    if manager.sorts.field_desc(field)?.binary().is_some() {
        return Some(ModelValue::FiniteField { value: acc, field });
    }
    let modulus = ff_modulus(&field, manager)?;
    use num_integer::Integer;
    Some(ModelValue::FiniteField {
        value: acc.mod_floor(&modulus),
        field,
    })
}

/// The exact modulus of a prime field, as a signed integer, resolved
/// through the manager's field table.
fn ff_modulus(field: &crate::sort::field::FieldId, manager: &TermManager) -> Option<BigInt> {
    let modulus = manager.sorts.field_table().modulus(*field)?;
    Some(BigInt::from_bytes_le(
        num_bigint::Sign::Plus,
        &modulus.to_bytes_le(),
    ))
}

/// Fold from the FIRST operand (no externally supplied neutral element –
/// the field's own zero/one depend on the field the operands name).
fn fold_operands_from_first(
    args: &[TermId],
    combine: impl Fn(&ModelValue, &ModelValue) -> Option<ModelValue>,
    cache: &FxHashMap<TermId, Option<ModelValue>>,
) -> Option<ModelValue> {
    let (first, rest) = args.split_first()?;
    let mut result = cache.get(first).cloned().flatten()?;
    for arg in rest {
        let value = cache.get(arg).cloned().flatten()?;
        result = combine(&result, &value)?;
    }
    Some(result)
}

fn fold_operands(
    args: &[TermId],
    neutral: ModelValue,
    combine: fn(&ModelValue, &ModelValue) -> Option<ModelValue>,
    cache: &FxHashMap<TermId, Option<ModelValue>>,
) -> Option<ModelValue> {
    let Some((first, rest)) = args.split_first() else {
        return Some(neutral);
    };
    let mut result = cache.get(first).cloned().flatten()?;
    for arg in rest {
        let value = cache.get(arg).cloned().flatten()?;
        result = combine(&result, &value)?;
    }
    Some(result)
}

/// Evaluate a term under a given model
///
/// Returns `None` if the term cannot be fully evaluated (e.g., uninterpreted function
/// without interpretation, or variable without assignment).
pub fn eval_term(term_id: TermId, manager: &TermManager, model: &Model) -> Option<ModelValue> {
    let mut cache = FxHashMap::default();
    eval_cached(term_id, manager, model, &mut cache)
}

/// Validate that a model satisfies an assertion
pub fn validate_assertion(assertion: TermId, manager: &TermManager, model: &Model) -> Result<bool> {
    match eval_term(assertion, manager, model) {
        Some(ModelValue::Bool(b)) => Ok(b),
        Some(_) => Err(NixieError::Internal(
            "Assertion did not evaluate to a boolean value".to_string(),
        )),
        None => Err(NixieError::Internal(
            "Could not fully evaluate assertion under model".to_string(),
        )),
    }
}

/// Validate that a model satisfies all assertions
pub fn validate_model(assertions: &[TermId], manager: &TermManager, model: &Model) -> Result<bool> {
    for &assertion in assertions {
        if !validate_assertion(assertion, manager, model)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Cached term evaluator for improved performance
///
/// This evaluator maintains a cache of already-evaluated terms to avoid
/// redundant computation when the same subterms appear multiple times.
pub struct CachedEvaluator<'a> {
    manager: &'a TermManager,
    model: &'a Model,
    cache: FxHashMap<TermId, Option<ModelValue>>,
}

impl<'a> CachedEvaluator<'a> {
    /// Create a new cached evaluator
    #[must_use]
    pub fn new(manager: &'a TermManager, model: &'a Model) -> Self {
        Self {
            manager,
            model,
            cache: FxHashMap::default(),
        }
    }

    /// Evaluate a term using the cache
    pub fn eval(&mut self, term_id: TermId) -> Option<ModelValue> {
        // Check cache first
        if let Some(cached) = self.cache.get(&term_id) {
            return cached.clone();
        }

        // Evaluate and cache the result
        let result = eval_term_internal(term_id, self.manager, self.model, &mut self.cache);
        self.cache.insert(term_id, result.clone());
        result
    }

    /// Validate an assertion using the cached evaluator
    pub fn validate_assertion(&mut self, assertion: TermId) -> Result<bool> {
        match self.eval(assertion) {
            Some(ModelValue::Bool(b)) => Ok(b),
            Some(_) => Err(NixieError::Internal(
                "Assertion did not evaluate to a boolean value".to_string(),
            )),
            None => Err(NixieError::Internal(
                "Could not fully evaluate assertion under model".to_string(),
            )),
        }
    }

    /// Validate multiple assertions using the cached evaluator
    #[cfg(test)]
    pub(crate) fn validate_assertions(&mut self, assertions: &[TermId]) -> Result<bool> {
        for &assertion in assertions {
            if !self.validate_assertion(assertion)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Get the number of cached evaluations
    #[must_use]
    pub fn cache_size(&self) -> usize {
        self.cache.len()
    }

    /// Clear the evaluation cache
    pub fn clear_cache(&mut self) {
        self.cache.clear();
    }
}

/// Internal evaluation function that uses the cache
fn eval_term_internal(
    term_id: TermId,
    manager: &TermManager,
    model: &Model,
    cache: &mut FxHashMap<TermId, Option<ModelValue>>,
) -> Option<ModelValue> {
    eval_cached(term_id, manager, model, cache)
}

// Helper functions for arithmetic operations

fn compare_lt(lhs: &ModelValue, rhs: &ModelValue) -> Option<bool> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) => Some(a < b),
        (ModelValue::Real(a), ModelValue::Real(b)) => Some(a < b),
        _ => None,
    }
}

fn compare_le(lhs: &ModelValue, rhs: &ModelValue) -> Option<bool> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) => Some(a <= b),
        (ModelValue::Real(a), ModelValue::Real(b)) => Some(a <= b),
        _ => None,
    }
}

fn add_values(lhs: &ModelValue, rhs: &ModelValue) -> Option<ModelValue> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) => Some(ModelValue::Int(a + b)),
        (ModelValue::Real(a), ModelValue::Real(b)) => Some(ModelValue::Real(a + b)),
        _ => None,
    }
}

fn mul_values(lhs: &ModelValue, rhs: &ModelValue) -> Option<ModelValue> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) => Some(ModelValue::Int(a * b)),
        (ModelValue::Real(a), ModelValue::Real(b)) => Some(ModelValue::Real(a * b)),
        _ => None,
    }
}

fn sub_values(lhs: &ModelValue, rhs: &ModelValue) -> Option<ModelValue> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) => Some(ModelValue::Int(a - b)),
        (ModelValue::Real(a), ModelValue::Real(b)) => Some(ModelValue::Real(a - b)),
        _ => None,
    }
}

fn neg_value(val: &ModelValue) -> Option<ModelValue> {
    match val {
        ModelValue::Int(n) => Some(ModelValue::Int(-n)),
        ModelValue::Real(r) => Some(ModelValue::Real(-r)),
        _ => None,
    }
}

fn div_values(lhs: &ModelValue, rhs: &ModelValue) -> Option<ModelValue> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) if !b.is_zero() => {
            Some(ModelValue::Int(nixie_math::rational::div_euclid(a, b)))
        }
        (ModelValue::Real(a), ModelValue::Real(b)) if !b.is_zero() => Some(ModelValue::Real(a / b)),
        _ => None,
    }
}

fn mod_values(lhs: &ModelValue, rhs: &ModelValue) -> Option<ModelValue> {
    match (lhs, rhs) {
        (ModelValue::Int(a), ModelValue::Int(b)) if !b.is_zero() => {
            Some(ModelValue::Int(nixie_math::rational::mod_euclid(a, b)))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod bitvec_const_tests;

#[cfg(test)]
mod deep_walk_tests;

// ======== UF certificate evaluation (2026-09 extension) ========
//
// `Apply` evaluates by per-application model lookup and `Distinct` by exact
// pairwise comparison – the two arms the certified-mode UF model
// certificate depends on. These units pin their semantics directly.

#[cfg(test)]
mod uf_eval_tests;
