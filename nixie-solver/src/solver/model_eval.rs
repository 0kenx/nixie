//! The evaluator behind the model-verification soundness gate.
//!
//! [`Solver::model_refutes_assertions`] is the last thing standing between a
//! candidate model and a reported `Sat`: it re-evaluates every top-level
//! assertion under the freshly built model and refuses the verdict when the
//! model does not hold up.  [`Solver::eval_in_model_outcome`] is the evaluator
//! it runs.
//!
//! Two properties of that evaluator are load-bearing and are the reason it
//! lives in its own module rather than inline in the solver:
//!
//! * **It is iterative.**  Terms are evaluated by an explicit frame stack held
//!   on the heap, so a term nested a million levels deep costs a million `Vec`
//!   entries and a constant number of native stack frames.  The recursive
//!   version spent one native frame per nesting level of the assertion, and a
//!   library cannot know how much stack its caller has: an embedder's worker
//!   thread typically gets ~1 MiB, and a `fatal runtime error: stack overflow`
//!   there is a process abort, not a verdict the caller can handle.  Nothing
//!   bounds that depth from the outside either – the SMT-LIB parser's nesting
//!   limit does not apply to terms built through [`TermManager`]'s builder API,
//!   nor to the lemmas the array-axiom refinement loop synthesises.
//! * **Its arithmetic is checked.**  [`EvalVal::Num`] is a fixed-width
//!   `Rational64`, so a sum, difference, product or negation of two
//!   representable model values need not itself be representable.  Every
//!   arithmetic step therefore goes through `checked_*` and reports
//!   [`EvalOutcome::Unrepresentable`] rather than overflowing – see that
//!   variant's documentation for why the unchecked version was a soundness bug
//!   and not merely a robustness one.
//!
//! Reference: Z3's `smt_model_checker.cpp` plays the same role – re-checking a
//! candidate model against the assertions before the verdict is trusted.

mod interpretation;

use super::model_eval_bv::{self, BvBinaryOp, BvCompareOp};
use super::types::Model;
use super::{EvalVal, Solver, encode_depth_limit};
use crate::prelude::*;
use nixie_core::ast::eval_ops::{
    ArithOp, BoolOp, CmpOp, IntDivOp, NumericPolicy, eval_arith, eval_bool_op, eval_cmp,
    eval_distinct, eval_int_div_euclid,
};
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_rational::Rational64;
use num_traits::Zero;
use num_traits::{CheckedAdd, CheckedMul, CheckedSub, ToPrimitive};
use smallvec::SmallVec;

/// What evaluating a term under a candidate model produced.
///
/// The two non-value answers are deliberately *not* the same thing, and the
/// gate treats them differently – see [`Solver::model_refutes_assertions`].
/// Why a candidate model is being refuted, for the model-blocking verdict
/// rule (see [`Solver::model_refutation_kind`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
/// The model certificate's tri-state (see
/// [`Solver::model_certificate_status`]).
pub(super) enum CertStatus {
    /// Every assertion verified true under the published model.
    Pass,
    /// Some assertion concretely FALSE: the candidate violates its own
    /// assertions and may be blocked-and-retried.
    Refuted,
    /// A conjunct the evaluator cannot decide: the honest decline.
    Undecided,
}

#[derive(Debug, Clone, PartialEq)]
pub(super) enum ModelRefutation {
    /// The candidate satisfies no refutation condition.
    No,
    /// A concrete `false` from assigned values / committed polarities:
    /// every assignment the projection block excludes violates the
    /// assertions, so an `Unsat` over such blocks is a genuine `Unsat`.
    Genuine,
    /// The evaluator could not check (its own fixed-width limit): the
    /// block is exploratory – an `Unsat` over it stays `Unknown`.
    Unrepresentable,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum EvalOutcome {
    /// A concrete value the model determines.
    Value(EvalVal),
    /// The model does not determine this term's value: an unconstrained
    /// arithmetic variable, an opaque application the model does not pin, an
    /// operator the gate deliberately declines to decide (`distinct`, a
    /// numeric equality collision, a strict comparison at its boundary), an
    /// ill-typed operand, or a term past the evaluator's depth budget.
    ///
    /// This is the ordinary, expected answer for large parts of any real
    /// formula, and it must never by itself downgrade a `Sat`: the arithmetic
    /// solver represents disequalities by case splitting and strict bounds by
    /// a symbolic delta, so `Undetermined` is what a *perfectly good* model
    /// looks like through this evaluator.
    Undetermined,
    /// The model pinned every operand, but the evaluator's own fixed-width
    /// arithmetic could not represent an intermediate result.
    ///
    /// This is a statement about the evaluator, not about the model, and it is
    /// kept apart from [`EvalOutcome::Undetermined`] because the gate cannot
    /// afford to shrug it off.  Before the arithmetic here was checked, an
    /// overflowing assertion aborted a debug build outright and, in release,
    /// wrapped: `(< (+ 2^62 2^62) 0)` – false under the model, i.e. a genuine
    /// violation – wrapped to `i64::MIN < 0` and reported `true`, so the gate
    /// waved the bad model through as `Sat`.  The mirror image
    /// `(>= (+ 2^62 2^62) 0)` – true under the model – wrapped to `false` and
    /// refuted a perfectly good one.
    Unrepresentable,
}

impl EvalOutcome {
    /// The outcome for a term whose value the model does not determine.
    pub(super) const UNDETERMINED: EvalOutcome = EvalOutcome::Undetermined;

    /// A Boolean outcome.
    pub(super) fn boolean(value: bool) -> Self {
        EvalOutcome::Value(EvalVal::Bool(value))
    }

    /// An exact, already reduced bit-vector value.
    pub(super) fn bits(value: num_bigint::BigInt, width: u32) -> Self {
        EvalOutcome::Value(EvalVal::Bv { value, width })
    }

    /// A numeric outcome.
    fn number(value: Rational64) -> Self {
        EvalOutcome::Value(EvalVal::Num(value))
    }

    /// The value this outcome carries, if any.
    pub(crate) fn value_owned(self) -> Option<EvalVal> {
        match self {
            EvalOutcome::Value(v) => Some(v),
            _ => None,
        }
    }

    /// This outcome demoted to its non-value form: a `Value` the caller could
    /// not use (wrong type, or a sibling operand already failed) is no better
    /// than `Undetermined`, while `Unrepresentable` stays `Unrepresentable`.
    fn demote(self) -> Self {
        match self {
            EvalOutcome::Unrepresentable => EvalOutcome::Unrepresentable,
            _ => EvalOutcome::UNDETERMINED,
        }
    }

    /// The more cautious of two non-value outcomes: `Unrepresentable` wins,
    /// because it is the one the gate must act on.
    fn worse(self, other: Self) -> Self {
        if matches!(self, EvalOutcome::Unrepresentable)
            || matches!(other, EvalOutcome::Unrepresentable)
        {
            EvalOutcome::Unrepresentable
        } else {
            EvalOutcome::UNDETERMINED
        }
    }
}

// Whether the current certificate conjunct's evaluation read any value from
// the LIVE tableau (rather than a published model constant or a δ₀-instantiated
// read) is the solver's `certify_live_read` cell: the certificate resets it per
// conjunct, the live read paths below set it, and the frame machine and
// `combine_eager` receive it as a parameter rather than reading a thread's
// state (two solvers on one thread would otherwise share it).  See
// `EagerKind::CmpStrictCertify`.

/// A fixed-arity operator whose operands are evaluated left to right, stopping
/// at the first operand that does not produce a value.
///
/// The recursive version wrote each of these as `match (rec(a)?, rec(b)?)`, and
/// `?` on the left operand short-circuits before the right one is touched.
/// Evaluation here is pure – no cache, no model mutation – so the only thing
/// that short-circuit ever changed was the cost, and it is kept for that.
#[derive(Debug, Clone, Copy)]

enum EagerKind {
    ModelValue(interpretation::ScalarSort),
    ExactStrict {
        less: bool,
    },
    RealDiv,
    /// `not`
    Not,
    /// `=`
    Eq,
    /// binary `-`
    Sub,
    /// unary `-`
    Neg,
    /// `<` (`strict_less`) or `>`; both soften at the boundary – see
    /// [`cmp_strict`].
    CmpStrict {
        /// `true` for `<`, `false` for `>`.
        less: bool,
    },
    /// `<=` (`or_equal_less`) or `>=`.
    CmpWeak {
        /// `true` for `<=`, `false` for `>=`.
        less: bool,
    },
    /// `=` under the CERTIFICATE: an exact value collision VERIFIES the
    /// equality (it holds under the assignment); distinct values falsify
    /// it.  The certificate's positive direction – the refutation gates'
    /// [`EagerKind::Eq`] keeps collisions `Undetermined`.
    EqCertify,
    /// A STRICT comparison under the CERTIFICATE: at real-part equality a
    /// fully-concrete operand pair is a genuine violation (decisively
    /// false); a live-read operand may have dropped a positive delta, where
    /// equality stays ambiguous (the soften).  See
    /// [`Solver::certify_live_read`].
    CmpStrictCertify {
        /// `true` for `<`, `false` for `>`.
        less: bool,
    },
    /// SMT-LIB `div` on Int (Euclidean: the remainder is non-negative).
    IntDiv,
    /// SMT-LIB `mod` on Int (Euclidean: `0 <= mod < |divisor|`).
    IntMod,
    BvNot,
    BvBinary(BvBinaryOp),
    BvExtract {
        high: u32,
        low: u32,
    },
    BvCompare(BvCompareOp),
}

/// How far an `ite` has got.
#[derive(Debug, Clone, Copy)]
enum IteState {
    /// The condition has not produced a value yet.
    Cond,
    /// The condition selected this branch; the other one is never evaluated.
    Branch(TermId),
}

/// How far an `=>` has got.
#[derive(Debug, Clone)]
enum ImpliesState {
    /// The antecedent has not produced a value yet.
    Antecedent,
    /// The antecedent is `true`, so the implication *is* its consequent.
    ConsequentDecides,
    /// The antecedent produced no usable truth value.  Only a `true`
    /// consequent can still decide the implication; anything else leaves the
    /// carried non-value outcome.
    ConsequentMayRescue(EvalOutcome),
}

/// A pending operator, plus whatever state distinguishes "part-way through"
/// from "ready to combine".
#[derive(Debug)]
enum Op {
    NumericFallback {
        operand: TermId,
        fallback: EvalOutcome,
        live: bool,
    },
    Select(interpretation::Select),
    ExactDistinct {
        operands: SmallVec<[TermId; 4]>,
    },
    BvDistinct {
        operands: SmallVec<[TermId; 4]>,
    },
    /// A fixed-arity operator; only `operands[..arity]` is meaningful.
    Eager {
        /// Operand term ids in evaluation order.
        operands: [TermId; 2],
        /// How many of `operands` this operator takes.
        arity: u8,
        /// What to compute from the operand values.
        kind: EagerKind,
    },
    /// `and` (`conjunction = true`) or `or`, which stop at the first operand
    /// that decides the result but keep scanning the rest otherwise.
    Connective {
        /// Operand term ids in evaluation order.
        operands: SmallVec<[TermId; 4]>,
        /// `true` for `and`, `false` for `or`.
        conjunction: bool,
    },
    /// n-ary `+` (`product = false`) or `*`, folded into `acc` as each operand
    /// arrives so the fold order matches the recursive version exactly.
    Arith {
        /// Operand term ids in evaluation order.
        operands: SmallVec<[TermId; 4]>,
        /// `true` for `*`, `false` for `+`.
        product: bool,
        /// The running sum or product.
        acc: Rational64,
        /// The EXACT running fold once a step left `Rational64` width (see
        /// the fold step in [`Frame::accept`]).
        acc_big: Option<num_rational::BigRational>,
    },
    /// `ite`, which evaluates the condition and then only the taken branch.
    Ite {
        /// The condition.
        cond: TermId,
        /// Branch taken when the condition is `true`.
        then_branch: TermId,
        /// Branch taken when the condition is `false`.
        else_branch: TermId,
        /// How far the `ite` has got.
        state: IteState,
    },
    /// `=>`, whose antecedent decides whether the consequent is consulted at
    /// all and how its answer is used.
    Implies {
        /// The antecedent.
        antecedent: TermId,
        /// The consequent.
        consequent: TermId,
        /// How far the implication has got.
        state: ImpliesState,
    },
}

/// One entry of the driver's explicit stack.
#[derive(Debug)]
struct Frame {
    /// The operator and its per-operator progress.
    op: Op,
    /// How many operands have been consumed so far.
    filled: usize,
    /// Where this frame's operand values start in the driver's value stack.
    base: usize,
    /// The nesting depth of this frame's term, charged against
    /// [`ENCODE_DEPTH_LIMIT`].
    depth: u32,
    /// The most cautious non-value outcome any operand has produced, for the
    /// operators that keep scanning after one.
    carried: Option<EvalOutcome>,
}

/// What reading a term produced.
enum Opened {
    /// A leaf, an operator the gate declines to decide, or an unknown term id.
    Done(EvalOutcome),
    /// A compound term that now needs operands.
    Frame(Frame),
}

/// What the driver must do next for the frame on top of its stack.
enum Step {
    /// Evaluate this operand and hand the result back on the next turn.
    Need(TermId),
    /// The frame is finished; this is its result.
    Done(EvalOutcome),
}

impl Frame {
    /// A frame around an arbitrary [`Op`].  `base` is filled in by the driver
    /// when the frame is pushed, once the value stack's height is known.
    fn new(op: Op, depth: u32) -> Self {
        Self {
            op,
            filled: 0,
            base: 0,
            depth,
            carried: None,
        }
    }

    /// A frame for a one-operand operator.
    fn unary(a: TermId, kind: EagerKind, depth: u32) -> Self {
        Self::new(
            Op::Eager {
                operands: [a, a],
                arity: 1,
                kind,
            },
            depth,
        )
    }

    /// A frame for a two-operand operator, evaluated `a` then `b`.
    fn binary(a: TermId, b: TermId, kind: EagerKind, depth: u32) -> Self {
        Self::new(
            Op::Eager {
                operands: [a, b],
                arity: 2,
                kind,
            },
            depth,
        )
    }

    /// Fold `incoming` (when there is one) into the frame, then say what the
    /// frame needs next.
    fn advance(
        &mut self,
        values: &mut Vec<EvalVal>,
        incoming: Option<EvalOutcome>,
        live_read: &core::cell::Cell<bool>,
    ) -> Step {
        if let Some(result) = incoming
            && let Some(finished) = self.accept(values, result, live_read)
        {
            return Step::Done(finished);
        }
        self.request(values, live_read)
    }

    /// Fold one operand outcome into the frame.
    ///
    /// Returns `Some` when that operand ends the frame there and then – the
    /// short-circuiting cases, where the remaining operands must not be
    /// evaluated.
    fn accept(
        &mut self,
        values: &mut Vec<EvalVal>,
        result: EvalOutcome,
        live_read: &core::cell::Cell<bool>,
    ) -> Option<EvalOutcome> {
        match &mut self.op {
            Op::Select(select) => select.accept(result),
            Op::NumericFallback { fallback, live, .. } => Some(match result {
                EvalOutcome::Undetermined => {
                    if *live {
                        live_read.set(true);
                    }
                    fallback.clone()
                }
                value => value,
            }),
            // A fixed-arity operator gives up at the first operand it cannot
            // use, exactly as the recursive version's `rec(a)?` did.
            Op::Eager { .. } | Op::BvDistinct { .. } | Op::ExactDistinct { .. } => match result {
                EvalOutcome::Value(value) => {
                    values.push(value);
                    self.filled += 1;
                    None
                }
                // `Undetermined` / `Unrepresentable` pass through exactly as
                // `value()`+`demote()` did (`demote` mapped every non-Value
                // outcome to itself except `Undetermined`, which is already
                // itself).
                other => Some(other),
            },
            Op::Connective { conjunction, .. } => {
                let conjunction = *conjunction;
                match result {
                    // The deciding truth value ends the connective outright and
                    // outranks anything an earlier operand carried: `false ∧ ?`
                    // really is `false`.
                    EvalOutcome::Value(EvalVal::Bool(b)) if b != conjunction => {
                        Some(EvalOutcome::boolean(b))
                    }
                    EvalOutcome::Value(EvalVal::Bool(_)) => {
                        self.filled += 1;
                        None
                    }
                    // A non-Boolean operand, or one with no value: remember the
                    // most cautious answer seen and keep scanning, because a
                    // later operand may still decide the connective.
                    other => {
                        let demoted = other.demote();
                        self.carried = Some(match self.carried.take() {
                            Some(existing) => existing.worse(demoted),
                            None => demoted,
                        });
                        self.filled += 1;
                        None
                    }
                }
            }
            Op::Arith {
                product,
                acc,
                acc_big,
                ..
            } => {
                let product = *product;
                // Classify the operand: exact (beyond width), narrow, or
                // unusable (a Bool/Undetermined – demote as before).
                let operand: EvalVal = match result {
                    EvalOutcome::Value(v) => v,
                    other => return Some(other.demote()),
                };
                let widen = |r: &Rational64| {
                    num_rational::BigRational::new(
                        num_bigint::BigInt::from(*r.numer()),
                        num_bigint::BigInt::from(*r.denom()),
                    )
                };
                let (big_op, narrow_op): (Option<num_rational::BigRational>, Option<Rational64>) =
                    match operand {
                        EvalVal::NumBig(b) => (Some((*b).clone()), None),
                        EvalVal::Num(n) => (None, Some(n)),
                        EvalVal::Bool(_) | EvalVal::Bv { .. } => {
                            return Some(EvalOutcome::UNDETERMINED);
                        }
                    };
                // Once any step leaves `Rational64` width (an overflowing
                // fold or a beyond-width operand) the accumulator moves to
                // `BigRational` and stays there: the final may or may not
                // narrow, and comparisons on it are decisive either way
                // (the checked-narrow-only fold used to report
                // `Unrepresentable` here, which the gate treats as a
                // nongenuine block – degrading boundary-valued models).
                if acc_big.is_some() || big_op.is_some() {
                    let cur = acc_big.clone().unwrap_or_else(|| widen(acc));
                    let op = big_op.unwrap_or_else(|| {
                        narrow_op.map_or_else(num_rational::BigRational::zero, |n| widen(&n))
                    });
                    *acc_big = Some(if product { cur * op } else { cur + op });
                } else {
                    let operand = narrow_op.unwrap_or_else(Rational64::zero);
                    // Checked, because `Rational64` is fixed width.  See
                    // [`EvalOutcome::Unrepresentable`] for what the unchecked
                    // fold did to the gate in each build profile.
                    let folded = if product {
                        acc.checked_mul(&operand)
                    } else {
                        acc.checked_add(&operand)
                    };
                    match folded {
                        Some(value) => *acc = value,
                        None => {
                            let cur = widen(acc);
                            let op = widen(&operand);
                            *acc_big = Some(if product { cur * op } else { cur + op });
                        }
                    }
                }
                self.filled += 1;
                None
            }
            Op::Ite {
                then_branch,
                else_branch,
                state,
                ..
            } => match state {
                IteState::Cond => match result {
                    EvalOutcome::Value(EvalVal::Bool(true)) => {
                        *state = IteState::Branch(*then_branch);
                        None
                    }
                    EvalOutcome::Value(EvalVal::Bool(false)) => {
                        *state = IteState::Branch(*else_branch);
                        None
                    }
                    other => Some(other.demote()),
                },
                // The taken branch's outcome *is* the `ite`'s outcome.
                IteState::Branch(_) => Some(result),
            },
            Op::Implies { state, .. } => match state {
                ImpliesState::Antecedent => match result {
                    // `false => _` is `true`, with no look at the consequent.
                    EvalOutcome::Value(EvalVal::Bool(false)) => Some(EvalOutcome::boolean(true)),
                    EvalOutcome::Value(EvalVal::Bool(true)) => {
                        *state = ImpliesState::ConsequentDecides;
                        None
                    }
                    other => {
                        *state = ImpliesState::ConsequentMayRescue(other.demote());
                        None
                    }
                },
                ImpliesState::ConsequentDecides => Some(match result {
                    EvalOutcome::Value(EvalVal::Bool(b)) => EvalOutcome::boolean(b),
                    other => other.demote(),
                }),
                // `_ => true` is `true` whatever the antecedent was.
                ImpliesState::ConsequentMayRescue(carried) => Some(match result {
                    EvalOutcome::Value(EvalVal::Bool(true)) => EvalOutcome::boolean(true),
                    other => carried.clone().worse(other.demote()),
                }),
            },
        }
    }

    /// The next operand to evaluate, or the frame's finished outcome.
    fn request(&mut self, values: &[EvalVal], live_read: &core::cell::Cell<bool>) -> Step {
        match &mut self.op {
            Op::Select(select) => select.request(),
            Op::NumericFallback { operand, .. } => Step::Need(*operand),
            Op::ExactDistinct { operands } => {
                if self.filled < operands.len() {
                    Step::Need(operands[self.filled])
                } else {
                    let values = &values[self.base..];
                    let outcome =
                        match eval_distinct(values, |a, b| match combine_eq_certify(a, b) {
                            EvalOutcome::Value(EvalVal::Bool(eq)) => Ok(eq),
                            other => Err(other.demote()),
                        }) {
                            Ok(holds) => EvalOutcome::boolean(holds),
                            Err(err) => err,
                        };
                    Step::Done(outcome)
                }
            }
            Op::BvDistinct { operands } => {
                if self.filled < operands.len() {
                    Step::Need(operands[self.filled])
                } else {
                    Step::Done(model_eval_bv::all_distinct(&values[self.base..]))
                }
            }
            Op::Eager {
                operands,
                arity,
                kind,
            } => {
                let arity = usize::from(*arity);
                if self.filled < arity {
                    return Step::Need(operands[self.filled]);
                }
                Step::Done(combine_eager(*kind, &values[self.base..], live_read.get()))
            }
            Op::Connective {
                operands,
                conjunction,
            } => {
                if self.filled < operands.len() {
                    Step::Need(operands[self.filled])
                } else {
                    // No operand decided the connective.  If every one agreed
                    // with it the connective holds; otherwise the most cautious
                    // outcome seen stands.
                    Step::Done(match self.carried.clone() {
                        Some(carried) => carried,
                        None => EvalOutcome::boolean(*conjunction),
                    })
                }
            }
            Op::Arith {
                operands,
                acc,
                acc_big,
                ..
            } => {
                if self.filled < operands.len() {
                    Step::Need(operands[self.filled])
                } else if let Some(big) = acc_big {
                    // Publish the exact fold, narrowed when it fits (the
                    // narrow consumers downstream are the fast path).
                    Step::Done(match narrow_big_rational(big) {
                        Some(n) => EvalOutcome::number(n),
                        None => EvalOutcome::Value(EvalVal::NumBig(Box::new(big.clone()))),
                    })
                } else {
                    Step::Done(EvalOutcome::number(*acc))
                }
            }
            Op::Ite { cond, state, .. } => match state {
                IteState::Cond => Step::Need(*cond),
                IteState::Branch(branch) => Step::Need(*branch),
            },
            Op::Implies {
                antecedent,
                consequent,
                state,
            } => match state {
                ImpliesState::Antecedent => Step::Need(*antecedent),
                _ => Step::Need(*consequent),
            },
        }
    }
}

/// Combine the operand values of a fixed-arity operator.
///
/// `values` holds exactly the operands the frame collected, in order; the
/// driver only reaches here once every one of them produced a value.
/// A linear-evaluation value: the narrow `Rational64` fast path,
/// widening exactly on overflow.  The bare `Rational64` folds this
/// helper used to perform WRAPPED silently on `2^63`-scale arguments
/// (the wrap class the main evaluator's exact channel retired,
/// items 81–84); a wrapped candidate value could pair arguments as
/// "equal-valued" that are not (or split a genuinely equal pair),
/// feeding the congruence-blocker a wrong candidate.  The
/// checked-then-exact discipline mirrors `combine_eager`: overflow
/// is not unverifiable – the exact value is computable.
#[derive(Clone, Debug)]
enum LinVal {
    Narrow(num_rational::Rational64),
    Wide(num_rational::BigRational),
}

impl LinVal {
    fn from_narrow(r: num_rational::Rational64) -> Self {
        LinVal::Narrow(r)
    }
    fn to_big(&self) -> num_rational::BigRational {
        match self {
            LinVal::Narrow(r) => num_rational::BigRational::new(
                num_bigint::BigInt::from(*r.numer()),
                num_bigint::BigInt::from(*r.denom()),
            ),
            LinVal::Wide(b) => b.clone(),
        }
    }
    fn add(self, other: &LinVal) -> LinVal {
        if let (LinVal::Narrow(a), LinVal::Narrow(b)) = (&self, other)
            && let Some(sum) = a.checked_add(b)
        {
            return LinVal::Narrow(sum);
        }
        LinVal::Wide(self.to_big() + other.to_big())
    }
    fn sub(self, other: &LinVal) -> LinVal {
        if let (LinVal::Narrow(a), LinVal::Narrow(b)) = (&self, other)
            && let Some(d) = a.checked_sub(b)
        {
            return LinVal::Narrow(d);
        }
        LinVal::Wide(self.to_big() - other.to_big())
    }
    fn neg(self) -> LinVal {
        match self {
            // `-i64::MIN` is the one overflow negation (the
            // numerator negation of an already-reduced ratio keeps
            // it reduced; `combine_eager`'s Neg arm is the same
            // reasoning).
            LinVal::Narrow(r) => match r.numer().checked_neg() {
                Some(numer) => LinVal::Narrow(num_rational::Rational64::new_raw(numer, *r.denom())),
                None => LinVal::Wide(-self.to_big()),
            },
            LinVal::Wide(b) => LinVal::Wide(-b),
        }
    }
    fn mul(self, other: &LinVal) -> LinVal {
        if let (LinVal::Narrow(a), LinVal::Narrow(b)) = (&self, other)
            && let Some(p) = a.checked_mul(b)
        {
            return LinVal::Narrow(p);
        }
        LinVal::Wide(self.to_big() * other.to_big())
    }
}

impl PartialEq for LinVal {
    /// Exact comparison – a narrow/wide pair compares through the
    /// big view (width differences must never decide equality).
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (LinVal::Narrow(a), LinVal::Narrow(b)) => a == b,
            _ => self.to_big() == other.to_big(),
        }
    }
}

fn eval_linear(
    term: TermId,
    arith: &nixie_theories::arithmetic::ArithSolver,
    manager: &TermManager,
    depth: u32,
) -> Option<LinVal> {
    nixie_core::stack_guard!(None);
    if depth > 64 {
        return None;
    }
    let node = manager.get(term)?;
    match &node.kind {
        TermKind::IntConst(n) => match n.to_i64() {
            Some(i) => Some(LinVal::from_narrow(num_rational::Rational64::from_integer(
                i,
            ))),
            // A `BigInt` constant that leaves `i64` is still an
            // exact value (the wide-constant class this arc maps).
            None => Some(LinVal::Wide(num_rational::BigRational::from(
                num_bigint::BigInt::clone(n),
            ))),
        },
        TermKind::RealConst(r) => Some(LinVal::from_narrow(*r)),
        // `arith.value` reads the (exact-aware) tableau value;
        // beyond-width witnesses come back absent here, which the
        // caller treats as "cannot pair" – fail-open, never a
        // fabricated candidate.
        TermKind::Var(_) => arith.value(term).map(LinVal::from_narrow),
        TermKind::Add(args) => {
            let mut acc = LinVal::from_narrow(num_rational::Rational64::from_integer(0));
            for &a in args {
                acc = acc.add(&eval_linear(a, arith, manager, depth + 1)?);
            }
            Some(acc)
        }
        TermKind::Sub(a, b) => Some(
            eval_linear(*a, arith, manager, depth + 1)?.sub(&eval_linear(
                *b,
                arith,
                manager,
                depth + 1,
            )?),
        ),
        TermKind::Neg(a) => Some(eval_linear(*a, arith, manager, depth + 1)?.neg()),
        TermKind::Mul(args) => {
            let mut acc = LinVal::from_narrow(num_rational::Rational64::from_integer(1));
            for &a in args {
                acc = acc.mul(&eval_linear(a, arith, manager, depth + 1)?);
            }
            Some(acc)
        }
        _ => None,
    }
}

/// Checked `Rational64` with exact `BigRational` fallback policy for
/// [`combine_eager`].
struct EvalValNumeric;

impl EvalValNumeric {
    fn number_big(v: num_rational::BigRational) -> EvalVal {
        EvalVal::NumBig(Box::new(v))
    }

    fn int_div_mod(&self, a: &EvalVal, b: &EvalVal, op: IntDivOp) -> Result<EvalVal, EvalOutcome> {
        let (Some(x), Some(y)) = (a.to_big(), b.to_big()) else {
            return Err(EvalOutcome::UNDETERMINED);
        };
        if !x.is_integer() || !y.is_integer() {
            return Err(EvalOutcome::UNDETERMINED);
        }
        let value =
            eval_int_div_euclid(op, x.numer(), y.numer()).ok_or(EvalOutcome::UNDETERMINED)?;
        Ok(Self::number_big(num_rational::BigRational::from(value)))
    }
}

impl NumericPolicy for EvalValNumeric {
    type Num = EvalVal;
    type Error = EvalOutcome;

    fn zero(&self, _real_domain: bool) -> EvalVal {
        EvalVal::Num(Rational64::from_integer(0))
    }

    fn one(&self, _real_domain: bool) -> EvalVal {
        EvalVal::Num(Rational64::from_integer(1))
    }

    fn neg(&self, a: &EvalVal, _real_domain: bool) -> Result<EvalVal, EvalOutcome> {
        match a {
            EvalVal::Num(n) => match n.numer().checked_neg() {
                Some(numer) => Ok(EvalVal::Num(Rational64::new_raw(numer, *n.denom()))),
                None => {
                    let b = num_rational::BigRational::new(
                        num_bigint::BigInt::from(*n.numer()),
                        num_bigint::BigInt::from(*n.denom()),
                    );
                    Ok(Self::number_big(-b))
                }
            },
            EvalVal::NumBig(n) => Ok(Self::number_big(-(**n).clone())),
            _ => Err(EvalOutcome::UNDETERMINED),
        }
    }

    fn add(&self, a: &EvalVal, b: &EvalVal, _real_domain: bool) -> Result<EvalVal, EvalOutcome> {
        match (a, b) {
            (EvalVal::Num(x), EvalVal::Num(y)) => match x.checked_add(y) {
                Some(s) => Ok(EvalVal::Num(s)),
                None => a
                    .to_big()
                    .zip(b.to_big())
                    .map(|(x, y)| Self::number_big(x + y))
                    .ok_or(EvalOutcome::Unrepresentable),
            },
            _ => a
                .to_big()
                .zip(b.to_big())
                .map(|(x, y)| Self::number_big(x + y))
                .ok_or(EvalOutcome::UNDETERMINED),
        }
    }

    fn sub(&self, a: &EvalVal, b: &EvalVal, _real_domain: bool) -> Result<EvalVal, EvalOutcome> {
        match (a, b) {
            (EvalVal::Num(x), EvalVal::Num(y)) => match x.checked_sub(y) {
                Some(d) => Ok(EvalVal::Num(d)),
                None => a
                    .to_big()
                    .zip(b.to_big())
                    .map(|(x, y)| Self::number_big(x - y))
                    .ok_or(EvalOutcome::Unrepresentable),
            },
            _ => a
                .to_big()
                .zip(b.to_big())
                .map(|(x, y)| Self::number_big(x - y))
                .ok_or(EvalOutcome::UNDETERMINED),
        }
    }

    fn mul(&self, a: &EvalVal, b: &EvalVal, _real_domain: bool) -> Result<EvalVal, EvalOutcome> {
        match (a, b) {
            (EvalVal::Num(x), EvalVal::Num(y)) => match x.checked_mul(y) {
                Some(p) => Ok(EvalVal::Num(p)),
                None => a
                    .to_big()
                    .zip(b.to_big())
                    .map(|(x, y)| Self::number_big(x * y))
                    .ok_or(EvalOutcome::Unrepresentable),
            },
            _ => a
                .to_big()
                .zip(b.to_big())
                .map(|(x, y)| Self::number_big(x * y))
                .ok_or(EvalOutcome::UNDETERMINED),
        }
    }

    fn div_euclid(&self, a: &EvalVal, b: &EvalVal) -> Result<EvalVal, EvalOutcome> {
        self.int_div_mod(a, b, IntDivOp::Div)
    }

    fn mod_euclid(&self, a: &EvalVal, b: &EvalVal) -> Result<EvalVal, EvalOutcome> {
        self.int_div_mod(a, b, IntDivOp::Mod)
    }

    fn div_real(&self, a: &EvalVal, b: &EvalVal) -> Result<EvalVal, EvalOutcome> {
        match (a.to_big(), b.to_big()) {
            (Some(x), Some(y)) if !y.is_zero() => Ok(Self::number_big(x / y)),
            _ => Err(EvalOutcome::UNDETERMINED),
        }
    }

    fn arity_error(&self, _op: ArithOp, _got: usize) -> EvalOutcome {
        EvalOutcome::UNDETERMINED
    }
}

#[cfg(test)]
fn combine_int_div_mod(a: &EvalVal, b: &EvalVal, want_mod: bool) -> EvalOutcome {
    let op = if want_mod {
        ArithOp::Mod
    } else {
        ArithOp::Div { int_sorted: true }
    };
    match eval_arith(&EvalValNumeric, op, &[a.clone(), b.clone()], false) {
        Ok(v) => EvalOutcome::Value(v),
        Err(e) => e,
    }
}

/// Compare two [`EvalVal`] numeric operands using [`eval_cmp`].
fn combine_cmp(a: &EvalVal, b: &EvalVal, op: CmpOp, strict_equal: Option<bool>) -> EvalOutcome {
    let ord = match (a, b) {
        (EvalVal::Num(x), EvalVal::Num(y)) => Some(x.cmp(y)),
        _ => a.to_big().zip(b.to_big()).map(|(x, y)| x.cmp(&y)),
    };
    ord.and_then(|o| eval_cmp(op, o, strict_equal))
        .map_or(EvalOutcome::UNDETERMINED, EvalOutcome::boolean)
}

/// `certify_live_read`: whether this conjunct's evaluation has read the live
/// tableau (see the module note on `Solver::certify_live_read`); it decides
/// the `CmpStrictCertify` equality case.
fn combine_eager(kind: EagerKind, values: &[EvalVal], certify_live_read: bool) -> EvalOutcome {
    let arith = |op: ArithOp| -> EvalOutcome {
        match eval_arith(&EvalValNumeric, op, values, false) {
            Ok(v) => EvalOutcome::Value(v),
            Err(e) => e,
        }
    };
    match (kind, values) {
        (EagerKind::ModelValue(sort), [value]) => sort.validate(value),
        (EagerKind::ExactStrict { less }, [a, b]) => {
            combine_cmp(a, b, if less { CmpOp::Lt } else { CmpOp::Gt }, Some(false))
        }
        (EagerKind::RealDiv, [_, _]) => arith(ArithOp::Div { int_sorted: false }),
        (EagerKind::Not, [EvalVal::Bool(b)]) => {
            eval_bool_op(BoolOp::Not, &[*b]).map_or(EvalOutcome::UNDETERMINED, EvalOutcome::boolean)
        }
        (EagerKind::Eq, [a, b]) => combine_eq(a.clone(), b.clone()),
        (EagerKind::EqCertify, [a, b]) => combine_eq_certify(a, b),
        (EagerKind::Sub, [_, _]) => arith(ArithOp::Sub),
        (EagerKind::Neg, [_]) => arith(ArithOp::Neg),
        (EagerKind::CmpStrictCertify { less }, [x, y]) => combine_cmp(
            x,
            y,
            if less { CmpOp::Lt } else { CmpOp::Gt },
            if certify_live_read { None } else { Some(false) },
        ),
        (EagerKind::CmpStrict { less }, [x, y]) => {
            combine_cmp(x, y, if less { CmpOp::Lt } else { CmpOp::Gt }, None)
        }
        (EagerKind::CmpWeak { less }, [x, y]) => {
            combine_cmp(x, y, if less { CmpOp::Le } else { CmpOp::Ge }, Some(false))
        }
        (EagerKind::IntDiv, [_, _]) => arith(ArithOp::Div { int_sorted: true }),
        (EagerKind::IntMod, [_, _]) => arith(ArithOp::Mod),
        // ======== bit-vectors ========
        (EagerKind::BvNot, [EvalVal::Bv { value, width }]) => {
            model_eval_bv::complement(value, *width)
        }
        (
            EagerKind::BvBinary(op),
            [
                EvalVal::Bv {
                    value: left,
                    width: left_width,
                },
                EvalVal::Bv {
                    value: right,
                    width: right_width,
                },
            ],
        ) => model_eval_bv::binary(op, left, *left_width, right, *right_width),
        (EagerKind::BvExtract { high, low }, [EvalVal::Bv { value, width }]) => {
            model_eval_bv::extract(high, low, value, *width)
        }
        (
            EagerKind::BvCompare(op),
            [
                EvalVal::Bv {
                    value: left,
                    width: left_width,
                },
                EvalVal::Bv {
                    value: right,
                    width: right_width,
                },
            ],
        ) => model_eval_bv::compare(op, left, *left_width, right, *right_width),
        // Ill-typed operands (a Bool where a number was wanted, or the other
        // way round).  The gate has nothing to say about such a term.
        _ => EvalOutcome::UNDETERMINED,
    }
}

/// Combine the operand values of `=`.
///
/// Booleans come straight from the SAT assignment and are reliable in both
/// directions.  Numeric equality is trustworthy only in the NEGATIVE direction:
/// distinct arithmetic values genuinely falsify the equality, but a *collision*
/// is not evidence – the LP model can assign two variables the same value even
/// when they were never asserted equal.  Reporting a collision as
/// `Undetermined` also keeps a negated equality (`distinct` / `not (= ..)`)
/// inconclusive there instead of a false violation.
/// Combine `=` under the CERTIFICATE (see [`EagerKind::EqCertify`]): the
/// equality is fully decidable both ways between EXACT reads – a collision
/// holds under the assignment (positive verification), distinct values
/// falsify it (the candidate is refused).  Big/narrow mixes compare exactly.
/// Booleans decide as ever.
fn combine_eq_certify(a: &EvalVal, b: &EvalVal) -> EvalOutcome {
    match (a, b) {
        (EvalVal::Bool(x), EvalVal::Bool(y)) => EvalOutcome::boolean(x == y),
        (
            EvalVal::Bv {
                value: x,
                width: wx,
            },
            EvalVal::Bv {
                value: y,
                width: wy,
            },
        ) => model_eval_bv::equal(x, *wx, y, *wy),
        _ => match (a.to_big(), b.to_big()) {
            (Some(x), Some(y)) => EvalOutcome::boolean(x == y),
            _ => EvalOutcome::UNDETERMINED,
        },
    }
}

fn combine_eq(a: EvalVal, b: EvalVal) -> EvalOutcome {
    match (a, b) {
        (EvalVal::Bool(x), EvalVal::Bool(y)) => EvalOutcome::boolean(x == y),
        (
            EvalVal::Bv {
                value: x,
                width: wx,
            },
            EvalVal::Bv {
                value: y,
                width: wy,
            },
        ) => model_eval_bv::equal(&x, wx, &y, wy),
        (EvalVal::Num(x), EvalVal::Num(y)) => {
            if x == y {
                EvalOutcome::UNDETERMINED
            } else {
                EvalOutcome::boolean(false)
            }
        }
        _ => EvalOutcome::UNDETERMINED,
    }
}

/// Evaluate a STRICT comparison (`less` selects `<` over `>`).
///
/// STRICT comparisons are softened AT THE BOUNDARY: the arithmetic solver
/// represents `x > c` internally with a delta above `c` but `value()` reports
/// the boundary `c` itself, so a model value equal to the bound cannot
/// distinguish `x > c` (satisfiable) from a real violation.  Reporting
/// `Undetermined` there keeps the gate from falsely refuting a genuine
/// strict-inequality model; away from the boundary the comparison is concrete
/// and trustworthy.  Non-strict `<=` / `>=` have no such ambiguity.
/// Narrow an exact rational into the fixed-width form when it fits (the
/// `i64::MIN` numerator is not narrow: its negation does not fit, and the
/// evaluator's consumers negate).
fn narrow_big_rational(r: &num_rational::BigRational) -> Option<Rational64> {
    use num_traits::ToPrimitive as _;
    let (n, d) = (r.numer().to_i64()?, r.denom().to_i64()?);
    if n == i64::MIN {
        return None;
    }
    Some(Rational64::new(n, d))
}

impl Solver {
    // used by the repair hook when the collision half lands with a clause emitter

    pub(super) fn model_refutes_assertions(&self, manager: &TermManager) -> bool {
        !matches!(self.model_refutation_kind(manager), ModelRefutation::No)
    }

    /// The classified form of [`Self::model_refutes_assertions`], for the
    /// model-blocking verdict rule: a `Genuine` refutation is one whose
    /// evaluation produced a concrete `false` from ASSIGNED model values
    /// (the settled-atom arm reads the SAT core's committed polarity, the
    /// value arm reads only terms the model pins – `Undetermined` fails
    /// open), so the projection of the blocked assignment onto term
    /// variables covers every variable the refutation depended on, and
    /// every assignment the block excludes provably violates the
    /// assertions.  An `Unrepresentable` outcome (the evaluator's own
    /// fixed-width limit – e.g. arithmetic past `i64` in a comparison the
    /// model would have to check) is NOT a genuine refutation: the blocked
    /// candidate may have been perfectly fine, and a clause added for it
    /// is a search restriction, never a consequence – an `Unsat` over
    /// such blocks stays `Unknown` (upstream #40's rule, now scoped to
    /// exactly the unsound half).
    pub(super) fn model_refutation_kind(&self, manager: &TermManager) -> ModelRefutation {
        let Some(model) = self.outcome.model.as_ref() else {
            return ModelRefutation::No;
        };
        // One memo for the whole pass (the model is fixed within it):
        // assertions share meganode subterms, and per-assertion memos
        // re-evaluated the shared prefixes once per assertion (the hdp
        // class spent 25 % of a run in exactly that).
        let mut pass_memo: FxHashMap<(TermId, u32), EvalOutcome> = FxHashMap::default();
        for &assertion in &self.asserted.assertions {
            // An assertion that is (or unfolds at its top level to) a
            // conjunction is checked conjunct by conjunct, and a conjunct
            // that is an `Eq`/`Not(Eq)` ATOM is decided by the SAT core's
            // committed polarity, not by re-deriving both sides from the
            // model.  The re-derivation is a category error for interface
            // atoms: a purification definition `(= (f x) $p)` commits
            // `f(x)`'s value to the EUF/model side and `$p`'s to the
            // arithmetic side, and reading the two artifacts back and
            // comparing them reports the very artifact mismatch the
            // definition exists to paper over – the gate then refuted
            // perfectly good candidates in a loop (found while landing the
            // A1 trichotomy, whose trajectory change made every candidate
            // of the `sum(k) = 6` refinement loop hit it, starving the
            // loop to `unknown`).  The core's committed polarity for a
            // FORCED conjunct is the fact; a contradicting commitment is
            // still a refutation (a core/trail inconsistency the gate
            // exists to catch), and every other conjunct shape keeps its
            // value-based evaluation.
            match self.eval_assertion_settled(assertion, model, manager, &mut pass_memo) {
                EvalOutcome::Value(EvalVal::Bool(false)) => {
                    return ModelRefutation::Genuine;
                }
                EvalOutcome::Unrepresentable => {
                    return ModelRefutation::Unrepresentable;
                }
                _ => {}
            }
        }
        // Congruence-gap half: two applications of one function whose
        // ARGUMENTS carry equal model values but whose own model values
        // diverge cannot coexist in a real interpretation – a function has
        // one value per argument tuple.  The search's EUF merges only
        // follow COMMITTED equalities, so arguments that collide only at
        // model level (never a decided atom) leave the applications
        // unmerged, each purifying to its own arithmetic variable, and the
        // tableau free-rides the difference (`wisas/xs_22_42`: the chain
        // binds `s_count(4) = 1` while `a16`'s `s_count(fmt1-2-fmt0)` –
        // the same function point at `fmt1 = 6, fmt0 = 0` – reads 11).
        // Refuting such a model and blocking its projection is the same
        // pete-gate treatment the arrangement regressions converged under.
        if self.refuted_negated_equality(manager).is_some() {
            // The congruence-gap half is a GENUINE violation (a function
            // cannot take two values at one argument tuple), and its
            // argument values were read from assigned model entries.
            return ModelRefutation::Genuine;
        }
        ModelRefutation::No
    }

    /// Check whether the current candidate model refutes any term in `terms`
    /// (used by [`Self::check_assuming_with_core`] to verify temporary
    /// assumption terms that are not in `self.asserted.assertions`).
    pub(super) fn model_refutes_terms(
        &self,
        terms: &[TermId],
        manager: &TermManager,
    ) -> ModelRefutation {
        let Some(model) = self.outcome.model.as_ref() else {
            return ModelRefutation::No;
        };
        let mut pass_memo: FxHashMap<(TermId, u32), EvalOutcome> = FxHashMap::default();
        for &term in terms {
            match self.eval_assertion_settled(term, model, manager, &mut pass_memo) {
                EvalOutcome::Value(EvalVal::Bool(false)) => {
                    return ModelRefutation::Genuine;
                }
                EvalOutcome::Unrepresentable => {
                    return ModelRefutation::Unrepresentable;
                }
                _ => {}
            }
        }
        ModelRefutation::No
    }

    /// **Certificate** gate: every assertion evaluates to `true` under the
    /// current model, concretely.
    ///
    /// This is the dispatch's Sat contract, and it differs from
    /// [`Self::model_refutes_assertions`] in exactly the direction the
    /// ring-elimination false-`sat` exposed: the refutation gate **fails
    /// open** on `Undetermined` (an assertion it cannot evaluate passes),
    /// which is correct for the general path's best-effort model blocking
    /// but violated the repo's own rule – "a model you cannot concretely
    /// verify yields `Unknown`, never `Sat`" – wherever the gate was the
    /// *sole* decider.  In the measured chain, the preprocessor's
    /// self-referential elimination definition left the eliminated
    /// variable unreconstructible, every assertion evaluated
    /// `Undetermined` under the incomplete model, the fail-open gate
    /// passed them all, and a formula z3 proves `unsat` was answered
    /// `sat` with a model violating its own assertions (reproduced with
    /// `NIXIE_GATE_TRACE` in the stage-4 study).  A certificate, not a
    /// veto: `false` here means "cannot honestly report `Sat` from this
    /// model", and the dispatch declines to the general path.
    pub(super) fn model_certifies_assertions(&self, manager: &TermManager) -> bool {
        matches!(self.model_certificate_status(manager), CertStatus::Pass)
    }

    /// The certificate's TRI-STATE: [`CertStatus::Pass`] (every assertion
    /// verified true under the published model), [`CertStatus::Refuted`]
    /// (some assertion concretely FALSE – the candidate violates its own
    /// assertions; the J5 gate may block-and-retry it),
    /// [`CertStatus::Undecided`] (a conjunct the evaluator cannot decide –
    /// the honest decline, never blocked).
    pub(super) fn model_certificate_status(&self, manager: &TermManager) -> CertStatus {
        let Some(model) = self.outcome.model.as_ref() else {
            return CertStatus::Undecided;
        };
        // CERTIFICATE mode: an exact `=` collision verifies (see
        // [`EagerKind::EqCertify`]) and the strict-bound deltas are
        // CONCRETIZED through a single δ₀ instantiation
        // ([`Solver::certify_delta0`] – the dive leaf's trick, item 90,
        // applied to the certificate's reads).  Both restored before
        // returning: evaluation-local by contract.
        let saved = self.certify.eq_collision_verifies.get();
        let saved_d0 = self.certify.certify_delta0.borrow().clone();
        self.certify.eq_collision_verifies.set(true);
        *self.certify.certify_delta0.borrow_mut() = self.arith.delta_instantiation_exact();
        // Value-only derivation, sharing the refutation gate's `And`-spine
        // flattening but *never* the SAT core's committed polarity: that
        // shortcut trusts the core's atom decisions, and a certificate
        // that trusts the thing it is supposed to double-check is no
        // certificate (it is exactly how a holed model still passed in
        // the general path's variant of this gate).
        let mut conjuncts: Vec<TermId> = Vec::new();
        // NOTE: unlike the refutation pass (`model_refutation_kind`), this
        // certificate path does NOT thread a pass-level eval memo: its
        // conjuncts reset `certify_live_read` per conjunct, and a memo
        // shared across that reset could let one conjunct's live-read
        // provenance leak into (or be hidden from) another's shared
        // subterm – see the 2026-11-19 study addendum.  Each conjunct
        // evaluates with its own per-walk memo.
        for &assertion in &self.asserted.assertions {
            conjuncts.clear();
            conjuncts.extend(manager.flatten_connective_args(assertion, true));
            for &conj in &conjuncts {
                self.certify.certify_live_read.set(false);
                match self.eval_in_model_outcome(conj, model, manager, 0) {
                    EvalOutcome::Value(EvalVal::Bool(true)) => {}
                    other => {
                        self.certify.eq_collision_verifies.set(saved);
                        *self.certify.certify_delta0.borrow_mut() = saved_d0;
                        return match other {
                            EvalOutcome::Value(EvalVal::Bool(false)) => CertStatus::Refuted,
                            _ => CertStatus::Undecided,
                        };
                    }
                }
            }
        }
        self.certify.eq_collision_verifies.set(saved);
        *self.certify.certify_delta0.borrow_mut() = saved_d0;
        CertStatus::Pass
    }

    /// Whether the current candidate gives two same-function applications
    /// equal-valued arguments but divergent results.  A term's value is
    /// arithmetic's, else a linear walk over an expression that was never
    /// asserted (the numarg abstraction means most arguments arrive as
    /// `__nixie_numarg_N` proxy vars, whose defining equalities give them
    /// values), else the built model's ([`Self::candidate_value`]); two
    /// argument nodes the congruence closure already merged are co-located
    /// whatever the values make of them.  A numeric argument nothing values
    /// yet is completed when the model is printed (a free constant from the
    /// sort default, an application from its table), so it may land on its
    /// counterpart: such a pair is co-located unless something values the
    /// two apart.  An argument of another sort is not: it reads by its
    /// class, and the repair does not converge on arrays.
    ///
    /// The results diverge when arithmetic values both and differs.  An
    /// application that occurs only under `distinct` never enters the
    /// tableau, and the model builder is then free to value it apart from
    /// its argument-equal twin – the printed function table gets one key
    /// twice and refuses the model.  So where arithmetic values at most
    /// one of the two, they diverge when an asserted disequality has a foot
    /// in each class (`are_proven_disequal`), or joins the free one's class
    /// to a term valued like the pinned one: the tie between the pinned
    /// twin and that term is then arithmetic's (an `ite` definition, a
    /// tableau equation), not a merge the closure knows.  The split is the
    /// first argument pair still open (not one term, not merged): a pair
    /// the closure already decided cannot be decided again.
    fn congruence_gap_splits(&self, manager: &mut TermManager) -> Vec<(TermId, TermId)> {
        const MAX_PAIRS: usize = 4096;

        let apps = self.euf.app_nodes();
        if apps.len() < 2 {
            return Vec::new();
        }
        let mut by_func: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &a in &apps {
            if let Some(f) = self.euf.node_func(a) {
                by_func.entry(f).or_default().push(a);
            }
        }
        let diseqs: Vec<(u32, u32, Option<LinVal>, Option<LinVal>)> = self
            .euf
            .live_diseq_pairs()
            .into_iter()
            .filter_map(|(u, v)| {
                Some((
                    self.euf.term_to_node(u)?,
                    self.euf.term_to_node(v)?,
                    self.candidate_value(u, manager),
                    self.candidate_value(v, manager),
                ))
            })
            .collect();
        let mut probed = 0usize;
        let mut splits: Vec<(TermId, TermId)> = Vec::new();
        'outer: for group in by_func.values() {
            for i in 0..group.len() {
                for j in (i + 1)..group.len() {
                    if probed >= MAX_PAIRS {
                        break 'outer;
                    }
                    probed += 1;
                    let (a, b) = (group[i], group[j]);
                    if self.euf.are_equal_immutable(a, b) {
                        continue;
                    }
                    let (Some(ka), Some(kb)) = (self.euf.node_args(a), self.euf.node_args(b))
                    else {
                        continue;
                    };
                    if ka.len() != kb.len() || ka.is_empty() {
                        continue;
                    }
                    let (Some(ta), Some(tb)) = (self.euf.node_term(a), self.euf.node_term(b))
                    else {
                        continue;
                    };
                    let mut apart = false;
                    let mut open: Option<(TermId, TermId)> = None;
                    for (&x, &y) in ka.iter().zip(kb.iter()) {
                        let (Some(tx), Some(ty)) = (self.euf.node_term(x), self.euf.node_term(y))
                        else {
                            apart = true;
                            break;
                        };
                        if tx == ty || self.euf.are_equal_immutable(x, y) {
                            continue;
                        }
                        if open.is_none() {
                            open = Some((tx, ty));
                        }
                        // Valued apart: not this pair.  Valued alike: on to
                        // the next.  Unvalued on a side and numeric: the
                        // printed completion may land it on its counterpart,
                        // so the pair stands as possibly co-located.  Of
                        // another sort: no completion could (an array or an
                        // uninterpreted value reads by its class), and the
                        // repair does not converge on arrays – as
                        // `negated_equality_collisions` records – so the
                        // pair is left as it was.
                        let both_numeric = [tx, ty].iter().all(|&t| {
                            manager.get(t).is_some_and(|node| {
                                node.sort == manager.sorts.int_sort
                                    || node.sort == manager.sorts.real_sort
                            })
                        });
                        match (
                            self.candidate_value(tx, manager),
                            self.candidate_value(ty, manager),
                        ) {
                            (Some(vx), Some(vy)) if vx != vy => {
                                apart = true;
                                break;
                            }
                            (Some(_), Some(_)) => {}
                            _ if both_numeric => {}
                            _ => {
                                apart = true;
                                break;
                            }
                        }
                    }
                    if apart {
                        continue;
                    }
                    // Equal-valued arguments with divergent application
                    // values: the pair must be DECIDED (a merge forces the
                    // congruence conflict; a separation changes the argument
                    // model) – blocking the projection cannot invent either.
                    let divergent = match (
                        self.candidate_value(ta, manager),
                        self.candidate_value(tb, manager),
                    ) {
                        (Some(va), Some(vb)) => va != vb,
                        (va, vb) => {
                            let (free, pinned) = if va.is_none() { (a, vb) } else { (b, va) };
                            self.euf.are_proven_disequal(a, b)
                                || pinned.is_some_and(|pinned| {
                                    diseqs.iter().any(|&(u, v, ref vu, ref vv)| {
                                        (self.euf.are_equal_immutable(u, free)
                                            && vv.as_ref() == Some(&pinned))
                                            || (self.euf.are_equal_immutable(v, free)
                                                && vu.as_ref() == Some(&pinned))
                                    })
                                })
                        }
                    };
                    if divergent && let Some((tx0, ty0)) = open {
                        splits.push((tx0, ty0));
                    }
                }
            }
        }
        splits
    }

    /// A term's value in the candidate: arithmetic's, else a linear walk
    /// over an expression that was never asserted, else the value the built
    /// model reads for it, defaults included, a Boolean as `1` or `0`.  The last is what the printed
    /// check will see: an application or a free constant the builder
    /// completed with a default co-locates with whatever that default meets,
    /// and the gap between that reading and arithmetic's is the one to
    /// repair.  The repair runs after `build_model`, so the candidate is in
    /// hand.
    fn candidate_value(&self, term: TermId, manager: &mut TermManager) -> Option<LinVal> {
        if let Some(value) = self.arith.value(term) {
            return Some(LinVal::from_narrow(value));
        }
        if let Some(value) = eval_linear(term, &self.arith, manager, 0) {
            return Some(value);
        }
        let model = self.outcome.model.as_ref()?;
        let value = self.model_value_in(term, model, manager)?;
        // A Boolean reads as its truth value: two co-located applications
        // committed to opposite truth values collide as surely as two
        // numbers that differ.
        match manager.get(value).map(|node| &node.kind) {
            Some(TermKind::True) => Some(LinVal::from_narrow(
                num_rational::Rational64::from_integer(1),
            )),
            Some(TermKind::False) => Some(LinVal::from_narrow(
                num_rational::Rational64::from_integer(0),
            )),
            _ => eval_linear(value, &self.arith, manager, 0),
        }
    }

    /// Lazy congruence-gap repair: assert the colliding argument pair as a
    /// care-split atom (the core must decide it either way – a `true`
    /// commitment merges the applications in congruence closure and
    /// conflicts the divergent values downstream; a `false` commitment
    /// separates the arguments in the tableau) and report `true` so the
    /// caller re-solves.  Blocking the projection instead starved: the
    /// block cannot invent the argument separation (`x+y<=2 ∧ f(x)≠f(y)`
    /// refuted every candidate until its budget died, state-hygiene audit
    /// case 78).
    pub(super) fn repair_congruence_gap(&mut self, manager: &mut TermManager) -> bool {
        const MAX_GAP_REPAIR_ROUNDS: u32 = 4;
        if self.certify.congruence_gap_repair_rounds >= MAX_GAP_REPAIR_ROUNDS {
            return false;
        }
        let splits = self.congruence_gap_splits(manager);
        if splits.is_empty() {
            return false;
        }
        let mut added = false;
        for (a, b) in splits {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.distinct.care_split_pairs.insert(pair) {
                continue;
            }
            let eq_term = manager.mk_eq(pair.0, pair.1);
            let eq_lit = self.encode(eq_term, manager);
            // No merge bias: the separating branch carries the valid model
            // on satisfiable goals; the core's own heuristics pick.
            let _ = eq_lit;
            // The pair's trichotomy must also exist: a committed-false
            // split atom otherwise never reaches the arithmetic solver as
            // a strict bound (the negative-Eq processing tells EUF and BV,
            // not arith), the tableau keeps the two sides' values equal,
            // and the collision half blocks every candidate until its
            // budget dies – the exact starvation that failed the audit.
            self.emit_collision_trichotomy(pair.0, pair.1, manager);
            self.scopes
                .trail
                .push(super::trail::TrailOp::CareSplitAdded {
                    a: pair.0,
                    b: pair.1,
                });
            added = true;
        }
        if added {
            self.certify.congruence_gap_repair_rounds += 1;
        }
        added
    }

    /// Evaluate one assertion for the gate, with every top-level conjunct
    /// that is a settled `Eq`/`Not(Eq)` atom (SAT polarity committed, and
    /// consistent with the assertion's sense) replaced by its committed
    /// truth value instead of re-derived from the model artifacts.  A
    /// single non-conjunction assertion goes through the same treatment at
    /// depth 0 (it may itself be an `Eq` atom).  See
    /// [`Self::model_refutes_assertions`] for why the committed polarity is
    /// the authority for these atoms.
    fn eval_assertion_settled(
        &self,
        assertion: TermId,
        model: &Model,
        manager: &TermManager,
        pass_memo: &mut FxHashMap<(TermId, u32), EvalOutcome>,
    ) -> EvalOutcome {
        let conjuncts = manager.flatten_connective_args(assertion, true);
        // Short-circuit free: evaluate conjuncts that need evaluation
        // individually – the `And`'s result is the conjunction of the
        // outcomes, and an already-`true` settled atom contributes `true`.
        let mut saw_false = false;
        let mut saw_unrepresentable = false;
        let mut any_evaluated = false;
        for conj in conjuncts {
            let (eq_atom, negated) = match manager.get(conj).map(|t| &t.kind) {
                Some(TermKind::Eq(..)) => (conj, false),
                Some(TermKind::Not(inner))
                    if manager
                        .get(*inner)
                        .is_some_and(|t| matches!(t.kind, TermKind::Eq(..))) =>
                {
                    (*inner, true)
                }
                _ => {
                    any_evaluated = true;
                    match self.eval_in_model_outcome_memo(conj, model, manager, 0, pass_memo) {
                        EvalOutcome::Value(EvalVal::Bool(false)) => saw_false = true,
                        EvalOutcome::Unrepresentable => saw_unrepresentable = true,
                        _ => {}
                    }
                    continue;
                }
            };
            let committed = self.atoms.term_to_var.get(&eq_atom).and_then(|&var| {
                match self.sat.model_value(var) {
                    nixie_sat::LBool::True => Some(true),
                    nixie_sat::LBool::False => Some(false),
                    _ => None,
                }
            });
            match committed {
                // Contradicts the asserted sense: the trail itself refutes.
                Some(p) if p == negated => return EvalOutcome::boolean(false),
                // Settled-true: contributes `true`, no re-derivation.
                Some(_) => {}
                // Uncommitted: evaluate from values after all (nothing was
                // committed either way; the artifacts are all we have).
                None => {
                    any_evaluated = true;
                    match self.eval_in_model_outcome_memo(conj, model, manager, 0, pass_memo) {
                        EvalOutcome::Value(EvalVal::Bool(false)) => saw_false = true,
                        EvalOutcome::Unrepresentable => saw_unrepresentable = true,
                        _ => {}
                    }
                }
            }
        }
        if saw_false {
            EvalOutcome::boolean(false)
        } else if saw_unrepresentable {
            EvalOutcome::Unrepresentable
        } else if any_evaluated {
            // Nothing definite went wrong; the assertion is not refuted by
            // this gate (the ordinary `Undetermined`s keep it unconcluded).
            EvalOutcome::UNDETERMINED
        } else {
            // Every conjunct settled-true by commitment.
            EvalOutcome::boolean(true)
        }
    }

    /// The half of the gate [`combine_eq`] structurally cannot see: a numeric
    /// equality atom the SAT core assigned **false** whose two sides the
    /// arithmetic model gives the **same** value.
    ///
    /// # Why `combine_eq` cannot do this itself
    ///
    /// [`combine_eq`] answers `Undetermined` – deliberately, and it must keep
    /// doing so – when two numeric operands are equal.  Its input is a pair of
    /// *values* and nothing else, and a *collision* in the LP model is not by
    /// itself evidence of anything: the tableau enforces a disequality by case
    /// splitting, not by pinning distinct witnesses, so two variables that were
    /// never asserted equal routinely share a value in a perfectly good model.
    /// Returning `Bool(true)` there would turn every satisfiable `distinct`
    /// into a spurious `Unknown`.
    ///
    /// The missing information is not in the values – it is the **trail
    /// polarity**.  If the core committed `(= a b)` to *false* and the model it
    /// then produced makes `a` and `b` equal, the assignment and the model
    /// contradict each other outright.  That is a definite refutation, not a
    /// coincidence, and it is exactly the witness the false-`sat` family left
    /// behind: the disequality never reached the tableau, so the LP was free to
    /// collide the two sides while the Boolean level believed they differed.
    ///
    /// This gate has the trail (`sat.model_value`) even though `combine_eq`
    /// does not, so the check lives here and `combine_eq` is left untouched.
    ///
    /// # Conservatism
    ///
    /// Both sides must evaluate to a *definite* number.  A term the tableau
    /// does not constrain reads back `Undetermined` and is skipped – so a
    /// variable `build_model` merely defaulted can never trigger this.  Only
    /// atoms the core actually assigned `False` are considered; `LBool::Undef`
    /// and `True` are ignored.
    ///
    /// The collision half of the gate: the first pair
    /// [`Self::negated_equality_collisions`] finds.
    pub(super) fn refuted_negated_equality(
        &self,
        manager: &TermManager,
    ) -> Option<(TermId, TermId)> {
        self.negated_equality_collisions(manager).into_iter().next()
    }

    /// Every committed-false numeric equality whose two sides the candidate
    /// model reads at one value – the pairs the collision half of the gate
    /// stops at the first of.
    pub(super) fn negated_equality_collisions(
        &self,
        manager: &TermManager,
    ) -> Vec<(TermId, TermId)> {
        use super::types::Constraint;
        use nixie_sat::LBool;
        let mut out = Vec::new();

        // Array-bearing stacks are out of scope for the collision half: their
        // reads live in a value graph this fork re-derives incompletely (the
        // purification proxies of `select` results carry no `Select` node to
        // filter on), and the store-store congruence conflict – equal writes
        // at equal indices force equal chains – never propagates, so the
        // blocking loop cannot converge on store-commutativity shapes and
        // dies at its budget with an honest but avoidable `Unknown`.  Both
        // are the tracked next items (array value-graph re-derivation;
        // functional store equality).  Every array-free collision shape is
        // repaired and gated.
        if self.arrays.has_array_ops || !self.config.enable_collision_gate {
            return out;
        }

        let Some(model) = self.outcome.model.as_ref() else {
            return out;
        };
        for (&var, constraint) in &self.atoms.var_to_constraint {
            let Constraint::Eq(lhs, rhs) = *constraint else {
                continue;
            };
            if self.sat.model_value(var) != LBool::False {
                continue;
            }
            // Numeric operands only: a Bool/BV/EUF equality has its own
            // theory and no arithmetic value to compare.  ARRAY READS are
            // additionally excluded for now: their collision repair needs
            // the array value-graph re-derivation (reads must follow the
            // store chains' semantics), and on store-commutativity shapes
            // the blocking loop cannot converge either – the store-store
            // congruence conflict (equal writes at equal indices force equal
            // chains) never propagates, so the core re-proposes the same
            // vacuous candidate until the block budget dies.  Both are the
            // tracked next items; every other collision shape is repaired
            // (`separate_committed_disequalities`, the datatype hints and
            // selector re-derivation) and gated here.
            // `dt.size!` measures are RE-DERIVED from the reconstructed
            // values before this gate runs (`rederive_size_measures`), so
            // their sides are in scope: a committed-false size equality with
            // equal derived sizes is a genuine "the search must separate the
            // trees" signal the blocking loop can act on.
            // Scope: the collision half fires only on sides whose collisions
            // the model repairs demonstrably retire – plain numeric vars and
            // compound arithmetic.  Excluded, each for a root-caused reason
            // (see the study): array reads (`Select`) and their purification
            // proxies (array value-graph; store-store congruence now
            // propagates but the read-graph re-derivation is incomplete),
            // and `DtSelector` applications (the
            // datatype value-graph: enum-heavy goals produce thousands of
            // same-constructor selector pairs no value bump can retire).
            // `dt.size!` measures stay excluded even though they are now
            // re-derived from the reconstructed values: distinct trees can
            // GENUINELY have equal sizes (two leaves), the core commits
            // `size_a != size_b` as a free Boolean (no axiom forces it), and
            // on a structurally forced goal the blocking loop cannot
            // converge (dt_05: 38 block rounds, measured).  The derivation
            // still improves the model – real sizes in `(get-value)`
            // instead of tableau defaults.
            let side_ok = |t: TermId| {
                manager.get(t).is_some_and(|n| {
                    (n.sort == manager.sorts.int_sort || n.sort == manager.sorts.real_sort)
                        && !matches!(&n.kind, TermKind::Select(..) | TermKind::DtSelector { .. })
                        && (!matches!(&n.kind, TermKind::Var(v)
                            if nixie_core::reserved::is_reserved_tag(manager.resolve_str(*v), "dtsize"))
                            || self.dt.dt_derived_size_vars.contains(&t))
                })
            };
            if !side_ok(lhs) || !side_ok(rhs) {
                continue;
            }
            let (
                EvalOutcome::Value(EvalVal::Num(lhs_val)),
                EvalOutcome::Value(EvalVal::Num(rhs_val)),
            ) = (
                self.eval_in_model_outcome(lhs, model, manager, 0),
                self.eval_in_model_outcome(rhs, model, manager, 0),
            )
            else {
                continue;
            };
            if lhs_val == rhs_val {
                out.push((lhs, rhs));
            }
        }
        out
    }

    /// Keep the strict atoms of every pair [`Self::negated_equality_collisions`]
    /// names, and return how many variables the keeping was new to.
    ///
    /// The candidate read `x` and `y` at one value under a committed
    /// `x ≠ y`.  The plain search orders the pair in the same descent: the
    /// trichotomy `(= x y) ∨ x < y ∨ x > y` is unit once the equality is
    /// false, and a free decision takes a strict disjunct, which the tableau
    /// then honours.  Under relevancy the strict atoms were parked while the
    /// equality was unassigned and their deferral memoised for the epoch; the
    /// equality's assignment opened no new epoch, so they stayed parked, the
    /// model builder declined to move a side an assertion pins, and the gate
    /// refuted the candidate: forty distinct integers, then `x2 = x3`,
    /// blocked its way to `unknown` where the answer is `unsat`.  Kept, they
    /// are decided in the next search.  Returns `0` when nothing was new,
    /// and the caller then blocks the candidate as before.
    pub(super) fn keep_collided_disequalities_strict_atoms(
        &mut self,
        manager: &mut TermManager,
    ) -> usize {
        let pairs = self.negated_equality_collisions(manager);
        let mut kept = 0;
        for (a, b) in pairs {
            for strict in [manager.mk_lt(a, b), manager.mk_gt(a, b)] {
                if let Some(&var) = self.atoms.term_to_var.get(&strict)
                    && self.sat.keep_relevant(var)
                {
                    kept += 1;
                }
            }
        }
        kept
    }

    /// The value `model` determines for `term`, or `None` when it determines
    /// none.
    ///
    /// This is the *value-only* view of [`Self::eval_in_model_outcome`], for
    /// callers that act on a concrete value and treat every other answer alike
    /// – currently the array-axiom instantiator, which asks "does the candidate
    /// model already satisfy this axiom instance?" and re-asserts the instance
    /// whenever the answer is not a definite `true`.  Collapsing
    /// [`EvalOutcome::Unrepresentable`] into `None` is right for that caller:
    /// an axiom instance the evaluator could not fold is one it has not
    /// verified, so instantiating it again is the safe move.  The
    /// model-verification gate must *not* collapse the two and uses the outcome
    /// form directly.
    pub(super) fn eval_in_model(
        &self,
        term: TermId,
        model: &Model,
        manager: &TermManager,
        depth: u32,
    ) -> Option<EvalVal> {
        self.eval_in_model_outcome(term, model, manager, depth)
            .value_owned()
    }

    /// Evaluate `term` under `model`.
    ///
    /// Runs the explicit frame stack described in the module documentation: a
    /// single loop that alternates between asking the innermost pending
    /// operator for its next operand and handing finished operand outcomes back
    /// to it.  Native stack usage is constant in the nesting depth of `term`.
    ///
    /// `depth` is the nesting depth `term` itself sits at, charged against
    /// [`ENCODE_DEPTH_LIMIT`].  Now that the walk is iterative that limit is no
    /// longer a stack bound – it is a plain *work* bound, with the visible
    /// outcome [`EvalOutcome::Undetermined`] for anything past it, which is the
    /// same answer the recursive version gave and therefore leaves the gate's
    /// verdict on deep terms unchanged.
    ///
    /// IMPORTANT: `model.get` is consulted only for *leaf* / opaque terms (the
    /// `Var` and fallback arms of [`Self::open_in_model`]).  Operator terms
    /// (`and` / `or` / `=` / `+` / …) are ALWAYS recomputed structurally from
    /// their children – never read back from the model cache.  `build_model`
    /// records the SAT core's Boolean value for every atom and gate, and when
    /// that core commits an inconsistent trail those cached values are exactly
    /// what must not be trusted (e.g. an `or` gate cached `true` while both
    /// disjuncts are `false`).  Recomputing from leaves is what makes this gate
    /// sound.
    pub(super) fn eval_in_model_outcome(
        &self,
        term: TermId,
        model: &Model,
        manager: &TermManager,
        depth: u32,
    ) -> EvalOutcome {
        Self::eval_with_reader(
            term,
            depth,
            &self.certify.certify_live_read,
            |term, depth| self.open_in_model(term, model, manager, depth),
        )
    }

    /// The pass-threaded form of [`Self::eval_in_model_outcome`]: one memo
    /// shared across every term of a whole evaluation pass (the model is
    /// fixed within a pass), so assertions sharing meganode subterms stop
    /// re-evaluating the shared prefixes per assertion (hdp-class
    /// profiles: the refutation pass alone was 25 % of the run, its
    /// per-assertion memos re-walking shared prefixes thousands of times).
    pub(super) fn eval_in_model_outcome_memo(
        &self,
        term: TermId,
        model: &Model,
        manager: &TermManager,
        depth: u32,
        memo: &mut FxHashMap<(TermId, u32), EvalOutcome>,
    ) -> EvalOutcome {
        Self::eval_walk(
            term,
            depth,
            |term, depth| self.open_in_model(term, model, manager, depth),
            memo,
            &self.certify.certify_live_read,
        )
    }

    fn eval_with_reader(
        term: TermId,
        depth: u32,
        live_read: &core::cell::Cell<bool>,
        open: impl FnMut(TermId, u32) -> Opened,
    ) -> EvalOutcome {
        // Include depth because a declined budgeted read may be decidable
        // along a shallower path through the same shared node.
        let mut memo: FxHashMap<(TermId, u32), EvalOutcome> = FxHashMap::default();
        Self::eval_walk(term, depth, open, &mut memo, live_read)
    }

    /// The explicit-stack walk behind [`Self::eval_with_reader`] and the
    /// pass-threaded [`Self::eval_in_model_outcome_memo`]: the memo is
    /// caller-owned, so a whole evaluation pass over many assertions can
    /// share one (assertions sharing meganode subterms evaluate each
    /// distinct `(term, depth)` once per pass, not once per assertion).
    fn eval_walk(
        term: TermId,
        depth: u32,
        mut open: impl FnMut(TermId, u32) -> Opened,
        memo: &mut FxHashMap<(TermId, u32), EvalOutcome>,
        live_read: &core::cell::Cell<bool>,
    ) -> EvalOutcome {
        let mut frames: Vec<Frame> = Vec::new();
        let mut frame_terms = Vec::new();
        // Operand values of every frame on the stack, concatenated; a frame
        // owns `values[frame.base..]` while it is the innermost one.
        let mut values: Vec<EvalVal> = Vec::new();
        // A finished operand outcome travelling back to the frame that asked
        // for it.
        let mut carry: Option<EvalOutcome> = None;

        if let Some(hit) = memo.get(&(term, depth)) {
            return hit.clone();
        }
        match open(term, depth) {
            Opened::Done(outcome) => {
                memo.insert((term, depth), outcome.clone());
                return outcome;
            }
            Opened::Frame(frame) => {
                frames.push(frame);
                frame_terms.push(term);
            }
        }

        loop {
            let step = match frames.last_mut() {
                Some(top) => top.advance(&mut values, carry.take(), live_read),
                // Only the `Step::Done` arm below empties the stack, and it
                // returns; reaching here would mean the driver lost its root.
                None => return EvalOutcome::UNDETERMINED,
            };

            match step {
                Step::Need(child) => {
                    let child_depth = match frames.last() {
                        Some(top) => top.depth.saturating_add(1),
                        None => depth,
                    };
                    if let Some(outcome) = memo.get(&(child, child_depth)) {
                        carry = Some(outcome.clone());
                        continue;
                    }
                    match open(child, child_depth) {
                        Opened::Done(outcome) => {
                            memo.insert((child, child_depth), outcome.clone());
                            carry = Some(outcome);
                        }
                        Opened::Frame(mut frame) => {
                            frame.base = values.len();
                            frames.push(frame);
                            frame_terms.push(child);
                        }
                    }
                }
                Step::Done(outcome) => {
                    let Some(frame) = frames.pop() else {
                        return EvalOutcome::UNDETERMINED;
                    };
                    let Some(current) = frame_terms.pop() else {
                        return EvalOutcome::UNDETERMINED;
                    };
                    memo.insert((current, frame.depth), outcome.clone());
                    values.truncate(frame.base);
                    if frames.is_empty() {
                        return outcome;
                    }
                    carry = Some(outcome);
                }
            }
        }
    }

    /// The legacy tableau/delta fallback, with its side effect delayed until
    /// it is used. Compound published values are evaluated on the heap stack.
    fn numeric_fallback(
        &self,
        term: TermId,
        sort: nixie_core::sort::SortId,
        manager: &TermManager,
    ) -> (EvalOutcome, bool) {
        // CERTIFICATE mode for a REAL variable: instantiate the
        // delta concretely (`real + δ₀·delta`) so strict
        // comparisons at the boundary DECIDE (the dive leaf's
        // trick; `value()` drops the delta and the comparison
        // softens).  The snapshot (concrete) and the honest
        // delta read both flow through `delta_value_term`.
        if self.certify.eq_collision_verifies.get()
            && sort == manager.sorts.real_sort
            && let Some(d0) = self.certify.certify_delta0.borrow().clone()
        {
            let out = self
                .arith
                .delta_value_term(term)
                .map(|dv| {
                    let real = num_rational::BigRational::new(
                        num_bigint::BigInt::from(*dv.real.numer()),
                        num_bigint::BigInt::from(*dv.real.denom()),
                    );
                    let coef = num_rational::BigRational::new(
                        num_bigint::BigInt::from(*dv.delta.numer()),
                        num_bigint::BigInt::from(*dv.delta.denom()),
                    );
                    EvalOutcome::Value(EvalVal::NumBig(Box::new(real + d0.clone() * coef)))
                })
                .unwrap_or(EvalOutcome::UNDETERMINED);
            if !matches!(out, EvalOutcome::UNDETERMINED) {
                return (out, false);
            }
        }
        let outcome = match self.arith.value(term) {
            Some(n) => EvalOutcome::number(n),
            // A value beyond `Rational64` width (an honest
            // boundary model – `x = i64::MIN`, a wide published
            // witness) still has its EXACT value: evaluate it
            // exactly rather than inconclusively, so the gate can
            // certify (or refute) boundary-valued candidates.
            None => match self.arith.value_exact(term) {
                Some(b) => EvalOutcome::Value(EvalVal::NumBig(Box::new(b))),
                None => EvalOutcome::UNDETERMINED,
            },
        };
        (outcome, true)
    }

    /// Read one term: either it has an outcome on its own, or it opens a frame.
    ///
    /// This is the former recursive `eval_in_model`'s dispatch, minus the
    /// recursion: an arm that used to call itself now describes its operands to
    /// the driver instead of evaluating them.
    fn open_in_model(
        &self,
        term: TermId,
        model: &Model,
        manager: &TermManager,
        depth: u32,
    ) -> Opened {
        if depth > encode_depth_limit() {
            return Opened::Done(EvalOutcome::UNDETERMINED);
        }
        let Some(t) = manager.get(term) else {
            return Opened::Done(EvalOutcome::UNDETERMINED);
        };
        let sort = t.sort;
        let bv_binary =
            |a, b, op| Opened::Frame(Frame::binary(a, b, EagerKind::BvBinary(op), depth));
        let bv_compare =
            |a, b, op| Opened::Frame(Frame::binary(a, b, EagerKind::BvCompare(op), depth));
        match &t.kind {
            TermKind::True => Opened::Done(EvalOutcome::boolean(true)),
            TermKind::False => Opened::Done(EvalOutcome::boolean(false)),
            TermKind::IntConst(_) | TermKind::RealConst(_) | TermKind::BitVecConst { .. } => {
                Opened::Done(parse_value_term(term, manager))
            }
            TermKind::Var(_) if manager.sorts.get(sort).is_some_and(|s| s.is_bitvec()) => {
                let Some(width) = manager.sorts.get(sort).and_then(|s| s.bitvec_width()) else {
                    return Opened::Done(EvalOutcome::UNDETERMINED);
                };
                let value = match model.get(term) {
                    Some(value) => match manager.get(value).map(|node| &node.kind) {
                        Some(TermKind::BitVecConst {
                            value,
                            width: actual,
                        }) if *actual == width => model_eval_bv::leaf(value, width),
                        _ => EvalOutcome::UNDETERMINED,
                    },
                    None if self.bv.bits_all_determined(term) => {
                        match self.bv.get_value_big(term) {
                            Some(value) => {
                                model_eval_bv::leaf(&num_bigint::BigInt::from(value), width)
                            }
                            None => EvalOutcome::UNDETERMINED,
                        }
                    }
                    None => EvalOutcome::UNDETERMINED,
                };
                Opened::Done(value)
            }
            TermKind::Var(_) => Opened::Done({
                // For a numeric variable, take the value from the ARITHMETIC
                // solver, not the built model.  `arith.value` returns `None` for
                // a variable the solver does not actually constrain, which makes
                // the whole evaluation inconclusive (never a false downgrade) –
                // exactly the variables `build_model` would have defaulted to 0.
                if sort == manager.sorts.int_sort || sort == manager.sorts.real_sort {
                    // PURIFICATION PROXIES ONLY: a concrete model entry wins
                    // over the tableau for the solver's own introduced
                    // variables (the `__nixie_*`/`$p*` names), because the
                    // model repairs (`separate_disequal_dt_values`,
                    // `separate_committed_disequalities`, selector
                    // re-derivation) publish the separated constants there,
                    // while the tableau holds only the unconstrained default
                    // (0) for them – reading the tableau first made every
                    // proxy collide and starved those repairs.  USER
                    // variables stay tableau-first: their model entries are
                    // derived FROM the tableau, and preferring them on
                    // array/arith goals flipped two parity benchmarks
                    // (`array_unique`) by changing which assertions the gate
                    // could evaluate.
                    let is_proxy = matches!(
                        &t.kind,
                        TermKind::Var(name)
                            if nixie_core::reserved::is_encoder_proxy(manager.resolve_str(*name))
                    );
                    if is_proxy && let Some(value_term) = model.get(term) {
                        let parsed = parse_value_term(value_term, manager);
                        if !matches!(parsed, EvalOutcome::UNDETERMINED) {
                            return Opened::Done(parsed);
                        }
                    }
                    // CERTIFICATE mode, USER variables included: read the
                    // value the model PUBLISHES first – the certificate's
                    // contract is to verify the model that will be printed,
                    // and the live tableau can diverge from it (the popped
                    // post-search state vs the snapshot the builder
                    // published – i504's class).  The published entry is a
                    // constant tree (compound spellings like
                    // `(* 1.0 55340232221128654948)` included): evaluate it
                    // exactly through this same evaluator; fall through to
                    // the honest tableau reads when it does not decide.
                    if self.certify.eq_collision_verifies.get()
                        && let Some(value_term) = model.get(term)
                    {
                        let parsed = parse_value_term(value_term, manager);
                        if matches!(parsed, EvalOutcome::Undetermined) {
                            let (fallback, live) = self.numeric_fallback(term, sort, manager);
                            return Opened::Frame(Frame::new(
                                Op::NumericFallback {
                                    operand: value_term,
                                    fallback,
                                    live,
                                },
                                depth,
                            ));
                        }
                        return Opened::Done(parsed);
                    }
                    let (outcome, live) = self.numeric_fallback(term, sort, manager);
                    if live {
                        self.certify.certify_live_read.set(true);
                    }
                    outcome
                } else {
                    // Boolean / bit-vector / other: the model witness is fine
                    // (Booleans are exactly determined by the SAT assignment).
                    match model.get(term) {
                        Some(value_term) => parse_value_term(value_term, manager),
                        None => EvalOutcome::UNDETERMINED,
                    }
                }
            }),
            TermKind::Not(a) => Opened::Frame(Frame::unary(*a, EagerKind::Not, depth)),
            TermKind::And(_) => Opened::Frame(Frame::new(
                Op::Connective {
                    operands: manager.flatten_connective_args(term, true),
                    conjunction: true,
                },
                depth,
            )),
            TermKind::Or(_) => Opened::Frame(Frame::new(
                Op::Connective {
                    operands: manager.flatten_connective_args(term, false),
                    conjunction: false,
                },
                depth,
            )),
            TermKind::Implies(a, b) => Opened::Frame(Frame::new(
                Op::Implies {
                    antecedent: *a,
                    consequent: *b,
                    state: ImpliesState::Antecedent,
                },
                depth,
            )),
            TermKind::Ite(c, t, e) => Opened::Frame(Frame::new(
                Op::Ite {
                    cond: *c,
                    then_branch: *t,
                    else_branch: *e,
                    state: IteState::Cond,
                },
                depth,
            )),
            TermKind::Eq(a, b) if self.certify.eq_collision_verifies.get() => {
                Opened::Frame(Frame::binary(*a, *b, EagerKind::EqCertify, depth))
            }
            TermKind::Eq(a, b) => {
                // Set-sorted equality, dually, is decided by the shared set
                // evaluator: the main frames have no set values, and the
                // extensional equality of two synthesized set values is
                // exactly what the gate must be able to contradict.
                let set_sorted = |t: TermId| {
                    manager.get(t).is_some_and(|d| {
                        matches!(
                            manager.sorts.get(d.sort).map(|s| &s.kind),
                            Some(nixie_core::SortKind::Set(_))
                        )
                    })
                };
                if set_sorted(*a) || set_sorted(*b) {
                    let mut view = super::set_model::SetView::new(model, manager);
                    Opened::Done(match view.set_eq(*a, *b) {
                        Some(v) => EvalOutcome::boolean(v),
                        None => EvalOutcome::UNDETERMINED,
                    })
                } else {
                    Opened::Frame(Frame::binary(*a, *b, EagerKind::Eq, depth))
                }
            }
            // The finite-set predicates: decided by the shared set evaluator
            // against the built model (`set_model`).  `Undetermined` is the
            // honest answer whenever the model does not pin the operands,
            // which is exactly the pre-synthesis behavior – the gate fails
            // open, never guesses.
            TermKind::SetMember(element, set) => {
                let mut view = super::set_model::SetView::new(model, manager);
                Opened::Done(match view.member(*element, *set) {
                    Some(v) => EvalOutcome::boolean(v),
                    None => EvalOutcome::UNDETERMINED,
                })
            }
            TermKind::SetSubset(a, b) => {
                let mut view = super::set_model::SetView::new(model, manager);
                Opened::Done(match view.subset(*a, *b) {
                    Some(v) => EvalOutcome::boolean(v),
                    None => EvalOutcome::UNDETERMINED,
                })
            }
            TermKind::SetCard(set) => {
                let mut view = super::set_model::SetView::new(model, manager);
                Opened::Done(match view.card(*set) {
                    Some(n) => EvalOutcome::number(Rational64::from_integer(n)),
                    None => EvalOutcome::UNDETERMINED,
                })
            }
            // `set.choose(s)` as an ELEMENT: the choose term is an element
            // like any other; its value is the model entry (synthesis pins
            // one for member-true chooses). Without an entry the gate
            // cannot decide – undetermined, never a guess.
            TermKind::SetChoose(_) => match model.get(term).map(|v| parse_value_term(v, manager)) {
                Some(parsed) if !matches!(parsed, EvalOutcome::UNDETERMINED) => {
                    Opened::Done(parsed)
                }
                _ => Opened::Done(EvalOutcome::UNDETERMINED),
            },
            // `bag.choose(b)` as an ELEMENT: the same contract – the model
            // entry the bag pass pins (a cell of the bag with the counted
            // multiplicity, or a fresh value for the absent case), or
            // undetermined.
            TermKind::BagChoose(_) => match model.get(term).map(|v| parse_value_term(v, manager)) {
                Some(parsed) if !matches!(parsed, EvalOutcome::UNDETERMINED) => {
                    Opened::Done(parsed)
                }
                _ => Opened::Done(EvalOutcome::UNDETERMINED),
            },
            // `bag.map`/`bag.filter` compounds: the model entry the bag pass
            // assembles from the counts, or undetermined – never a guess.
            TermKind::BagMap { .. } | TermKind::BagFilter { .. } => {
                match model.get(term).map(|v| parse_value_term(v, manager)) {
                    Some(parsed) if !matches!(parsed, EvalOutcome::UNDETERMINED) => {
                        Opened::Done(parsed)
                    }
                    _ => Opened::Done(EvalOutcome::UNDETERMINED),
                }
            }
            // `bag.fold f t b`: the model entry its defining equation (the
            // unrolled application chain, an ordinary arithmetic/string
            // term) or the purification proxy pins – or undetermined, for
            // a fold the reduction declined (whose `Sat` already degraded
            // to `Unknown`).
            TermKind::BagFold { .. } => {
                match model.get(term).map(|v| parse_value_term(v, manager)) {
                    Some(parsed) if !matches!(parsed, EvalOutcome::UNDETERMINED) => {
                        Opened::Done(parsed)
                    }
                    _ => Opened::Done(EvalOutcome::UNDETERMINED),
                }
            }
            TermKind::BvNot(a) => Opened::Frame(Frame::unary(*a, EagerKind::BvNot, depth)),
            TermKind::BvAnd(a, b) => bv_binary(*a, *b, BvBinaryOp::And),
            TermKind::BvOr(a, b) => bv_binary(*a, *b, BvBinaryOp::Or),
            TermKind::BvXor(a, b) => bv_binary(*a, *b, BvBinaryOp::Xor),
            TermKind::BvAdd(a, b) => bv_binary(*a, *b, BvBinaryOp::Add),
            TermKind::BvSub(a, b) => bv_binary(*a, *b, BvBinaryOp::Sub),
            TermKind::BvMul(a, b) => bv_binary(*a, *b, BvBinaryOp::Mul),
            TermKind::BvUdiv(a, b) => bv_binary(*a, *b, BvBinaryOp::Udiv),
            TermKind::BvSdiv(a, b) => bv_binary(*a, *b, BvBinaryOp::Sdiv),
            TermKind::BvUrem(a, b) => bv_binary(*a, *b, BvBinaryOp::Urem),
            TermKind::BvSrem(a, b) => bv_binary(*a, *b, BvBinaryOp::Srem),
            TermKind::BvShl(a, b) => bv_binary(*a, *b, BvBinaryOp::Shl),
            TermKind::BvLshr(a, b) => bv_binary(*a, *b, BvBinaryOp::Lshr),
            TermKind::BvAshr(a, b) => bv_binary(*a, *b, BvBinaryOp::Ashr),
            TermKind::BvConcat(a, b) => bv_binary(*a, *b, BvBinaryOp::Concat),
            TermKind::BvExtract { high, low, arg } => Opened::Frame(Frame::unary(
                *arg,
                EagerKind::BvExtract {
                    high: *high,
                    low: *low,
                },
                depth,
            )),
            TermKind::BvUlt(a, b) => bv_compare(*a, *b, BvCompareOp::Ult),
            TermKind::BvUle(a, b) => bv_compare(*a, *b, BvCompareOp::Ule),
            TermKind::BvSlt(a, b) => bv_compare(*a, *b, BvCompareOp::Slt),
            TermKind::BvSle(a, b) => bv_compare(*a, *b, BvCompareOp::Sle),
            // `distinct` is deliberately INCONCLUSIVE for the gate when its
            // operands live in the arithmetic model.  A model in which two
            // operands share a value does NOT reliably indicate a real
            // violation: the linear-arithmetic solver enforces disequalities by
            // case-splitting, not by pinning distinct witnesses in its LP model,
            // so `arith.value` routinely reports colliding integer values for a
            // genuinely satisfiable `distinct`.  Downgrading on that would turn
            // correct `Sat`s into spurious `Unknown`s; the gate targets violated
            // POSITIVE structure (a falsified equality or an all-false clause)
            // instead, which the arithmetic model represents faithfully.
            //
            // Bit-vector operands are the exception: their model values are
            // exact (bit assignments or the dispatch's reconstructed
            // definitions), the same trust level the BV equality/comparison
            // arms above rely on, so a fully-assigned BV `distinct` is decided
            // concretely.  Without this arm the elim-uncnstr dispatch's
            // certification could never settle the `spear` family's width-1
            // `(= … (distinct …))` encodings (`sat` degraded to `unknown`).
            TermKind::Distinct(args) if manager.distinct_has_repeated_operand(args) => {
                Opened::Done(EvalOutcome::boolean(false))
            }
            TermKind::Distinct(args) => {
                let widths: Option<Vec<_>> = args
                    .iter()
                    .map(|&arg| {
                        manager
                            .get(arg)
                            .and_then(|t| manager.sorts.get(t.sort)?.bitvec_width())
                    })
                    .collect();
                if widths.is_some_and(|widths| widths.windows(2).all(|pair| pair[0] == pair[1])) {
                    Opened::Frame(Frame::new(
                        Op::BvDistinct {
                            operands: args.clone(),
                        },
                        depth,
                    ))
                } else {
                    Opened::Done(EvalOutcome::UNDETERMINED)
                }
            }
            TermKind::Add(args) => Opened::Frame(Frame::new(
                Op::Arith {
                    operands: args.clone(),
                    product: false,
                    acc: Rational64::from_integer(0),
                    acc_big: None,
                },
                depth,
            )),
            TermKind::Sub(a, b) => Opened::Frame(Frame::binary(*a, *b, EagerKind::Sub, depth)),
            TermKind::Mul(args) => Opened::Frame(Frame::new(
                Op::Arith {
                    operands: args.clone(),
                    product: true,
                    acc: Rational64::from_integer(1),
                    acc_big: None,
                },
                depth,
            )),
            TermKind::Neg(a) => Opened::Frame(Frame::unary(*a, EagerKind::Neg, depth)),
            // SMT-LIB integer div/mod: exact Euclidean evaluation with
            // fail-closed zero-divisor and non-integral operands (see
            // `combine_int_div_mod`).  Without these arms the terms fell to
            // the opaque-leaf catch-all – a div/mod term is never in the
            // model assignments, so every assertion mentioning one evaluated
            // `Undetermined` and the certificate failed closed on the whole
            // div/mod class (item 96's J5-(b2) residual).
            TermKind::Div(a, b) => Opened::Frame(Frame::binary(*a, *b, EagerKind::IntDiv, depth)),
            TermKind::Mod(a, b) => Opened::Frame(Frame::binary(*a, *b, EagerKind::IntMod, depth)),
            TermKind::Lt(a, b) => Opened::Frame(Frame::binary(
                *a,
                *b,
                if self.certify.eq_collision_verifies.get() {
                    EagerKind::CmpStrictCertify { less: true }
                } else {
                    EagerKind::CmpStrict { less: true }
                },
                depth,
            )),
            TermKind::Gt(a, b) => Opened::Frame(Frame::binary(
                *a,
                *b,
                if self.certify.eq_collision_verifies.get() {
                    EagerKind::CmpStrictCertify { less: false }
                } else {
                    EagerKind::CmpStrict { less: false }
                },
                depth,
            )),
            TermKind::Le(a, b) => Opened::Frame(Frame::binary(
                *a,
                *b,
                EagerKind::CmpWeak { less: true },
                depth,
            )),
            TermKind::Ge(a, b) => Opened::Frame(Frame::binary(
                *a,
                *b,
                EagerKind::CmpWeak { less: false },
                depth,
            )),
            // Opaque leaves (uninterpreted applications, selects, …): the model
            // may pin a concrete value; otherwise inconclusive.
            _ => Opened::Done(match model.get(term) {
                Some(value_term) => {
                    let value = parse_value_term(value_term, manager);
                    match (
                        manager.sorts.get(sort).and_then(|s| s.bitvec_width()),
                        value,
                    ) {
                        (Some(expected), EvalOutcome::Value(EvalVal::Bv { value, width }))
                            if width == expected =>
                        {
                            EvalOutcome::bits(value, width)
                        }
                        (Some(_), _) | (None, EvalOutcome::Value(EvalVal::Bv { .. })) => {
                            EvalOutcome::UNDETERMINED
                        }
                        (None, value) => value,
                    }
                }
                None => EvalOutcome::UNDETERMINED,
            }),
        }
    }
}

/// Parse a constant value term (`IntConst` / `RealConst` / `True` / `False`)
/// into an outcome.
///
/// A non-constant term, or an integer constant outside `i64`, is
/// [`EvalOutcome::Undetermined`] rather than [`EvalOutcome::Unrepresentable`]:
/// a constant too wide for the evaluator's arithmetic is a property of the
/// *formula*, present before any model existed, and the recursive version has
/// always reported it inconclusive.  Treating it as a reason to downgrade would
/// make every formula that merely mentions a wide literal answer `Unknown`.
fn parse_value_term(term: TermId, manager: &TermManager) -> EvalOutcome {
    let Some(t) = manager.get(term) else {
        return EvalOutcome::UNDETERMINED;
    };
    match &t.kind {
        TermKind::True => EvalOutcome::boolean(true),
        TermKind::False => EvalOutcome::boolean(false),
        TermKind::IntConst(n) => match n.to_i64() {
            Some(v) => EvalOutcome::number(Rational64::from_integer(v)),
            // A constant beyond `i64` evaluates EXACTLY (the value is
            // known; declining here made every wide-constant goal
            // inconclusive to the gate).
            None => EvalOutcome::Value(EvalVal::NumBig(Box::new(num_rational::BigRational::from(
                n.clone(),
            )))),
        },
        TermKind::RealConst(r) => EvalOutcome::number(*r),
        TermKind::BitVecConst { value, width } => model_eval_bv::leaf(value, *width),
        _ => EvalOutcome::UNDETERMINED,
    }
}

#[cfg(test)]
mod tests;
