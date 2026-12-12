//! The exhaustive evaluator: decides a closed formula under a candidate
//! interpretation, quantifiers included.
//!
//! Quantifiers are decided by enumerating one representative per *region* of
//! the critical set (see [`super::harvest::region_stable`] for why that is
//! exhaustive, not a sample).  Everything runs on explicit heap stacks – a
//! term worklist, a value stack, an environment stack and a domain stack – so
//! neither formula depth nor quantifier nesting touches the native call stack.

use core::cmp::Ordering;
use nixie_core::ast::eval_ops::{
    ArithOp, BoolOp, CmpOp, IntDivOp, NumericPolicy, eval_arith, eval_bool_op, eval_cmp,
    eval_distinct, eval_int_div_euclid,
};
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::interner::Spur;
use nixie_core::sort::SortId;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use smallvec::SmallVec;

use crate::prelude::*;

use super::harvest::supported_children;
use super::value::{CertValue, Interpretation, ValueSort, value_sort};

/// Cap on the number of points one bound variable is enumerated over.
///
/// The domain has one entry per critical value plus one per gap between them,
/// so this bounds the critical set at roughly half its size.  A goal with more
/// critical values declines rather than enumerating a huge product.
const MAX_DOMAIN: usize = 256;

/// Cap on the magnitude (in bits) of an intermediate integer.
///
/// Guards against a `Mul` chain over model values blowing up allocation.  The
/// values a certified model deals in are small; exceeding this declines.
const MAX_INT_BITS: u64 = 4096;

/// Cap on the magnitude (in bits) of an intermediate rational's numerator and
/// denominator combined – the `Real` twin of [`MAX_INT_BITS`].
const MAX_RAT_BITS: u64 = 4096;

/// The arithmetic domain a node's RESULT lives in, read from its sort.
///
/// The evaluator is sort-driven, never value-driven: a Real-sorted `Div` over
/// two Int-valued operands is exact RATIONAL division (the SMT-LIB `/`,
/// `(/ 7 2)` is `7/2` – never the Euclidean `3`), while an Int-sorted `Div`
/// is Euclidean `div`. Deciding by operand value types instead would floor a
/// real quotient whenever both operands happen to carry integer model values
/// – a different value than the term denotes.
#[derive(Clone, Copy, PartialEq)]
enum ArithDomain {
    Int,
    Real,
}

/// Classify an arithmetic node's result sort; `None` for non-arithmetic
/// nodes (booleans, and everything the evaluator declines anyway).
fn arith_domain(sort: SortId, manager: &TermManager) -> Option<ArithDomain> {
    if sort == manager.sorts.real_sort {
        Some(ArithDomain::Real)
    } else if sort == manager.sorts.int_sort {
        Some(ArithDomain::Int)
    } else {
        None
    }
}

/// Why an evaluation stopped without a verdict.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum EvalError {
    /// The goal mentions something the certifier does not interpret (an
    /// unknown symbol, an unsupported operator, a sort mismatch).
    Unsupported,
    /// The step or domain budget ran out.
    Exhausted,
}

/// One pending obligation of the evaluation machine.
enum Step {
    /// Evaluate a term and push its value.
    Eval(TermId),
    /// Combine the operand values already on the value stack.
    Reduce(TermId),
    /// Build the enumeration domain for bound variable `var_pos` of a
    /// quantifier, then start looping over it.
    QuantEnter { term: TermId, var_pos: usize },
    /// One iteration of that loop.
    QuantIter {
        /// The quantifier node.
        term: TermId,
        /// Which of its bound variables this frame drives.
        var_pos: usize,
        /// Index of this frame's domain in the domain stack.
        domain_idx: usize,
        /// Next domain element to try.
        next: usize,
        /// Accumulated verdict so far.
        acc: bool,
        /// Environment length to restore before each binding.
        env_mark: usize,
    },
}

/// The evaluation machine's mutable state.
struct Machine {
    steps: Vec<Step>,
    values: Vec<CertValue>,
    env: Vec<(Spur, CertValue)>,
    domains: Vec<Vec<CertValue>>,
}

/// Decide `term` – which must be closed – under `interp`.
///
/// `critical` is the sorted, deduplicated set of integers that atoms can
/// distinguish (literals, pinned arguments and results, constant values,
/// defaults); the quantifier domains are derived from it plus the values of
/// enclosing bound variables.  `budget` bounds the total number of machine
/// steps and is decremented in place so a caller can spend one budget across
/// several assertions.
pub(crate) fn evaluate(
    term: TermId,
    interp: &Interpretation,
    manager: &TermManager,
    critical: &[BigInt],
    budget: &mut usize,
) -> Result<CertValue, EvalError> {
    let mut machine = Machine {
        steps: vec![Step::Eval(term)],
        values: Vec::new(),
        env: Vec::new(),
        domains: Vec::new(),
    };

    while let Some(step) = machine.steps.pop() {
        *budget = budget.checked_sub(1).ok_or(EvalError::Exhausted)?;
        match step {
            Step::Eval(t) => eval_step(&mut machine, t, interp, manager)?,
            Step::Reduce(t) => reduce_step(&mut machine, t, interp, manager)?,
            Step::QuantEnter { term, var_pos } => {
                quant_enter(&mut machine, term, var_pos, manager, critical)?;
            }
            Step::QuantIter {
                term,
                var_pos,
                domain_idx,
                next,
                acc,
                env_mark,
            } => {
                quant_iter(
                    &mut machine,
                    term,
                    var_pos,
                    domain_idx,
                    next,
                    acc,
                    env_mark,
                    manager,
                )?;
            }
        }
    }

    match machine.values.pop() {
        Some(value) if machine.values.is_empty() => Ok(value),
        _ => Err(EvalError::Unsupported),
    }
}

/// Expand one term into either a value or its operand obligations.
fn eval_step(
    machine: &mut Machine,
    term: TermId,
    interp: &Interpretation,
    manager: &TermManager,
) -> Result<(), EvalError> {
    let node = manager.get(term).ok_or(EvalError::Unsupported)?;
    match &node.kind {
        TermKind::True => machine.values.push(CertValue::Bool(true)),
        TermKind::False => machine.values.push(CertValue::Bool(false)),
        TermKind::IntConst(n) => machine.values.push(CertValue::Int(n.clone())),
        TermKind::RealConst(r) => machine
            .values
            .push(CertValue::Real(super::value::rational_of(*r))),
        TermKind::Var(name) => {
            let value = machine
                .env
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, v)| v.clone())
                .or_else(|| interp.consts.get(name).cloned())
                .ok_or(EvalError::Unsupported)?;
            machine.values.push(value);
        }
        TermKind::Forall { .. } | TermKind::Exists { .. } => {
            machine.steps.push(Step::QuantEnter { term, var_pos: 0 });
        }
        TermKind::Apply { args, .. } => {
            machine.steps.push(Step::Reduce(term));
            for &arg in args.iter().rev() {
                machine.steps.push(Step::Eval(arg));
            }
        }
        other => {
            let children = supported_children(other).ok_or(EvalError::Unsupported)?;
            machine.steps.push(Step::Reduce(term));
            for &child in children.iter().rev() {
                machine.steps.push(Step::Eval(child));
            }
        }
    }
    Ok(())
}

/// Pop this node's operand values and push the combined result.
fn reduce_step(
    machine: &mut Machine,
    term: TermId,
    interp: &Interpretation,
    manager: &TermManager,
) -> Result<(), EvalError> {
    let node = manager.get(term).ok_or(EvalError::Unsupported)?;
    let arity = match &node.kind {
        TermKind::Apply { args, .. } => args.len(),
        other => supported_children(other)
            .ok_or(EvalError::Unsupported)?
            .len(),
    };
    let start = machine
        .values
        .len()
        .checked_sub(arity)
        .ok_or(EvalError::Unsupported)?;
    let args: Vec<CertValue> = machine.values.split_off(start);

    // The node's own sort decides which arithmetic its result lives in (see
    // `ArithDomain`): comparisons and boolean operators pass `None`.
    let domain = arith_domain(node.sort, manager);
    let result = combine(&node.kind, &args, interp, domain)?;
    machine.values.push(result);
    Ok(())
}

/// 4,096-bit budgeted exact arithmetic policy for [`combine`].
struct CertNumeric;

impl CertNumeric {
    fn as_int(v: &CertValue) -> Result<&BigInt, EvalError> {
        v.as_int().ok_or(EvalError::Unsupported)
    }

    fn as_rat(v: &CertValue) -> Result<num_rational::BigRational, EvalError> {
        match v {
            CertValue::Int(n) => Ok(num_rational::BigRational::from(n.clone())),
            CertValue::Real(r) => Ok(r.clone()),
            CertValue::Bool(_) => Err(EvalError::Unsupported),
        }
    }

    fn check_int(n: BigInt) -> Result<CertValue, EvalError> {
        if n.bits() > MAX_INT_BITS {
            Err(EvalError::Exhausted)
        } else {
            Ok(CertValue::Int(n))
        }
    }

    fn check_rat(r: num_rational::BigRational) -> Result<CertValue, EvalError> {
        if r.numer().bits() + r.denom().bits() > MAX_RAT_BITS {
            Err(EvalError::Exhausted)
        } else {
            Ok(CertValue::Real(r))
        }
    }
}

impl NumericPolicy for CertNumeric {
    type Num = CertValue;
    type Error = EvalError;

    fn zero(&self, real_domain: bool) -> CertValue {
        if real_domain {
            CertValue::Real(num_rational::BigRational::zero())
        } else {
            CertValue::Int(BigInt::from(0))
        }
    }

    fn one(&self, real_domain: bool) -> CertValue {
        if real_domain {
            CertValue::Real(num_rational::BigRational::one())
        } else {
            CertValue::Int(BigInt::from(1))
        }
    }

    fn neg(&self, a: &CertValue, real_domain: bool) -> Result<CertValue, EvalError> {
        if real_domain {
            Self::check_rat(-Self::as_rat(a)?)
        } else {
            Self::check_int(-Self::as_int(a)?.clone())
        }
    }

    fn add(&self, a: &CertValue, b: &CertValue, real_domain: bool) -> Result<CertValue, EvalError> {
        if real_domain {
            Self::check_rat(Self::as_rat(a)? + Self::as_rat(b)?)
        } else {
            Self::check_int(Self::as_int(a)? + Self::as_int(b)?)
        }
    }

    fn sub(&self, a: &CertValue, b: &CertValue, real_domain: bool) -> Result<CertValue, EvalError> {
        if real_domain {
            Self::check_rat(Self::as_rat(a)? - Self::as_rat(b)?)
        } else {
            Self::check_int(Self::as_int(a)? - Self::as_int(b)?)
        }
    }

    fn mul(&self, a: &CertValue, b: &CertValue, real_domain: bool) -> Result<CertValue, EvalError> {
        if real_domain {
            Self::check_rat(Self::as_rat(a)? * Self::as_rat(b)?)
        } else {
            Self::check_int(Self::as_int(a)? * Self::as_int(b)?)
        }
    }

    fn div_euclid(&self, a: &CertValue, b: &CertValue) -> Result<CertValue, EvalError> {
        let q = eval_int_div_euclid(IntDivOp::Div, Self::as_int(a)?, Self::as_int(b)?)
            .ok_or(EvalError::Unsupported)?;
        Self::check_int(q)
    }

    fn mod_euclid(&self, a: &CertValue, b: &CertValue) -> Result<CertValue, EvalError> {
        let r = eval_int_div_euclid(IntDivOp::Mod, Self::as_int(a)?, Self::as_int(b)?)
            .ok_or(EvalError::Unsupported)?;
        Self::check_int(r)
    }

    fn div_real(&self, a: &CertValue, b: &CertValue) -> Result<CertValue, EvalError> {
        let (x, y) = (Self::as_rat(a)?, Self::as_rat(b)?);
        if y.is_zero() {
            return Err(EvalError::Unsupported);
        }
        Self::check_rat(x / y)
    }

    fn arity_error(&self, _op: ArithOp, _got: usize) -> EvalError {
        EvalError::Unsupported
    }
}

/// Apply one operator to already-evaluated operands via
/// [`nixie_core::ast::eval_ops`].
fn combine(
    kind: &TermKind,
    args: &[CertValue],
    interp: &Interpretation,
    domain: Option<ArithDomain>,
) -> Result<CertValue, EvalError> {
    let real_domain = domain == Some(ArithDomain::Real);
    let bool_args = || -> Result<SmallVec<[bool; 4]>, EvalError> {
        args.iter()
            .map(|v| v.as_bool().ok_or(EvalError::Unsupported))
            .collect()
    };
    let cmp_args = |op: CmpOp| -> Result<CertValue, EvalError> {
        let ord: Ordering = args
            .first()
            .zip(args.get(1))
            .and_then(|(l, r)| l.compare_numeric(r))
            .ok_or(EvalError::Unsupported)?;
        let holds = eval_cmp(op, ord, Some(false)).ok_or(EvalError::Unsupported)?;
        Ok(CertValue::Bool(holds))
    };

    match kind {
        TermKind::Apply { func, .. } => {
            let interpretation = interp.funcs.get(func).ok_or(EvalError::Unsupported)?;
            Ok(interpretation.apply(args).clone())
        }
        TermKind::Not(_)
        | TermKind::And(_)
        | TermKind::Or(_)
        | TermKind::Xor(_, _)
        | TermKind::Implies(_, _) => {
            let op = match kind {
                TermKind::Not(_) => BoolOp::Not,
                TermKind::And(_) => BoolOp::And,
                TermKind::Or(_) => BoolOp::Or,
                TermKind::Xor(_, _) => BoolOp::Xor,
                _ => BoolOp::Implies,
            };
            let bools = bool_args()?;
            let holds = eval_bool_op(op, &bools).ok_or(EvalError::Unsupported)?;
            Ok(CertValue::Bool(holds))
        }
        TermKind::Ite(_, _, _) => {
            let cond = args
                .first()
                .and_then(CertValue::as_bool)
                .ok_or(EvalError::Unsupported)?;
            let branch = if cond { 1 } else { 2 };
            args.get(branch).cloned().ok_or(EvalError::Unsupported)
        }
        TermKind::Eq(_, _) => {
            let (l, r) = (
                args.first().ok_or(EvalError::Unsupported)?,
                args.get(1).ok_or(EvalError::Unsupported)?,
            );
            let eq = l.numeric_eq(r).ok_or(EvalError::Unsupported)?;
            Ok(CertValue::Bool(eq))
        }
        TermKind::Distinct(_) => {
            let holds = eval_distinct(args, |l, r| l.numeric_eq(r).ok_or(EvalError::Unsupported))?;
            Ok(CertValue::Bool(holds))
        }
        TermKind::Neg(_) => eval_arith(&CertNumeric, ArithOp::Neg, args, real_domain),
        TermKind::Add(_) => eval_arith(&CertNumeric, ArithOp::Add, args, real_domain),
        TermKind::Sub(_, _) => eval_arith(&CertNumeric, ArithOp::Sub, args, real_domain),
        TermKind::Mul(_) => eval_arith(&CertNumeric, ArithOp::Mul, args, real_domain),
        TermKind::Div(_, _) => eval_arith(
            &CertNumeric,
            ArithOp::Div {
                int_sorted: !real_domain,
            },
            args,
            real_domain,
        ),
        TermKind::Mod(_, _) => eval_arith(&CertNumeric, ArithOp::Mod, args, false),
        TermKind::Lt(_, _) => cmp_args(CmpOp::Lt),
        TermKind::Le(_, _) => cmp_args(CmpOp::Le),
        TermKind::Gt(_, _) => cmp_args(CmpOp::Gt),
        TermKind::Ge(_, _) => cmp_args(CmpOp::Ge),
        _ => Err(EvalError::Unsupported),
    }
}

/// A quantifier node taken apart: its bound variables, its body, and whether it
/// is universal.
type QuantParts = (SmallVec<[(Spur, SortId); 2]>, TermId, bool);

/// Read a quantifier node's bound variables and body.
fn quant_parts(term: TermId, manager: &TermManager) -> Result<QuantParts, EvalError> {
    match manager.get(term).map(|t| &t.kind) {
        Some(TermKind::Forall { vars, body, .. }) => Ok((vars.clone(), *body, true)),
        Some(TermKind::Exists { vars, body, .. }) => Ok((vars.clone(), *body, false)),
        _ => Err(EvalError::Unsupported),
    }
}

/// Build the domain for one bound variable and open its iteration frame.
fn quant_enter(
    machine: &mut Machine,
    term: TermId,
    var_pos: usize,
    manager: &TermManager,
    critical: &[BigInt],
) -> Result<(), EvalError> {
    let (vars, _body, is_forall) = quant_parts(term, manager)?;
    let &(_, sort) = vars.get(var_pos).ok_or(EvalError::Unsupported)?;
    let domain = build_domain(sort, manager, critical, &machine.env)?;

    machine.domains.push(domain);
    let domain_idx = machine.domains.len() - 1;
    let env_mark = machine.env.len();
    machine.steps.push(Step::QuantIter {
        term,
        var_pos,
        domain_idx,
        next: 0,
        acc: is_forall,
        env_mark,
    });
    Ok(())
}

/// Advance one quantifier iteration: fold in the previous body verdict, then
/// either bind the next domain element or publish the accumulated result.
fn quant_iter(
    machine: &mut Machine,
    term: TermId,
    var_pos: usize,
    domain_idx: usize,
    next: usize,
    acc: bool,
    env_mark: usize,
    manager: &TermManager,
) -> Result<(), EvalError> {
    let (vars, body, is_forall) = quant_parts(term, manager)?;
    let &(name, _) = vars.get(var_pos).ok_or(EvalError::Unsupported)?;

    let mut acc = acc;
    let mut settled = false;
    if next > 0 {
        let verdict = machine
            .values
            .pop()
            .and_then(|v| v.as_bool())
            .ok_or(EvalError::Unsupported)?;
        if is_forall {
            acc &= verdict;
            settled = !verdict;
        } else {
            acc |= verdict;
            settled = verdict;
        }
    }

    let domain_len = machine
        .domains
        .get(domain_idx)
        .ok_or(EvalError::Unsupported)?
        .len();

    if !settled && next < domain_len {
        let value = machine
            .domains
            .get(domain_idx)
            .and_then(|d| d.get(next))
            .ok_or(EvalError::Unsupported)?
            .clone();
        machine.env.truncate(env_mark);
        machine.env.push((name, value));
        machine.steps.push(Step::QuantIter {
            term,
            var_pos,
            domain_idx,
            next: next + 1,
            acc,
            env_mark,
        });
        if var_pos + 1 < vars.len() {
            machine.steps.push(Step::QuantEnter {
                term,
                var_pos: var_pos + 1,
            });
        } else {
            machine.steps.push(Step::Eval(body));
        }
    } else {
        machine.env.truncate(env_mark);
        // Every domain an inner variable opened is finished by now; truncating
        // is what releases them (and this frame's own domain).
        machine.domains.truncate(domain_idx);
        machine.values.push(CertValue::Bool(acc));
    }
    Ok(())
}

/// Build the exhaustive enumeration domain for a bound variable of `sort`.
///
/// `Bool` enumerates its whole domain.  `Int` enumerates every critical value
/// plus one representative of every non-empty gap between (and beyond) them –
/// the critical set being `critical` extended with the integer values of the
/// enclosing bound variables, which is what makes an inner variable able to
/// land below, on, and above an outer one.
fn build_domain(
    sort: SortId,
    manager: &TermManager,
    critical: &[BigInt],
    env: &[(Spur, CertValue)],
) -> Result<Vec<CertValue>, EvalError> {
    match value_sort(sort, manager).ok_or(EvalError::Unsupported)? {
        ValueSort::Bool => Ok(vec![CertValue::Bool(false), CertValue::Bool(true)]),
        // `Real` has no "next" element, so the gap representatives this domain
        // is built from do not exist; the real engine ([`super::real`]) decides
        // those goals symbolically instead.
        ValueSort::Real => Err(EvalError::Unsupported),
        ValueSort::Int => {
            let mut points: Vec<BigInt> = critical.to_vec();
            for (_, value) in env {
                if let CertValue::Int(n) = value {
                    points.push(n.clone());
                }
            }
            points.sort();
            points.dedup();

            if points.is_empty() {
                return Ok(vec![CertValue::Int(BigInt::from(0))]);
            }
            if points.len() * 2 + 2 > MAX_DOMAIN {
                return Err(EvalError::Exhausted);
            }

            let mut domain: Vec<CertValue> = Vec::with_capacity(points.len() * 2 + 2);
            let first = points.first().ok_or(EvalError::Unsupported)?;
            domain.push(CertValue::Int(first - 1));
            for (i, point) in points.iter().enumerate() {
                domain.push(CertValue::Int(point.clone()));
                if let Some(next) = points.get(i + 1)
                    && next - point >= BigInt::from(2)
                {
                    domain.push(CertValue::Int(point + 1));
                }
            }
            let last = points.last().ok_or(EvalError::Unsupported)?;
            domain.push(CertValue::Int(last + 1));
            Ok(domain)
        }
    }
}
