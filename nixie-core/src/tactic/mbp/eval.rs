//! Exact iterative model evaluation and Euclidean integer helpers for MBP.
//!
//! All walks are iterative so deep attacker-controlled term DAGs never
//! overflow the native stack (`spec/system/engineering.md` §2).

use super::Model;
use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{One, Signed, Zero};

/// Convert a [`Rational64`] to an exact [`BigRational`].
pub(super) fn rat64(r: Rational64) -> BigRational {
    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
}

/// Euclidean integer remainder `a mod b` in `[0, |b|)` (`b != 0`).
pub(super) fn mod_euclid(a: &BigInt, b: &BigInt) -> BigInt {
    let m = b.abs();
    let r = a % &m;
    if r.is_negative() { r + m } else { r }
}

/// Euclidean integer quotient `a div b` satisfying `a = b * q + r` with `0 <= r < |b|`.
pub(super) fn div_euclid(a: &BigInt, b: &BigInt) -> BigInt {
    let r = mod_euclid(a, b);
    (a - r) / b
}

/// Non-negative greatest common divisor of two integers.
pub(super) fn gcd_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    let mut x = a.abs();
    let mut y = b.abs();
    while !y.is_zero() {
        let t = &x % &y;
        x = y;
        y = t;
    }
    x
}

/// Non-negative least common multiple of two positive integers.
pub(super) fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::zero();
    }
    let g = gcd_bigint(a, b);
    (a.abs() / g) * b.abs()
}

/// Evaluated value of a term under a [`Model`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum EvalVal {
    Bool(bool),
    Arith(BigRational),
}

impl EvalVal {
    pub(super) fn as_bool(&self) -> Option<bool> {
        match self {
            EvalVal::Bool(b) => Some(*b),
            EvalVal::Arith(_) => None,
        }
    }

    pub(super) fn arith(&self) -> Option<&BigRational> {
        match self {
            EvalVal::Arith(r) => Some(r),
            EvalVal::Bool(_) => None,
        }
    }
}

/// Evaluate `root` under `model` using an explicit heap stack and memo table.
///
/// Returns `None` if any subterm needed to determine `root`'s value is
/// unsupported or unassigned in `model`.
pub(super) fn eval_term(
    root: TermId,
    tm: &TermManager,
    model: &Model,
    memo: &mut FxHashMap<TermId, Option<EvalVal>>,
) -> Option<EvalVal> {
    if let Some(cached) = memo.get(&root) {
        return cached.clone();
    }

    enum Step {
        Enter(TermId),
        Build(TermId),
    }

    let mut stack = vec![Step::Enter(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Enter(id) => {
                if memo.contains_key(&id) {
                    continue;
                }
                let Some(term) = tm.get(id) else {
                    memo.insert(id, None);
                    continue;
                };
                match &term.kind {
                    TermKind::True => {
                        memo.insert(id, Some(EvalVal::Bool(true)));
                    }
                    TermKind::False => {
                        memo.insert(id, Some(EvalVal::Bool(false)));
                    }
                    TermKind::IntConst(n) => {
                        memo.insert(
                            id,
                            Some(EvalVal::Arith(BigRational::from_integer(n.clone()))),
                        );
                    }
                    TermKind::RealConst(r) => {
                        memo.insert(id, Some(EvalVal::Arith(rat64(*r))));
                    }
                    TermKind::Var(_) => {
                        let val = if let Some(b) = model.get_bool(id) {
                            Some(EvalVal::Bool(b))
                        } else if let Some(i) = model.get_int(id) {
                            Some(EvalVal::Arith(BigRational::from_integer(i.clone())))
                        } else {
                            model.get_real(id).cloned().map(EvalVal::Arith)
                        };
                        memo.insert(id, val);
                    }
                    TermKind::Not(a) | TermKind::Neg(a) => {
                        stack.push(Step::Build(id));
                        stack.push(Step::Enter(*a));
                    }
                    TermKind::And(args)
                    | TermKind::Or(args)
                    | TermKind::Add(args)
                    | TermKind::Mul(args)
                    | TermKind::Distinct(args) => {
                        stack.push(Step::Build(id));
                        for &a in args.iter().rev() {
                            stack.push(Step::Enter(a));
                        }
                    }
                    TermKind::Xor(a, b)
                    | TermKind::Implies(a, b)
                    | TermKind::Eq(a, b)
                    | TermKind::Sub(a, b)
                    | TermKind::Div(a, b)
                    | TermKind::Mod(a, b)
                    | TermKind::Lt(a, b)
                    | TermKind::Le(a, b)
                    | TermKind::Gt(a, b)
                    | TermKind::Ge(a, b) => {
                        stack.push(Step::Build(id));
                        stack.push(Step::Enter(*b));
                        stack.push(Step::Enter(*a));
                    }
                    TermKind::Ite(c, t, e) => {
                        stack.push(Step::Build(id));
                        stack.push(Step::Enter(*e));
                        stack.push(Step::Enter(*t));
                        stack.push(Step::Enter(*c));
                    }
                    _ => {
                        // Opaque term (e.g. UF application, array select): look up directly in model.
                        let val = if let Some(b) = model.get_bool(id) {
                            Some(EvalVal::Bool(b))
                        } else if let Some(i) = model.get_int(id) {
                            Some(EvalVal::Arith(BigRational::from_integer(i.clone())))
                        } else {
                            model.get_real(id).cloned().map(EvalVal::Arith)
                        };
                        memo.insert(id, val);
                    }
                }
            }
            Step::Build(id) => {
                if memo.contains_key(&id) {
                    continue;
                }
                let Some(term) = tm.get(id) else {
                    memo.insert(id, None);
                    continue;
                };
                let val = eval_node(term.sort, &term.kind, tm, memo);
                memo.insert(id, val);
            }
        }
    }

    memo.get(&root).cloned().flatten()
}

fn eval_node(
    sort: crate::sort::SortId,
    kind: &TermKind,
    tm: &TermManager,
    memo: &FxHashMap<TermId, Option<EvalVal>>,
) -> Option<EvalVal> {
    let get = |id: TermId| memo.get(&id).and_then(|v| v.as_ref());

    match kind {
        TermKind::Not(a) => Some(EvalVal::Bool(!get(*a)?.as_bool()?)),
        TermKind::And(args) => {
            let mut saw_unknown = false;
            for &a in args {
                match get(a).and_then(EvalVal::as_bool) {
                    Some(false) => return Some(EvalVal::Bool(false)),
                    Some(true) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown {
                None
            } else {
                Some(EvalVal::Bool(true))
            }
        }
        TermKind::Or(args) => {
            let mut saw_unknown = false;
            for &a in args {
                match get(a).and_then(EvalVal::as_bool) {
                    Some(true) => return Some(EvalVal::Bool(true)),
                    Some(false) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown {
                None
            } else {
                Some(EvalVal::Bool(false))
            }
        }
        TermKind::Xor(a, b) => Some(EvalVal::Bool(get(*a)?.as_bool()? ^ get(*b)?.as_bool()?)),
        TermKind::Implies(a, b) => match (
            get(*a).and_then(EvalVal::as_bool),
            get(*b).and_then(EvalVal::as_bool),
        ) {
            (Some(false), _) | (_, Some(true)) => Some(EvalVal::Bool(true)),
            (Some(true), Some(false)) => Some(EvalVal::Bool(false)),
            _ => None,
        },
        TermKind::Ite(c, t, e) => {
            if get(*c)?.as_bool()? {
                get(*t).cloned()
            } else {
                get(*e).cloned()
            }
        }
        TermKind::Eq(a, b) => Some(EvalVal::Bool(get(*a)? == get(*b)?)),
        TermKind::Distinct(args) => {
            let mut vals = Vec::with_capacity(args.len());
            for &a in args {
                let v = get(a)?;
                if vals.contains(&v) {
                    return Some(EvalVal::Bool(false));
                }
                vals.push(v);
            }
            Some(EvalVal::Bool(true))
        }
        TermKind::Neg(a) => Some(EvalVal::Arith(-get(*a)?.arith()?.clone())),
        TermKind::Add(args) => {
            let mut acc = BigRational::zero();
            for &a in args {
                acc += get(a)?.arith()?;
            }
            Some(EvalVal::Arith(acc))
        }
        TermKind::Sub(a, b) => Some(EvalVal::Arith(get(*a)?.arith()? - get(*b)?.arith()?)),
        TermKind::Mul(args) => {
            let mut acc = BigRational::one();
            for &a in args {
                acc *= get(a)?.arith()?;
            }
            Some(EvalVal::Arith(acc))
        }
        TermKind::Div(a, b) => {
            let lhs = get(*a)?.arith()?;
            let rhs = get(*b)?.arith()?;
            if rhs.is_zero() {
                return None;
            }
            if sort == tm.sorts.int_sort {
                if !lhs.is_integer() || !rhs.is_integer() {
                    return None;
                }
                Some(EvalVal::Arith(BigRational::from_integer(div_euclid(
                    lhs.numer(),
                    rhs.numer(),
                ))))
            } else {
                Some(EvalVal::Arith(lhs / rhs))
            }
        }
        TermKind::Mod(a, b) => {
            let lhs = get(*a)?.arith()?;
            let rhs = get(*b)?.arith()?;
            if rhs.is_zero() || !lhs.is_integer() || !rhs.is_integer() {
                return None;
            }
            Some(EvalVal::Arith(BigRational::from_integer(mod_euclid(
                lhs.numer(),
                rhs.numer(),
            ))))
        }
        TermKind::Lt(a, b) => Some(EvalVal::Bool(get(*a)?.arith()? < get(*b)?.arith()?)),
        TermKind::Le(a, b) => Some(EvalVal::Bool(get(*a)?.arith()? <= get(*b)?.arith()?)),
        TermKind::Gt(a, b) => Some(EvalVal::Bool(get(*a)?.arith()? > get(*b)?.arith()?)),
        TermKind::Ge(a, b) => Some(EvalVal::Bool(get(*a)?.arith()? >= get(*b)?.arith()?)),
        _ => None,
    }
}
