//! The assert-time ask (issue #171): whether one bit-vector assertion is
//! false on its own, answered before the unified link installs its circuits.
//!
//! A self-contradictory sum used to cost its whole bit-blast first: the
//! unified link builds an assertion's circuits as it is asserted, and the
//! check-time cascade found the refutation only afterwards (`sage/app8/
//! bench_3220`: 2,917 circuits, 149,955 variables, for a comparison between
//! two constants).  The ask is made at assert time, and an assertion it
//! refutes is encoded as `false` – no circuit, no search.
//!
//! The ask evaluates; it never rewrites.  Constants propagate from the
//! leaves, a sum is kept as the small polynomial it is over its unknown
//! children (`(v + c) − v` is a constant though `v` is not), and a Boolean
//! constant at the root is the answer.  That is a read of the DAG: no term
//! is built, so where the answer is "no" the assertion is encoded exactly as
//! before – not merely with the same counters, with the same terms – and
//! the check-time cascade runs as it always did.  It costs one pass, O(1)
//! per node.
//!
//! The ring here is deliberately smaller than [`super::bv_preprocess`]'s:
//! a polynomial is followed while it has at most [`POLY_CAP`] monomials and
//! a product of two unknowns is one atom.  A refutation this misses is
//! missed the way it always was – found at check, after the blast – so the
//! ask can only ever take work away.

use crate::prelude::*;
use nixie_core::ast::bv_fold;
use nixie_core::ast::traversal::get_children;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::Solver;
use super::bv_preprocess::{Mono, atom_mono, canonical_poly, modulus};

/// Monomials the ask follows per sum.  The sums that come to a constant are
/// short – `(v + c) − v` under whatever wraps `v` (`sage/app8`) – and eight
/// leaves room for a cancellation through a few intermediate sums.  Past it
/// the term is one atom.
const POLY_CAP: usize = 8;

/// What a term comes to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Value {
    /// A Boolean constant.
    Bool(bool),
    /// A bit-vector term of its sort's width.
    Bv(BvVal),
    /// Anything else: another sort, or a Boolean of unknown value.
    Opaque,
}

/// What a bit-vector term comes to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum BvVal {
    /// A constant below 2ʷ.
    Const(BigInt),
    /// The canonical polynomial over atoms while it has at most
    /// [`POLY_CAP`] monomials; at least one of them non-constant.
    Poly(Vec<Mono>),
    /// An unknown term: one unit monomial over itself, which cancels with
    /// its own occurrences.
    Atom,
    /// Past the cap: no polynomial is followed.
    Opaque,
}

impl BvVal {
    /// The polynomial of the term, `None` only when it is [`Self::Opaque`].
    /// A constant is one constant monomial; an atom, one over the term.
    fn poly(self, term: &TermId) -> Option<Vec<Mono>> {
        match self {
            Self::Const(c) => Some(vec![Mono {
                coeff: c,
                factors: Vec::new(),
            }]),
            Self::Poly(poly) => Some(poly),
            Self::Atom => Some(vec![atom_mono(*term)]),
            Self::Opaque => None,
        }
    }

    fn constant(&self) -> Option<&BigInt> {
        match self {
            Self::Const(c) => Some(c),
            _ => None,
        }
    }
}

/// `a ± b` in ℤ/2ʷ: a constant when the polynomial comes to one, the
/// polynomial while it stays small, else opaque.  An opaque side makes the
/// sum opaque.
fn sum(a: Option<Vec<Mono>>, b: Option<Vec<Mono>>, negate_b: bool, modulus: &BigInt) -> BvVal {
    let (mut a, mut b) = match (a, b) {
        (Some(a), Some(b)) => (a, b),
        _ => return BvVal::Opaque,
    };
    if negate_b {
        for m in &mut b {
            m.coeff = (modulus - &m.coeff) % modulus;
        }
    }
    a.extend(b);
    of_poly(a, modulus)
}

/// `c · a`: zero annihilates, whatever `a` is.
fn scale(a: Option<Vec<Mono>>, c: &BigInt, modulus: &BigInt) -> BvVal {
    let Some(mut a) = a else {
        return if c.is_zero() {
            BvVal::Const(BigInt::zero())
        } else {
            BvVal::Opaque
        };
    };
    for m in &mut a {
        m.coeff = (&m.coeff * c) % modulus;
    }
    a.retain(|m| !m.coeff.is_zero());
    of_poly(a, modulus)
}

/// The canonical polynomial as a value: zero, a constant, a small
/// polynomial, or opaque past the cap.
fn of_poly(monos: Vec<Mono>, modulus: &BigInt) -> BvVal {
    let poly = canonical_poly(monos, modulus);
    match poly.as_slice() {
        [] => BvVal::Const(BigInt::zero()),
        [m] if m.factors.is_empty() => BvVal::Const(m.coeff.clone()),
        _ if poly.len() <= POLY_CAP => BvVal::Poly(poly),
        _ => BvVal::Opaque,
    }
}

/// `a = b` by value: the constants compare, and so do two small polynomials
/// – equal ones hold, ones that differ only in their constant are false.
fn equality(a: (BvVal, &TermId), b: (BvVal, &TermId), width: u32) -> Value {
    if let (Some(x), Some(y)) = (a.0.constant(), b.0.constant()) {
        return Value::Bool(x == y);
    }
    let modulus = modulus(width);
    match (a.0.poly(a.1), b.0.poly(b.1)) {
        (Some(x), Some(y)) => match sum(Some(x), Some(y), true, &modulus) {
            BvVal::Const(c) => Value::Bool(c.is_zero()),
            _ => Value::Opaque,
        },
        _ => Value::Opaque,
    }
}

/// An order comparison of two constants, unsigned or signed.
fn ordering(a: &BvVal, b: &BvVal, width: u32, signed: bool, or_equal: bool) -> Value {
    let (x, y) = match (a.constant(), b.constant()) {
        (Some(x), Some(y)) => (x, y),
        _ => return Value::Opaque,
    };
    let (x, y) = if signed {
        (bv_fold::to_signed(x, width), bv_fold::to_signed(y, width))
    } else {
        (x.clone(), y.clone())
    };
    Value::Bool(if or_equal { x <= y } else { x < y })
}

/// The width of a bit-vector term.
fn width_of(term: &TermId, manager: &TermManager) -> Option<u32> {
    manager
        .get(*term)
        .and_then(|d| manager.sorts.get(d.sort))
        .and_then(|s| s.bitvec_width())
}

/// A bit-vector node's value from its children's.  `bv` reads a child's
/// value, `None` unless it is a bit-vector.
fn bv_value(
    kind: &TermKind,
    width: u32,
    bv: &impl Fn(&TermId) -> Option<BvVal>,
    manager: &TermManager,
) -> BvVal {
    let m = modulus(width);
    let poly = |c: &TermId| bv(c).and_then(|v| v.poly(c));
    let pair = |a: &TermId, b: &TermId| match (bv(a), bv(b)) {
        (Some(x), Some(y)) => Some((x, y)),
        _ => None,
    };
    // Both children constant, folded.
    let fold = |a: &TermId, b: &TermId, f: &dyn Fn(&BigInt, &BigInt) -> BigInt| {
        pair(a, b)
            .and_then(|(x, y)| Some(BvVal::Const(f(x.constant()?, y.constant()?))))
            .unwrap_or(BvVal::Atom)
    };
    // A shift by a constant amount: of a constant, computed; by zero, the
    // value itself; otherwise one atom.
    let shift = |a: &TermId, b: &TermId, f: &dyn Fn(&BigInt, &BigInt) -> BigInt| match pair(a, b) {
        Some((x, y)) => match y.constant() {
            Some(s) if s.is_zero() => x,
            Some(s) => x
                .constant()
                .map(|c| BvVal::Const(f(c, s)))
                .unwrap_or(BvVal::Atom),
            None => BvVal::Atom,
        },
        None => BvVal::Atom,
    };
    let all_ones = &m - BigInt::one();
    match kind {
        TermKind::BitVecConst { value, .. } => BvVal::Const(value.clone()),
        TermKind::BvAdd(a, b) => sum(poly(a), poly(b), false, &m),
        TermKind::BvSub(a, b) => sum(poly(a), poly(b), true, &m),
        TermKind::BvNot(a) => sum(
            scale(poly(a), &all_ones, &m).poly(a),
            Some(vec![Mono {
                coeff: all_ones.clone(),
                factors: Vec::new(),
            }]),
            false,
            &m,
        ),
        TermKind::BvMul(a, b) => match pair(a, b) {
            Some((x, y)) => match (x.constant().cloned(), y.constant().cloned()) {
                (Some(c), _) => scale(y.poly(b), &c, &m),
                (_, Some(c)) => scale(x.poly(a), &c, &m),
                (None, None) => BvVal::Atom,
            },
            None => BvVal::Atom,
        },
        TermKind::BvUdiv(a, b) => fold(a, b, &|x, y| bv_fold::bv_udiv(x, y, width)),
        TermKind::BvUrem(a, b) => fold(a, b, &|x, y| bv_fold::bv_urem(x, y, width)),
        TermKind::BvSdiv(a, b) => fold(a, b, &|x, y| bv_fold::bv_sdiv(x, y, width)),
        TermKind::BvSrem(a, b) => fold(a, b, &|x, y| bv_fold::bv_srem(x, y, width)),
        TermKind::BvShl(a, b) => shift(a, b, &|x, s| bv_fold::bv_shl(x, s, width)),
        TermKind::BvLshr(a, b) => shift(a, b, &|x, s| bv_fold::bv_lshr(x, s, width)),
        TermKind::BvAshr(a, b) => shift(a, b, &|x, s| bv_fold::bv_ashr(x, s, width)),
        // The identities keep a child's value (`x ∧ x`, `x ∨ x`, `x ⊕ x`),
        // and so does an annihilator.
        TermKind::BvAnd(a, b) => match pair(a, b) {
            Some((x, _)) if a == b => x,
            Some((x, y)) => match (x.constant(), y.constant()) {
                (Some(cx), Some(cy)) => BvVal::Const(bv_fold::bv_and(cx, cy, width)),
                (Some(c), _) if c.is_zero() => BvVal::Const(BigInt::zero()),
                (_, Some(c)) if c.is_zero() => BvVal::Const(BigInt::zero()),
                _ => BvVal::Atom,
            },
            None => BvVal::Atom,
        },
        TermKind::BvOr(a, b) => match pair(a, b) {
            Some((x, _)) if a == b => x,
            Some((x, y)) => match (x.constant(), y.constant()) {
                (Some(cx), Some(cy)) => BvVal::Const(bv_fold::bv_or(cx, cy, width)),
                (Some(c), _) if *c == all_ones => BvVal::Const(all_ones.clone()),
                (_, Some(c)) if *c == all_ones => BvVal::Const(all_ones.clone()),
                _ => BvVal::Atom,
            },
            None => BvVal::Atom,
        },
        TermKind::BvXor(a, b) => match pair(a, b) {
            Some(_) if a == b => BvVal::Const(BigInt::zero()),
            Some((x, y)) => match (x.constant(), y.constant()) {
                (Some(cx), Some(cy)) => BvVal::Const(bv_fold::bv_xor(cx, cy, width)),
                (Some(c), _) if c.is_zero() => y,
                (_, Some(c)) if c.is_zero() => x,
                _ => BvVal::Atom,
            },
            None => BvVal::Atom,
        },
        TermKind::BvConcat(a, b) => match pair(a, b) {
            Some((x, y)) => (|| {
                Some(bv_fold::bv_concat(
                    x.constant()?,
                    y.constant()?,
                    width_of(b, manager)?,
                ))
            })()
            .map_or(BvVal::Atom, BvVal::Const),
            None => BvVal::Atom,
        },
        TermKind::BvExtract { high, low, arg } => bv(arg)
            .and_then(|v| v.constant().map(|c| bv_fold::bv_extract(c, *high, *low)))
            .map_or(BvVal::Atom, BvVal::Const),
        // Comparisons and equalities are Booleans: `node_value`'s.
        TermKind::BvUlt(..)
        | TermKind::BvUle(..)
        | TermKind::BvSlt(..)
        | TermKind::BvSle(..)
        | TermKind::Eq(..) => BvVal::Atom,
        _ => BvVal::Atom,
    }
}

/// One node's value from its children's (all of them in `memo`).
fn node_value(term: TermId, manager: &TermManager, memo: &FxHashMap<TermId, Value>) -> Value {
    let Some(data) = manager.get(term) else {
        return Value::Opaque;
    };
    let val = |c: &TermId| memo.get(c).cloned().unwrap_or(Value::Opaque);
    let bv = |c: &TermId| match val(c) {
        Value::Bv(v) => Some(v),
        _ => None,
    };
    match &data.kind {
        TermKind::True => Value::Bool(true),
        TermKind::False => Value::Bool(false),
        TermKind::Not(a) => match val(a) {
            Value::Bool(p) => Value::Bool(!p),
            _ => Value::Opaque,
        },
        TermKind::And(args) => {
            if args.iter().any(|a| val(a) == Value::Bool(false)) {
                Value::Bool(false)
            } else if args.iter().all(|a| val(a) == Value::Bool(true)) {
                Value::Bool(true)
            } else {
                Value::Opaque
            }
        }
        TermKind::Or(args) => {
            if args.iter().any(|a| val(a) == Value::Bool(true)) {
                Value::Bool(true)
            } else if args.iter().all(|a| val(a) == Value::Bool(false)) {
                Value::Bool(false)
            } else {
                Value::Opaque
            }
        }
        TermKind::Xor(a, b) => match (val(a), val(b)) {
            (Value::Bool(x), Value::Bool(y)) => Value::Bool(x != y),
            _ if a == b => Value::Bool(false),
            _ => Value::Opaque,
        },
        TermKind::Implies(a, b) => match (val(a), val(b)) {
            (Value::Bool(false), _) | (_, Value::Bool(true)) => Value::Bool(true),
            (Value::Bool(true), Value::Bool(false)) => Value::Bool(false),
            _ => Value::Opaque,
        },
        TermKind::Ite(c, a, b) => match val(c) {
            Value::Bool(true) => val(a),
            Value::Bool(false) => val(b),
            _ if a == b => val(a),
            _ => Value::Opaque,
        },
        TermKind::Eq(a, b) => {
            if a == b {
                Value::Bool(true)
            } else {
                match (bv(a), bv(b)) {
                    (Some(x), Some(y)) => {
                        equality((x, a), (y, b), width_of(a, manager).unwrap_or(1))
                    }
                    _ => Value::Opaque,
                }
            }
        }
        TermKind::BvUlt(a, b) => compare(a, b, &bv, manager, true, false),
        TermKind::BvUle(a, b) => compare(a, b, &bv, manager, true, true),
        TermKind::BvSlt(a, b) => compare(a, b, &bv, manager, false, false),
        TermKind::BvSle(a, b) => compare(a, b, &bv, manager, false, true),
        _ => match width_of(&term, manager) {
            Some(width) => Value::Bv(bv_value(&data.kind, width, &bv, manager)),
            None => Value::Opaque,
        },
    }
}

/// An order comparison of two bit-vector terms: `x < x` is false, `x ≤ x`
/// true, two constants compare, and nothing else is known.
fn compare(
    a: &TermId,
    b: &TermId,
    bv: &impl Fn(&TermId) -> Option<BvVal>,
    manager: &TermManager,
    unsigned: bool,
    or_equal: bool,
) -> Value {
    if a == b {
        return Value::Bool(or_equal);
    }
    match (bv(a), bv(b)) {
        (Some(x), Some(y)) => ordering(
            &x,
            &y,
            width_of(a, manager).unwrap_or(1),
            !unsigned,
            or_equal,
        ),
        _ => Value::Opaque,
    }
}

/// What `root` comes to, in one explicit-stack pass over its DAG, memoized
/// on `memo`.  The memo is a pure function of the term and may be kept
/// across the asks of a goal.
pub(super) fn evaluate(
    root: TermId,
    manager: &TermManager,
    memo: &mut FxHashMap<TermId, Value>,
) -> Value {
    enum Step {
        Enter(TermId),
        Exit(TermId),
    }
    let mut stack = vec![Step::Enter(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Enter(t) => {
                if memo.contains_key(&t) {
                    continue;
                }
                let Some(kind) = manager.get(t).map(|d| d.kind.clone()) else {
                    memo.insert(t, Value::Opaque);
                    continue;
                };
                stack.push(Step::Exit(t));
                for child in get_children(&kind) {
                    if !memo.contains_key(&child) {
                        stack.push(Step::Enter(child));
                    }
                }
            }
            Step::Exit(t) => {
                let value = node_value(t, manager, memo);
                memo.insert(t, value);
            }
        }
    }
    memo.get(&root).cloned().unwrap_or(Value::Opaque)
}

/// Whether the assertion is false on its own.
pub(super) fn refutes(
    term: TermId,
    manager: &TermManager,
    memo: &mut FxHashMap<TermId, Value>,
) -> bool {
    evaluate(term, manager, memo) == Value::Bool(false)
}

/// The ask at the call sites.
impl Solver {
    /// Whether one bit-vector assertion is false on its own ([`refutes`]).
    /// Refute-only adoption, the contract of the `assert_fold` pass at the
    /// call sites: on "no" the original encoding is kept, term for term.
    ///
    /// Not under a proof or a certificate, which must rest on the user's own
    /// assertions.  A term outside the blastable fragment is left alone: the
    /// evaluator knows bit-vectors and Booleans, nothing else.
    pub(super) fn bv_assert_refuted(&mut self, term: TermId, manager: &TermManager) -> bool {
        if !self.config.knobs.bv_assert_refute
            || self.proof.is_some()
            || self.config.certification_mode != crate::solver::CertificationMode::Uncertified
        {
            return false;
        }
        if !super::dispatch_pure_bv::assertion_in_bv_fragment(self, term, manager) {
            return false;
        }
        refutes(term, manager, &mut self.bv_route.assert_ask)
    }
}

#[cfg(test)]
mod tests;
