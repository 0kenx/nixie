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
//!
//! # The contextual pass (issue #178)
//!
//! The evaluation above is context-free: each atom is decided from its own
//! constants.  A second pass reads a bound from one conjunct into its
//! siblings – z3's `propagate-bv-bounds` (`ast/rewriter/bv_bounds_base.h`,
//! `math/interval/mod_interval.h`), as a decision procedure rather than a
//! simplifier.  An assertion whose Boolean skeleton holds a bound-shaped
//! atom is walked top-down with a scoped context: through an `and` each
//! undecided conjunct is assumed true for the later ones, through an `or`
//! false; a `not` flips a bound; nested conjunctions and disjunctions are
//! flattened as the walk goes.  A bound atom is decided when the context
//! implies it or contradicts it, a Boolean literal when its other polarity
//! is in the context.  The walk answers `true`, `false` or nothing for the
//! whole assertion, and only a decided assertion is adopted; the rest are
//! encoded as they are.  It is fueled: past [`FORMULA_FUEL`] visits it
//! answers nothing.
//!
//! `QF_BV/tacas07/BBB-32` and `rfunit_flat-64` reduce, under this pass, to
//! three conjuncts over a variable `x` and a Boolean `b`: `x = 0`;
//! `(or (not b) (= x 2))`; `(or b (bvult 2 x))`.  With `x = 0` both atoms
//! are false, the disjunctions leave `b` and `(not b)`, and the negated
//! conjunction is `true` – 25 G and 85 G instructions of search, for an
//! answer found before the blast.

use crate::prelude::*;
use nixie_core::ast::bv_fold;
use nixie_core::ast::traversal::get_children;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
#[cfg(test)]
use num_traits::ToPrimitive as _;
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

/// The ask's memo across the assertions of a goal: what each term comes to,
/// and which subtrees hold a bound-shaped atom (only those take the
/// contextual pass).  Both are pure functions of the term, so the memo
/// needs no trailing.
#[derive(Debug, Default)]
pub(super) struct Memo {
    values: FxHashMap<TermId, Value>,
    boundful: FxHashSet<TermId>,
}

impl Memo {
    fn value(&self, term: &TermId) -> Value {
        self.values.get(term).cloned().unwrap_or(Value::Opaque)
    }

    fn bv(&self, term: &TermId) -> BvVal {
        match self.value(term) {
            Value::Bv(v) => v,
            _ => BvVal::Opaque,
        }
    }

    fn is_constant(&self, term: &TermId) -> bool {
        matches!(self.values.get(term), Some(Value::Bv(BvVal::Const(_))))
    }

    /// Whether the term's value is one atom under a unit coefficient plus a
    /// constant – the [`Side::Shift`] shape – without building it.
    fn is_shifted_atom(&self, term: &TermId) -> bool {
        match self.values.get(term) {
            Some(Value::Bv(BvVal::Atom)) => true,
            Some(Value::Bv(BvVal::Poly(poly))) => {
                let mut atom = false;
                poly.iter().all(|m| {
                    if m.factors.is_empty() {
                        true
                    } else if !atom && m.coeff.is_one() && m.factors.len() == 1 {
                        atom = true;
                        true
                    } else {
                        false
                    }
                })
            }
            _ => false,
        }
    }
}

/// What `root` comes to, in one explicit-stack pass over its DAG, memoized
/// on `memo`.
pub(super) fn evaluate(root: TermId, manager: &TermManager, memo: &mut Memo) -> Value {
    enum Step {
        Enter(TermId),
        Exit(TermId),
    }
    let mut stack = vec![Step::Enter(root)];
    while let Some(step) = stack.pop() {
        match step {
            Step::Enter(t) => {
                if memo.values.contains_key(&t) {
                    continue;
                }
                let Some(kind) = manager.get(t).map(|d| d.kind.clone()) else {
                    memo.values.insert(t, Value::Opaque);
                    continue;
                };
                stack.push(Step::Exit(t));
                for child in get_children(&kind) {
                    if !memo.values.contains_key(&child) {
                        stack.push(Step::Enter(child));
                    }
                }
            }
            Step::Exit(t) => {
                let value = node_value(t, manager, &memo.values);
                memo.values.insert(t, value);
                // Bound-shaped: a comparison or equality with a constant on
                // one side and an atom (plus a constant) on the other – a
                // shape test, not the bound itself – or any child that is.
                let boundful = match manager.get(t).map(|d| &d.kind) {
                    Some(
                        kind @ (TermKind::Eq(..)
                        | TermKind::BvUlt(..)
                        | TermKind::BvUle(..)
                        | TermKind::BvSlt(..)
                        | TermKind::BvSle(..)),
                    ) => {
                        let (a, b) = sides(kind);
                        (memo.is_constant(&a) && memo.is_shifted_atom(&b))
                            || (memo.is_constant(&b) && memo.is_shifted_atom(&a))
                            || get_children(kind).iter().any(|c| memo.boundful.contains(c))
                    }
                    Some(kind) => get_children(kind).iter().any(|c| memo.boundful.contains(c)),
                    None => false,
                };
                if boundful {
                    memo.boundful.insert(t);
                }
            }
        }
    }
    memo.value(&root)
}

/// The two sides of a comparison or equality.
fn sides(kind: &TermKind) -> (TermId, TermId) {
    match kind {
        TermKind::Eq(a, b)
        | TermKind::BvUlt(a, b)
        | TermKind::BvUle(a, b)
        | TermKind::BvSlt(a, b)
        | TermKind::BvSle(a, b) => (*a, *b),
        _ => unreachable!("a comparison"),
    }
}

/// Whether the assertion is decided on its own: `Some(true)` when it is a
/// tautology by these passes, `Some(false)` when it is refuted.
pub(super) fn decide(term: TermId, manager: &TermManager, memo: &mut Memo) -> Option<bool> {
    let value = evaluate(term, manager, memo);
    match value {
        Value::Bool(b) => return Some(b),
        Value::Opaque => {}
        _ => return None,
    }
    if !memo.boundful.contains(&term) {
        return None;
    }
    let mut walk = Walk {
        manager,
        memo,
        bounds: FxHashMap::default(),
        undo: Vec::new(),
        lits: FxHashMap::default(),
        fuel: FORMULA_FUEL,
        depth: 0,
    };
    match walk.formula(term, true) {
        Res::T => Some(true),
        Res::F => Some(false),
        Res::U(_) => None,
    }
}

/// Visits the contextual walk may make over one assertion; past it the
/// assertion is left alone.  `BBB-32`'s 3,450 conjuncts take about 20,000.
const FORMULA_FUEL: u32 = 100_000;

/// Alternation depth the walk descends to; a deeper assertion is left alone.
const FORMULA_DEPTH: u32 = 200;

/// An interval over ℤ/2ʷ (z3's `mod_interval.h`): the values `lo..=2ʷ−1`
/// and `0..=hi` when `lo > hi`, else `lo..=hi`.  The empty set is `None`
/// around it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Interval {
    lo: BigInt,
    hi: BigInt,
    width: u32,
}

impl Interval {
    fn max(width: u32) -> BigInt {
        (BigInt::one() << width as usize) - BigInt::one()
    }

    fn full(width: u32) -> Self {
        Self {
            lo: BigInt::zero(),
            hi: Self::max(width),
            width,
        }
    }

    /// `lo..=hi` in ℤ/2ʷ, `[l, l−1]` being everything.
    fn new(lo: BigInt, hi: BigInt, width: u32) -> Self {
        if lo > hi && lo == &hi + BigInt::one() {
            return Self::full(width);
        }
        Self { lo, hi, width }
    }

    fn is_full(&self) -> bool {
        self.lo.is_zero() && self.hi == Self::max(self.width)
    }

    fn is_wrapped(&self) -> bool {
        self.lo > self.hi
    }

    fn is_singleton(&self) -> bool {
        self.lo == self.hi
    }

    /// The values in the interval (tests compare against the arithmetic).
    #[cfg(test)]
    fn members(&self) -> Vec<BigInt> {
        let max = Self::max(self.width);
        let mut out = Vec::new();
        for v in 0..=max.to_u64().expect("small") {
            if self.contains(&BigInt::from(v)) {
                out.push(BigInt::from(v));
            }
        }
        out
    }

    #[cfg(test)]
    fn contains(&self, v: &BigInt) -> bool {
        if self.is_wrapped() {
            v >= &self.lo || v <= &self.hi
        } else {
            v >= &self.lo && v <= &self.hi
        }
    }

    /// Whether every value of `self` is a value of `b`.  Exact, range by
    /// range: an intersection is not ([`Self::intersect`]).
    fn implies(&self, b: &Self) -> bool {
        if b.is_full() {
            return true;
        }
        let inside = |l: &BigInt, h: &BigInt| {
            if b.is_wrapped() {
                h <= &b.hi || l >= &b.lo
            } else {
                l >= &b.lo && h <= &b.hi
            }
        };
        if self.is_wrapped() {
            inside(&self.lo, &Self::max(self.width)) && inside(&BigInt::zero(), &self.hi)
        } else {
            inside(&self.lo, &self.hi)
        }
    }

    /// The values in both, `None` when there are none.  Read as the ranges
    /// it stands for and intersected piece by piece.
    ///
    /// The intersection of two of these sets is not always one of them
    /// (`[0,2] ∩ [2,0]` over eight values is `{0,2}`), so when the pieces do
    /// not join, the answer is the smallest range holding them all – a
    /// sound over-approximation, where z3's case analysis returns the
    /// whole of the wrapped operand.  Emptiness, which refutation rests on,
    /// is exact either way.
    fn intersect(&self, b: &Self) -> Option<Self> {
        if self.is_full() || self == b {
            return Some(b.clone());
        }
        if b.is_full() {
            return Some(self.clone());
        }
        let max = Self::max(self.width);
        let ranges = |iv: &Self| {
            if iv.is_wrapped() {
                vec![
                    (iv.lo.clone(), max.clone()),
                    (BigInt::zero(), iv.hi.clone()),
                ]
            } else {
                vec![(iv.lo.clone(), iv.hi.clone())]
            }
        };
        let mut pieces: Vec<(BigInt, BigInt)> = Vec::new();
        let mine = ranges(self);
        let theirs = ranges(b);
        for (l1, h1) in &mine {
            for (l2, h2) in &theirs {
                let (l, h) = (core::cmp::max(l1, l2), core::cmp::min(h1, h2));
                if l <= h {
                    pieces.push((l.clone(), h.clone()));
                }
            }
        }
        // Pieces that touch or overlap are one range.
        pieces.sort();
        let mut merged: Vec<(BigInt, BigInt)> = Vec::new();
        for (l, h) in pieces {
            match merged.last_mut() {
                Some(last) if l <= &last.1 + BigInt::one() => {
                    last.1 = core::cmp::max(last.1.clone(), h)
                }
                _ => merged.push((l, h)),
            }
        }
        // The smallest range holding every piece: straight across from the
        // first, or round the cycle from any later one back to the one
        // before it.
        let size = |iv: &Self| -> BigInt {
            if iv.is_wrapped() {
                (&max - &iv.lo) + &iv.hi + BigInt::from(2)
            } else {
                &iv.hi - &iv.lo + BigInt::one()
            }
        };
        let n = merged.len();
        (0..n)
            .map(|i| {
                if i == 0 {
                    Self::new(merged[0].0.clone(), merged[n - 1].1.clone(), self.width)
                } else {
                    Self::new(merged[i].0.clone(), merged[i - 1].1.clone(), self.width)
                }
            })
            .min_by_key(size)
    }

    /// The values outside, `None` when there are none.
    fn negate(&self) -> Option<Self> {
        if self.is_full() {
            return None;
        }
        let max = Self::max(self.width);
        Some(if self.lo.is_zero() {
            Self::new(self.hi.clone() + BigInt::one(), max, self.width)
        } else if self.hi == max {
            Self::new(BigInt::zero(), &self.lo - BigInt::one(), self.width)
        } else {
            Self::new(
                self.hi.clone() + BigInt::one(),
                &self.lo - BigInt::one(),
                self.width,
            )
        })
    }
}

/// What a comparison says about one expression, read positively: nothing,
/// the empty set (the atom is false), or an interval for a key.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Bound {
    Empty,
    Is(TermId, Interval),
}

/// One side of a comparison as the bounds read it.
#[derive(Debug, Clone)]
enum Side {
    Const(BigInt),
    /// An atom plus a constant (the atom itself for `k = 0`).
    Shift(TermId, BigInt),
    Other,
}

/// The side `term`, whose value is `v`.
fn side(v: &BvVal, term: &TermId) -> Side {
    match v {
        BvVal::Const(c) => Side::Const(c.clone()),
        BvVal::Atom => Side::Shift(*term, BigInt::zero()),
        BvVal::Poly(poly) => {
            // One atom under a unit coefficient, and a constant.
            let (mut key, mut k) = (None, BigInt::zero());
            for m in poly {
                if m.factors.is_empty() {
                    k = m.coeff.clone();
                } else if m.coeff.is_one() && m.factors.len() == 1 && key.is_none() {
                    key = Some(m.factors[0]);
                } else {
                    return Side::Other;
                }
            }
            key.map_or(Side::Other, |t| Side::Shift(t, k))
        }
        BvVal::Opaque => Side::Other,
    }
}

/// `kind` over sides `a` and `b`, read positively, as a bound.  `None` when
/// it says nothing about a single expression.  The strict forms are the
/// negations of the non-strict ones.  All arithmetic is in ℤ/2ʷ: the
/// comparison reads as a range for the side `x + k`, shifted by `−k` for
/// `x`.
fn classify(kind: &TermKind, a: &Side, b: &Side, width: u32) -> Option<Bound> {
    let m = modulus(width);
    let wrap = |v: BigInt| ((v % &m) + &m) % &m;
    // The range of a value `v` under each half of an order comparison.
    let le = |c: &BigInt| Interval::new(BigInt::zero(), c.clone(), width); // v ≤u c
    let ge = |c: &BigInt| Interval::new(c.clone(), &m - BigInt::one(), width); // c ≤u v
    let half = &m >> 1u32;
    let sle = |c: &BigInt| Interval::new(half.clone(), wrap(c.clone()), width); // v ≤s c
    let sge = |c: &BigInt| Interval::new(wrap(c.clone()), &half - BigInt::one(), width); // c ≤s v
    let strict = matches!(kind, TermKind::BvUlt(..) | TermKind::BvSlt(..));
    // The range for `v + k` under the comparison, and the atom behind `v`.
    let (range, x, k): (Option<Interval>, &TermId, &BigInt) = match (kind, a, b) {
        (TermKind::BvUle(..) | TermKind::BvUlt(..), Side::Shift(x, k), Side::Const(c)) => (
            Some(if strict { ge(c).negate() } else { Some(le(c)) }).flatten(),
            x,
            k,
        ),
        (TermKind::BvUle(..) | TermKind::BvUlt(..), Side::Const(c), Side::Shift(x, k)) => (
            Some(if strict { le(c).negate() } else { Some(ge(c)) }).flatten(),
            x,
            k,
        ),
        (TermKind::BvSle(..) | TermKind::BvSlt(..), Side::Shift(x, k), Side::Const(c)) => (
            Some(if strict {
                sge(c).negate()
            } else {
                Some(sle(c))
            })
            .flatten(),
            x,
            k,
        ),
        (TermKind::BvSle(..) | TermKind::BvSlt(..), Side::Const(c), Side::Shift(x, k)) => (
            Some(if strict {
                sle(c).negate()
            } else {
                Some(sge(c))
            })
            .flatten(),
            x,
            k,
        ),
        (TermKind::Eq(..), Side::Shift(x, k), Side::Const(c))
        | (TermKind::Eq(..), Side::Const(c), Side::Shift(x, k)) => {
            (Some(Interval::new(c.clone(), c.clone(), width)), x, k)
        }
        _ => return None,
    };
    Some(match range {
        // The negation of everything is nothing.
        None => Bound::Empty,
        Some(range) => Bound::Is(
            *x,
            Interval::new(wrap(range.lo - k), wrap(range.hi - k), width),
        ),
    })
}

/// What a formula comes to under the context.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Res {
    T,
    F,
    /// Undecided; an equivalent single literal when the simplified formula
    /// is one (`(or p p)` is `p`), for the context of its siblings.
    U(Option<(TermId, bool)>),
}

enum Undo {
    Bound(TermId, Option<Interval>),
    Lit(TermId, Option<bool>),
}

/// The contextual walk over one assertion.
struct Walk<'a> {
    manager: &'a TermManager,
    memo: &'a Memo,
    /// What each expression is known to lie in.
    bounds: FxHashMap<TermId, Interval>,
    /// What each Boolean atom is known to be.
    lits: FxHashMap<TermId, bool>,
    undo: Vec<Undo>,
    fuel: u32,
    depth: u32,
}

impl<'a> Walk<'a> {
    fn kind(&self, t: TermId) -> Option<&'a TermKind> {
        self.manager.get(t).map(|d| &d.kind)
    }

    fn mark(&self) -> usize {
        self.undo.len()
    }

    fn pop(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop() {
                // The loop condition keeps the stack above the mark.
                None => unreachable!("above the mark"),
                Some(Undo::Bound(t, old)) => match old {
                    Some(iv) => {
                        self.bounds.insert(t, iv);
                    }
                    None => {
                        self.bounds.remove(&t);
                    }
                },
                Some(Undo::Lit(t, old)) => match old {
                    Some(v) => {
                        self.lits.insert(t, v);
                    }
                    None => {
                        self.lits.remove(&t);
                    }
                },
            }
        }
    }

    /// The value of a bit-vector term under the context: the context-free
    /// one, a singleton bound, a polynomial with its bounded atoms read as
    /// their constants, an `ite` whose condition the context has decided.
    fn ctx_value(&self, t: TermId, depth: u32) -> BvVal {
        nixie_core::stack_guard!(BvVal::Opaque);
        let base = self.memo.bv(&t);
        match &base {
            BvVal::Const(_) | BvVal::Opaque => return base,
            BvVal::Atom | BvVal::Poly(_) => {}
        }
        if let Some(iv) = self.bounds.get(&t)
            && iv.is_singleton()
        {
            return BvVal::Const(iv.lo.clone());
        }
        if let Some(TermKind::Ite(c, a, b)) = self.kind(t)
            && depth < 8
            && let Some(v) = self.lits.get(c)
        {
            return self.ctx_value(if *v { *a } else { *b }, depth + 1);
        }
        if let BvVal::Poly(poly) = &base {
            let mut out = Vec::with_capacity(poly.len());
            for m in poly {
                match m.factors.as_slice() {
                    [] => out.push(m.clone()),
                    [f] if m.coeff.is_one()
                        && self.bounds.get(f).is_some_and(Interval::is_singleton) =>
                    {
                        let c = &self.bounds[f].lo;
                        out.push(Mono {
                            coeff: c.clone(),
                            factors: Vec::new(),
                        });
                    }
                    _ => out.push(m.clone()),
                }
            }
            let out = canonical_poly(out, &modulus(width_of(&t, self.manager).unwrap_or(1)));
            return match out.as_slice() {
                [] => BvVal::Const(BigInt::zero()),
                [m] if m.factors.is_empty() => BvVal::Const(m.coeff.clone()),
                _ => BvVal::Poly(out),
            };
        }
        base
    }

    /// The comparison or equality `t` under the context, when both sides
    /// have come to constants.
    fn ctx_decided(&self, t: TermId) -> Option<bool> {
        let kind = self.kind(t)?;
        match kind {
            TermKind::Eq(..)
            | TermKind::BvUlt(..)
            | TermKind::BvUle(..)
            | TermKind::BvSlt(..)
            | TermKind::BvSle(..) => {}
            _ => return None,
        }
        let (a, b) = sides(kind);
        let width = width_of(&a, self.manager)?;
        let (va, vb) = (self.ctx_value(a, 0), self.ctx_value(b, 0));
        if va.constant().is_none() || vb.constant().is_none() {
            return None;
        }
        // Two constants: the comparison is the arithmetic.
        Some(match kind {
            TermKind::Eq(..) => match equality((va, &a), (vb, &b), width) {
                Value::Bool(v) => v,
                _ => unreachable!("constants compare"),
            },
            TermKind::BvUlt(..) => ordering(&va, &vb, width, false, false) == Value::Bool(true),
            TermKind::BvUle(..) => ordering(&va, &vb, width, false, true) == Value::Bool(true),
            TermKind::BvSlt(..) => ordering(&va, &vb, width, true, false) == Value::Bool(true),
            TermKind::BvSle(..) => ordering(&va, &vb, width, true, true) == Value::Bool(true),
            _ => unreachable!("a comparison"),
        })
    }

    /// The positive atom `t` as a bound, read under the context.
    fn bound_of(&self, t: TermId) -> Option<Bound> {
        let kind = self.kind(t)?;
        if let TermKind::Eq(a, b) = kind {
            // `(= (extract w−1 lo y) 0)`: the top bits of `y` are zero.
            for (x, z) in [(a, b), (b, a)] {
                if let Some(TermKind::BvExtract { high, low, arg }) = self.kind(*x)
                    && matches!(self.ctx_value(*z, 0).constant(), Some(c) if c.is_zero())
                    && width_of(arg, self.manager) == Some(high + 1)
                {
                    return Some(Bound::Is(
                        *arg,
                        Interval::new(BigInt::zero(), modulus(*low) - BigInt::one(), *high + 1),
                    ));
                }
            }
        }
        match kind {
            TermKind::Eq(..)
            | TermKind::BvUlt(..)
            | TermKind::BvUle(..)
            | TermKind::BvSlt(..)
            | TermKind::BvSle(..) => {}
            _ => return None,
        }
        let (a, b) = sides(kind);
        let width = width_of(&a, self.manager)?;
        classify(
            kind,
            &side(&self.ctx_value(a, 0), &a),
            &side(&self.ctx_value(b, 0), &b),
            width,
        )
    }

    /// Assume the literal `r` with polarity `s` in the context.  `false`
    /// when the context already says otherwise.
    fn assume(&mut self, r: TermId, s: bool) -> bool {
        match self.bound_of(r) {
            Some(Bound::Empty) => !s,
            Some(Bound::Is(key, iv)) => {
                let iv = match if s { Some(iv) } else { iv.negate() } {
                    Some(iv) => iv,
                    None => return false,
                };
                let old = self.bounds.get(&key).cloned();
                let next = match &old {
                    None => Some(iv),
                    Some(ctx) => ctx.intersect(&iv),
                };
                match next {
                    None => false,
                    Some(next) => {
                        if old.as_ref() != Some(&next) {
                            self.undo.push(Undo::Bound(key, old));
                            self.bounds.insert(key, next);
                        }
                        true
                    }
                }
            }
            None => match self.kind(r) {
                // A Boolean atom: recorded by identity.
                Some(
                    TermKind::Var(_)
                    | TermKind::BvUlt(..)
                    | TermKind::BvUle(..)
                    | TermKind::BvSlt(..)
                    | TermKind::BvSle(..)
                    | TermKind::Eq(..),
                ) if width_of(&r, self.manager).is_none() => {
                    let old = self.lits.get(&r).copied();
                    if old == Some(!s) {
                        return false;
                    }
                    if old.is_none() {
                        self.undo.push(Undo::Lit(r, None));
                        self.lits.insert(r, s);
                    }
                    true
                }
                _ => true,
            },
        }
    }

    /// Assume the literal for its siblings, under the polarity a junction
    /// gives it: a conjunct as it is, a disjunct negated.
    fn assume_arg(&mut self, residual: Option<(TermId, bool)>, is_and: bool) -> bool {
        match residual {
            Some((r, s)) => self.assume(r, s == is_and),
            None => true,
        }
    }

    /// The literal `t` under polarity `s` (read negatively when `false`).
    fn formula(&mut self, t: TermId, s: bool) -> Res {
        nixie_core::stack_guard!(Res::U(None));
        if self.fuel == 0 || self.depth >= FORMULA_DEPTH {
            return Res::U(None);
        }
        self.fuel -= 1;
        if let Value::Bool(b) = self.memo.value(&t) {
            return if b == s { Res::T } else { Res::F };
        }
        let Some(kind) = self.kind(t) else {
            return Res::U(None);
        };
        match kind {
            TermKind::Not(a) => self.formula(*a, !s),
            TermKind::And(_) | TermKind::Or(_) => {
                let is_and = matches!(kind, TermKind::And(_)) == s;
                let lits = self.flatten(t, s, is_and);
                self.junction(lits, is_and)
            }
            // `(=> a b)` is `(or (not a) b)`.
            TermKind::Implies(a, b) => {
                if s {
                    self.junction(vec![(*a, false), (*b, true)], false)
                } else {
                    self.junction(vec![(*a, true), (*b, false)], true)
                }
            }
            TermKind::Ite(c, a, b) => self.ite(*c, *a, *b, s),
            // `¬(a ⊕ b)` is `a ⊕ ¬b`: the polarity goes on one operand.
            TermKind::Xor(a, b) => match (self.formula(*a, true), self.formula(*b, s)) {
                (Res::T, Res::F) | (Res::F, Res::T) => Res::T,
                (Res::T, Res::T) | (Res::F, Res::F) => Res::F,
                _ => Res::U(None),
            },
            _ => self.atom(t, s),
        }
    }

    /// The literals of a junction, nested conjunctions and disjunctions of
    /// the same mode spliced in: `(and a (and b c))` is three conjuncts.
    /// Explicit-stack: `BBB-32`'s conjunction nests 3,450 deep.
    fn flatten(&mut self, root: TermId, s: bool, is_and: bool) -> Vec<(TermId, bool)> {
        let mut out = Vec::new();
        let mut stack = vec![(root, s)];
        while let Some((t, s)) = stack.pop() {
            if self.fuel == 0 {
                out.push((t, s));
                continue;
            }
            self.fuel -= 1;
            match self.kind(t) {
                Some(TermKind::And(args)) if s == is_and => {
                    stack.extend(args.iter().rev().map(|a| (*a, s)));
                }
                Some(TermKind::Or(args)) if s != is_and => {
                    stack.extend(args.iter().rev().map(|a| (*a, s)));
                }
                _ => out.push((t, s)),
            }
        }
        out
    }

    /// A conjunction (`is_and`) or a disjunction of literals, each read
    /// under its siblings: forward, then backward, as z3's `ctx_simplify`
    /// does.  A conjunct decided false makes a conjunction false, a
    /// disjunct decided true makes a disjunction true; the decided rest
    /// drops out, which preserves the formula.
    fn junction(&mut self, lits: Vec<(TermId, bool)>, is_and: bool) -> Res {
        nixie_core::stack_guard!(Res::U(None));
        self.depth += 1;
        let mark = self.mark();
        let n = lits.len();
        let mut kept: Vec<Option<Option<(TermId, bool)>>> = vec![None; n];
        // Forward.
        for (i, (t, s)) in lits.iter().enumerate() {
            let r = self.formula(*t, *s);
            if Self::decides(r, is_and) {
                self.pop(mark);
                self.depth -= 1;
                return if is_and { Res::F } else { Res::T };
            }
            if let Res::U(residual) = r {
                // z3 assumes an argument only for those after it.
                if i + 1 < n && !self.assume_arg(residual, is_and) {
                    self.pop(mark);
                    self.depth -= 1;
                    return if is_and { Res::F } else { Res::T };
                }
                kept[i] = Some(residual);
            }
        }
        self.pop(mark);
        // Backward, with the later ones assumed.
        let mut survivors: Vec<(TermId, bool, Option<(TermId, bool)>)> = Vec::new();
        for i in (0..n).rev() {
            if kept[i].is_some() {
                let (t, s) = lits[i];
                let r = self.formula(t, s);
                if Self::decides(r, is_and) {
                    self.pop(mark);
                    self.depth -= 1;
                    return if is_and { Res::F } else { Res::T };
                }
                if let Res::U(residual) = r {
                    if !survivors.is_empty() && !self.assume_arg(residual, is_and) {
                        self.pop(mark);
                        self.depth -= 1;
                        return if is_and { Res::F } else { Res::T };
                    }
                    survivors.push((t, s, residual));
                }
            }
        }
        self.pop(mark);
        self.depth -= 1;
        // What is left is the junction, and a single survivor is the junction.
        if survivors.is_empty() {
            if is_and { Res::T } else { Res::F }
        } else if let [(.., residual)] = survivors.as_slice() {
            Res::U(*residual)
        } else {
            Res::U(None)
        }
    }

    /// Whether a reading ends the junction.
    fn decides(r: Res, is_and: bool) -> bool {
        matches!(r, Res::F) == is_and && matches!(r, Res::T | Res::F)
    }

    /// `(ite c a b)` under polarity `s`: a branch under its guard assumed.
    fn ite(&mut self, c: TermId, a: TermId, b: TermId, s: bool) -> Res {
        nixie_core::stack_guard!(Res::U(None));
        if let Value::Bool(v) = self.memo.value(&c) {
            return self.formula(if v { a } else { b }, s);
        }
        if let Some(v) = self.lits.get(&c) {
            return self.formula(if *v { a } else { b }, s);
        }
        self.depth += 1;
        let mark = self.mark();
        // `a` under `c`.
        let a_under_c = self.assume(c, true);
        let ra = if a_under_c {
            self.formula(a, s)
        } else {
            Res::U(None)
        };
        self.pop(mark);
        if !a_under_c {
            self.depth -= 1;
            return self.formula(b, s);
        }
        // `b` under `(not c)`.
        let b_under_not_c = self.assume(c, false);
        let rb = if b_under_not_c {
            self.formula(b, s)
        } else {
            Res::U(None)
        };
        self.pop(mark);
        self.depth -= 1;
        if !b_under_not_c {
            return ra;
        }
        match (ra, rb) {
            (Res::T, Res::T) => Res::T,
            (Res::F, Res::F) => Res::F,
            (Res::U(Some(l)), Res::U(Some(r))) if l == r => Res::U(Some(l)),
            _ => Res::U(None),
        }
    }

    /// An atom under polarity `s`: a literal the context knows, a
    /// comparison of two constants under the context, or a bound.
    fn atom(&mut self, t: TermId, s: bool) -> Res {
        if let Some(v) = self.lits.get(&t) {
            return if *v == s { Res::T } else { Res::F };
        }
        if let Some(v) = self.ctx_decided(t) {
            return if v == s { Res::T } else { Res::F };
        }
        match self.bound_of(t) {
            Some(Bound::Empty) => {
                if s {
                    Res::F
                } else {
                    Res::T
                }
            }
            Some(Bound::Is(key, iv)) => {
                let effective = if s { Some(iv) } else { iv.negate() };
                match effective {
                    // The negation of everything is nothing.
                    None => Res::F,
                    Some(iv) if iv.is_full() => Res::T,
                    Some(iv) => match self.bounds.get(&key) {
                        None => Res::U(Some((t, s))),
                        Some(ctx) if ctx.implies(&iv) => Res::T,
                        Some(ctx) if ctx.intersect(&iv).is_none() => Res::F,
                        Some(_) => Res::U(Some((t, s))),
                    },
                }
            }
            None => Res::U(Some((t, s))),
        }
    }
}

/// The ask at the call sites.
impl Solver {
    /// Whether one bit-vector assertion is decided on its own ([`decide`]).
    /// Decide-only adoption, the contract of the `assert_fold` pass at the
    /// call sites: on "nothing" the original encoding is kept, term for term.
    ///
    /// Not under a proof or a certificate, which must rest on the user's own
    /// assertions.  A term outside the blastable fragment is left alone: the
    /// evaluator knows bit-vectors and Booleans, nothing else.
    pub(super) fn bv_assert_decided(
        &mut self,
        term: TermId,
        manager: &TermManager,
    ) -> Option<bool> {
        if !self.config.knobs.bv_assert_ask
            || self.proof.is_some()
            || self.config.certification_mode != crate::solver::CertificationMode::Uncertified
        {
            return None;
        }
        if !super::dispatch_pure_bv::assertion_in_bv_fragment(self, term, manager) {
            return None;
        }
        let decided = decide(term, manager, &mut self.bv_route.assert_ask);
        // Diagnostic sidecar: `NIXIE_BV_DUMP_ASK=<path>` writes each decided
        // assertion to its own file, to be checked against a reference.
        #[cfg(feature = "std")]
        if let (Some(path), Some(decided)) = (crate::diagnostics::diag().bv_dump_ask, decided) {
            use std::fmt::Write as _;
            self.bv_route.assert_ask_dumped += 1;
            let printer = nixie_core::smtlib::Printer::new(manager);
            let mut out = format!("; decided {decided}\n(set-logic QF_BV)\n");
            let mut vars: Vec<_> = nixie_core::ast::traversal::collect_free_vars(term, manager)
                .into_iter()
                .filter(|v| {
                    manager
                        .get(*v)
                        .is_some_and(|d| matches!(d.kind, TermKind::Var(_)))
                })
                .collect();
            vars.sort();
            for v in vars {
                let Some(data) = manager.get(v) else {
                    continue;
                };
                let _ = writeln!(
                    out,
                    "(declare-fun {} () {})",
                    printer.print_term(v),
                    printer.print_sort(data.sort)
                );
            }
            let _ = writeln!(out, "(assert {})", printer.print_term(term));
            let _ = std::fs::write(
                format!("{path}.{}.smt2", self.bv_route.assert_ask_dumped),
                out,
            );
        }
        decided
    }
}

#[cfg(test)]
mod tests;
