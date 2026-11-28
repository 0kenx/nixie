//! Term encoding (Tseitin transformation) for the SMT solver

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager, collect_subterms, get_children};
use nixie_core::sort::{SortId, SortKind};
use nixie_sat::{Lit, Var};
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{CheckedAdd, CheckedMul, CheckedSub, One, ToPrimitive, Zero};
use smallvec::SmallVec;

use super::Solver;
use super::trail::TrailOp;
use super::types::{
    ArithConstraintType, Constraint, NamedAssertion, ParsedArithConstraint, Polarity, UnsatCore,
};

/// Narrow an exact `BigRational` to the `Rational64` the tableau's
/// coefficients and bounds live in.  `None` = unrepresentable.
///
/// The `i64::MIN` numerator is deliberately NOT representable: the value
/// itself fits `i64`, but downstream content-addressing and bound moves
/// (`row_key`, strict-inequality direction flips) NEGATE constants, and
/// `-i64::MIN` overflows – a value whose negation does not fit must not
/// enter the fixed-width pipeline through this door (it synthesizes as a
/// wide column instead, whose `to_i64()` is `None` and which the big-const
/// machinery already owns).
#[must_use]
/// Widen a `Rational64` real constant exactly (the exact walker's leaf).
fn exact_real(r: &Rational64) -> BigRational {
    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
}

fn narrow_rational64(r: &BigRational) -> Option<Rational64> {
    let (n, d) = (r.numer().to_i64()?, r.denom().to_i64()?);
    if n == i64::MIN {
        return None;
    }
    Some(Rational64::new(n, d))
}

// The `impl Solver` halves, split out so this file holds the free helpers
// and the module declarations only (issue #64).
mod arith;
mod assert;
mod distinct;
mod term;

mod binder_row;
mod exists_skolem;
pub(crate) mod finite_expand;
mod quant_guard;
mod quant_pipeline;
mod skolem_candidates;
mod track_theory_vars;

/// For an ite whose two branches are numeric constants of an arithmetic
/// sort, return `(max, min)` as terms for the implied domain lemma
/// (`min <= v <= max` when `v` equals one of the branches).  Mixed
/// Int/Real constants are compared through their rational view when
/// i64-representable, else skipped – the lemma is an optimization, never
/// a requirement.
fn const_branch_bounds(t: TermId, e: TermId, manager: &TermManager) -> Option<(TermId, TermId)> {
    use num_rational::Rational64;
    let rat_of = |id: TermId| -> Option<(Rational64, TermId)> {
        match &manager.get(id)?.kind {
            TermKind::IntConst(v) => {
                let r: i64 = v.try_into().ok()?;
                Some((Rational64::from_integer(r), id))
            }
            TermKind::RealConst(r) => Some((*r, id)),
            _ => None,
        }
    };
    let (rt, tt) = rat_of(t)?;
    let (re, te) = rat_of(e)?;
    if rt <= re {
        Some((te, tt)) // (max, min)
    } else {
        Some((tt, te))
    }
}

#[cfg(test)]
mod tests;

/// Whether an `ite` of sort `sort` is [`Solver::eliminate_nonbool_ite`]'s
/// business at all.
///
/// EUF is the theory that treats a non-Bool `ite` as an opaque leaf with no
/// way back to its conditional-equality meaning, so hoisting it out to a
/// fresh, EUF-visible constant is only the *right* fix for a sort EUF
/// actually owns: an uninterpreted sort, or (redundantly but harmlessly,
/// since `arith_axioms.rs` already axiomatises these) `Int`/`Real`.
///
/// `String` joins them, and this is a lesson paid for twice:
///
/// * The ground string path (`solve_ground_string_model`) *does* recurse
///   through `ite` – but only for problems it can certify, and it declines
///   any problem that also mentions a free Boolean / arithmetic variable.
///   In exactly those mixed problems the `ite` then belonged to nobody:
///   the CDCL(T) honesty gate fires only on `Str*` atoms, so a
///   `String`-sorted `ite` reached the search as an EUF-opaque leaf. A
///   `Sat` verdict stayed *sound* (the formula usually is satisfiable) but
///   the model published an unconstrained value for what the `ite`
///   defined – the TLA+ front end's `tcolor' = IF … THEN "black" ELSE
///   tcolor` (`EWD840.tla`) produced a token colour no transition ever
///   assigns, caught only by the front end's independent trace replay.
/// * Eliminating the `ite` leaves plain `=` atoms between strings, which EUF
///   owns and the ground path still evaluates – so pure-string problems
///   lose nothing.
///
/// `BitVec`, `Array` and `FloatingPoint` sorts each have their own
/// theory-specific encoder that recurses through `ite` directly as part of
/// bit-blasting / axiom instantiation / ground solving -- and, critically,
/// some bit-vector operators (`bvsmod`, `bvcomp`, the rotates,
/// `zero_extend`/`sign_extend`) are *desugared into a `BitVec`-sorted `ite`*
/// by the term builder itself, so a real assertion can easily contain one
/// without the user ever writing `ite`. Replacing that `ite` with a fresh
/// opaque variable before the bit-blaster ever sees it deletes the very
/// structure the blaster recurses on: this was caught by
/// `test_bvsmod_symbolic_divisor_operand_unsat` going from correct to a
/// false `sat` (the model no longer matched the operation's reference
/// semantics) the first time this pass ran unconditionally on BitVec.
pub(super) fn needs_ite_elimination(sort: SortId, manager: &TermManager) -> bool {
    if sort == manager.sorts.bool_sort {
        return false;
    }
    match manager.sorts.get(sort) {
        Some(s) => !(s.is_bitvec() || s.is_float() || matches!(s.kind, SortKind::Array { .. })),
        None => false,
    }
}

/// Collect every subterm of `term` reachable *without* descending into a
/// quantifier's bound body (`Forall`/`Exists`).
///
/// `let` is descended into: a `let`-bound name is a fixed alias for its
/// value (there is no per-instantiation variation the way a quantifier's
/// bound variable has), so a non-Bool `ite` under a `let` is exactly as
/// ground as one at the top level and must be hoisted by
/// [`Solver::eliminate_nonbool_ite`] just the same. Stopping at `let`
/// (an earlier, over-conservative reading of "binder") silently dropped
/// the mux axioms for every `ite` inside a wrapping `let` – e.g. the
/// QF_UFIDL `vhard7` instance is one big `(let (...) (and … ite …))`, and
/// skipping its body turned a sound `unknown` into a wrong `sat`. (v0.3.2
/// carries that same wrong `sat`; this is a main-side fix beyond upstream.)
///
/// [`Solver::eliminate_nonbool_ite`] replaces a subterm with a fresh,
/// unbound variable. That is unsound under a *quantifier* binder: a
/// subterm that mentions the bound variable denotes a different value at
/// every instantiation, so one global replacement cannot stand in for all
/// of them. Quantifiers stay opaque here; whatever ground instances MBQI
/// produces from one are handled when *they* are encoded (through
/// [`Solver::encode_nonbool_ite_equality`], which runs on every encoded
/// equality regardless of how it was reached).
///
/// Order is a stable pre-order (children pushed in reverse so they pop
/// left-to-right), matching this crate's other explicit-stack term walks.
pub(super) fn collect_ground_subterms(term: TermId, manager: &TermManager) -> Vec<TermId> {
    use crate::prelude::FxHashSet;
    let mut out = Vec::new();
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        out.push(t);
        let Some(node) = manager.get(t) else {
            continue;
        };
        if matches!(node.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
            continue; // opaque: never descend into a quantifier's scope
        }
        // `Let` is NOT opaque here – see the function doc comment.
        for child in get_children(&node.kind).into_iter().rev() {
            stack.push(child);
        }
    }
    out
}

/// Substitute the purifier's proxy map over `term`, **shielding the
/// element arguments of `bag.count`/`bag.member`/`bag.make`**.
///
/// The numeric-argument purifier proxies constants globally, and a proxy
/// minted in a *later* assert split the count spellings: earlier asserts
/// kept `count(2, b)`, later ones got `count(proxy, b)` – two arithmetic
/// columns with no tie, because the reduction's element-congruence axiom
/// (the only tie; counts are columns, not EUF applications – set member
/// atoms get congruence from the closure, counts do not) was itself
/// rewritten by the same substitution into the tautology
/// `proxy = proxy => count(proxy,b) = count(proxy,b)` and folded away.
/// With element positions never rewritten, every assert spells a bag's
/// counts the same way and no tie is needed. The keep set is exactly the
/// (binder-free, ground) element terms of the bag constructors and
/// probes in `term` – the shield's soundness contract.
fn substitute_keeping_bag_elements(
    root: TermId,
    map: &FxHashMap<TermId, TermId>,
    manager: &mut TermManager,
) -> TermId {
    if map.is_empty() {
        return root;
    }
    let mut keep: FxHashSet<TermId> = FxHashSet::default();
    let mut stack = vec![root];
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some(data) = manager.get(t) else { continue };
        match &data.kind {
            TermKind::BagCount(e, b) | TermKind::BagMember(e, b) => {
                keep.insert(*e);
                stack.push(*b);
            }
            TermKind::BagMake(e, n) => {
                keep.insert(*e);
                stack.push(*n);
            }
            _ => stack.extend(nixie_core::ast::traversal::get_children(&data.kind)),
        }
    }
    manager.substitute_keeping(root, map, &keep)
}

impl Solver {
    /// Arity at and below which `distinct` stays pairwise-encoded.  Z3's
    /// `distinct_max_args` (`euf_internalize.cpp`): 32 – kept for EUF-owned
    /// (uninterpreted) sorts, whose pairwise atoms carry no arithmetic
    /// trichotomy tax and stay cheap at small arity.
    pub(super) const DISTINCT_PAIRWISE_MAX_ARGS: usize = 32;

    /// The pairwise threshold for *arithmetic* sorts (Int/Real).  Measured,
    /// not inherited: nixie's pairwise path pays a trichotomy clause per
    /// pair, and the sweep (see the study) shows the injective map at parity
    /// from n ≈ 4 and strictly ahead from n ≈ 8 on every polarity shape –
    /// free-variable `sat` at n = 28/32 goes 1.6 s/timeout (pairwise)
    /// vs 8 ms (injective), and the negated shapes are orders of magnitude
    /// apart in decisions already at n = 12.  8 sits in the clear win zone
    /// while keeping the atom-minimal pairwise encoding for tiny arities.
    const DISTINCT_NUMERIC_PAIRWISE_MAX_ARGS: usize = 8;
}

/// Encode every bit-vector-sorted subterm of `root` into `bv`, sharing one
/// memo set across calls ([`Solver::blast_bv_circuits_at_base_scope`] and the
/// theory manager's post-resync re-blast both route through here; see the
/// former's docs for why these circuits must exist at the base scope).
pub(super) fn blast_bv_term(
    bv: &mut nixie_theories::bv::BvSolver,
    root: TermId,
    manager: &TermManager,
    encoded: &mut FxHashSet<TermId>,
) {
    for st in nixie_core::ast::traversal::collect_subterms(root, manager) {
        let Some(td) = manager.get(st) else { continue };
        let Some(sort) = manager.sorts.get(td.sort) else {
            continue;
        };
        if !sort.is_bitvec() {
            continue;
        }
        // Bottom-up over the collected set: encode_bv_term_recursive
        // descends children first and skips anything already encoded, so
        // each distinct subterm is wired exactly once.
        super::theory_bv_encode::encode_bv_term_recursive(bv, st, manager, encoded);
    }
}
