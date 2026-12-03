//! [`alpha_equivalent`]: term comparison up to renaming of bound variables.
//!
//! Structurally this mirrors `structural.rs` exactly -- same outer-match-on-
//! `lt.kind`-with-no-wildcard discipline, same `core::mem::discriminant`
//! guard on every grouped arm, same shared [`super::shape`] helpers for
//! extracting a same-shaped payload back out of `rt.kind` -- so see that
//! file's module docs for why the match is shaped this way. The differences
//! are confined to exactly the places alpha-equivalence itself differs from
//! plain structural equality: the `Var` arm consults [`AlphaEnv`] instead of
//! comparing raw names, and the four binder kinds (`Forall`/`Exists`/`Let`/
//! `Match`) *populate* that environment before descending into whatever they
//! scope, instead of requiring an exact name match.
//!
//! ## The bound-variable correspondence: what was broken, and the fix
//!
//! Before this fix, `alpha_equivalent` built an `env` map, cloned it down the
//! walk exactly as documented below, and **never inserted anything into it**:
//! no binder arm ever recorded a `lhs_name -> rhs_name` correspondence, so the
//! `Var` arm's lookup always missed and fell back to comparing raw `TermId`s
//! -- which, having already failed the `l == r` fast path to even reach this
//! point, was always `false`. The function's own doc example --
//! `(forall ((x Int)) (> x 0))` vs `(forall ((y Int)) (> y 0))` -- therefore
//! returned `false`, contrary to what "alpha-equivalent" means. [`AlphaEnv`]
//! is the fix: every binder arm now inserts its bound-variable correspondence
//! into a scoped copy of the environment before pushing whatever it scopes,
//! and the `Var` arm consults it.
//!
//! ## Why the environment is keyed by `Spur`, not `TermId`
//!
//! A `Forall`/`Exists`'s `vars: SmallVec<[(Spur, SortId); 2]>` gives a bound
//! variable's *name* and *sort* directly, but not the `TermId` of its
//! occurrences inside `body` -- getting that would mean asking `TermManager`
//! to look up (or, worse, intern) a `Var(name, sort)` term, which needs
//! `&mut TermManager` and this function only has `&TermManager`. It also
//! isn't needed: sort-correctness for *every* pair popped off the stack,
//! `Var` occurrences included, is already guaranteed generically by this
//! function's `lt.sort != rt.sort => return false` check before the `match`
//! ever runs, so the environment only has to track *names*, and a bound
//! variable's name is available directly from `vars`/`bindings` without any
//! manager lookup at all.
//!
//! ## Why the correspondence must be checked in *both* directions
//!
//! `env.fwd` alone (`lhs_name -> rhs_name`) is not enough: nothing would stop
//! two *different* still-in-scope lhs names from both mapping to the same rhs
//! name (e.g. an outer binder's `x -> y` surviving, unshadowed, into an inner
//! binder that independently maps a fresh `q -> y` too), which would wrongly
//! let two distinct lhs variables both compare equal to the same rhs
//! variable. `AlphaEnv::corresponds` therefore also maintains `rev`
//! (`rhs_name -> lhs_name`) in lockstep and requires *both* directions to
//! agree. Concretely, this rejects e.g.
//! `(forall ((x Int)) (forall ((q Int)) (= x q)))` vs
//! `(forall ((y Int)) (forall ((y Int)) (= y y)))`: naively, both `x` and `q`
//! would appear to correspond to `y` (the inner `y` shadows the outer one on
//! the rhs but the lhs has two genuinely distinct names), but `rev.get(y)`
//! reflects only the *most recent* binder (`q -> y`), so checking `x`'s
//! occurrence against it correctly fails (`rev.get(y) == Some(q) != x`) --
//! see `tests.rs` for this exact case pinned as a regression test. Both
//! `fwd` and `rev` use `BTreeMap`, not `FxHashMap`: `BTreeMap::insert`
//! overwrites on a repeated key (exactly the "innermost binder wins"
//! shadowing semantics a fresh binder needs, with no extra bookkeeping), and
//! `BTreeMap<Spur, Spur>` implements `Hash` (unlike `HashMap`, whose
//! unordered iteration cannot be hashed deterministically) because it always
//! iterates in sorted-key order -- which is exactly what lets `AlphaEnv`
//! itself be used as part of the `visited` cycle-guard's key below.
//!
//! ## Why the `visited` cycle-guard must be keyed on the environment too
//!
//! The module docs one level up (`super`, i.e. `equality/mod.rs`) explain why
//! memoizing "this `(TermId, TermId)` pair already concluded equal" is sound
//! for `structurally_equal`, where the answer for a given pair of ids can
//! never depend on anything outside those two subtrees. That argument
//! **stops applying** here, because once `Var` consults `env`, the answer for
//! the very same `(l, r)` pair of ids can legitimately differ depending on
//! what correspondence is in scope when it is reached -- and hash-consing
//! means the identical `(l, r)` pair genuinely can recur under two different
//! environments in one call (a shared sub-DAG referenced from two sibling
//! binders that establish different correspondences). Concretely:
//!
//! ```text
//! lhs: (and (forall ((x Int)) (= x w)) (forall ((z Int)) (= x w)))
//! rhs: (and (forall ((p Int)) (= p w)) (forall ((q Int)) (= p w)))
//! ```
//!
//! The first conjuncts bind `x <-> p` and correctly compare `(= x w)` against
//! `(= p w)` as equal. The *second* conjuncts' bodies are `(= x w)` (lhs,
//! `x` free relative to the vacuous `z`-binder) and `(= p w)` (rhs, `p` free
//! relative to the vacuous `q`-binder) -- **the exact same `(TermId, TermId)`
//! pair as the first conjuncts' bodies**, since hash-consing gives identical
//! subterms identical ids. But here `x` and `p` are *not* in any binder's
//! scope (`z <-> q`'s correspondence doesn't relate to them at all), so `x`
//! and `p` must be compared as free variables and correctly found unequal
//! (different raw names). A `(TermId, TermId)`-only `visited` set would have
//! already marked this exact pair "equal" while processing the first
//! conjunct and would skip re-checking it here, making the whole call
//! wrongly return `true` for two formulas that are not alpha-equivalent (the
//! lhs depends on free variable `x`, the rhs on the unrelated free variable
//! `p`). `visited` here is therefore keyed on `(TermId, TermId, AlphaEnv)`,
//! not just the id pair, closing exactly this gap; see `tests.rs` for this
//! example pinned as a regression test that fails without the environment in
//! the key.

use super::walk::{BinderMode, terms_equal};
use crate::ast::{TermId, TermManager};
use crate::interner::Spur;
use crate::prelude::*;

/// The bound-variable correspondence accumulated while descending through
/// binders on an `alpha_equivalent` walk. See the module docs above for why
/// both directions are tracked and why `BTreeMap` (not `FxHashMap`) is used.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
struct AlphaEnv {
    /// lhs bound name -> rhs bound name, for every binder currently in scope.
    fwd: BTreeMap<Spur, Spur>,
    /// rhs bound name -> lhs bound name; kept in lockstep with `fwd`.
    rev: BTreeMap<Spur, Spur>,
}

impl AlphaEnv {
    /// Return a scoped copy of `self` extended with one binder's pairwise
    /// name correspondence (`lhs_names[i]` corresponds to `rhs_names[i]`).
    /// A name reused from an enclosing binder is simply overwritten --
    /// exactly the shadowing semantics a fresh, innermost binder needs.
    fn bind(&self, pairs: impl IntoIterator<Item = (Spur, Spur)>) -> Self {
        let mut scoped = self.clone();
        for (l, r) in pairs {
            scoped.fwd.insert(l, r);
            scoped.rev.insert(r, l);
        }
        scoped
    }

    /// Whether bound-variable-occurrence `lhs_name` (from the left term)
    /// should be treated as corresponding to `rhs_name` (from the right
    /// term) at this point in the walk. Requires agreement in *both*
    /// directions -- see the module docs above for why `fwd` alone is not
    /// enough to stay bijective. Two names that are each unmapped (free
    /// relative to every binder currently in scope) correspond only if they
    /// are literally the same name: alpha-renaming applies to bound
    /// variables only.
    fn corresponds(&self, lhs_name: Spur, rhs_name: Spur) -> bool {
        let fwd_ok = match self.fwd.get(&lhs_name) {
            Some(&mapped) => mapped == rhs_name,
            None => lhs_name == rhs_name,
        };
        let rev_ok = match self.rev.get(&rhs_name) {
            Some(&mapped) => mapped == lhs_name,
            None => lhs_name == rhs_name,
        };
        fwd_ok && rev_ok
    }
}

/// Alpha-equivalence: a bound variable on the left is the variable its
/// binder was paired with on the right, by [`AlphaEnv`].
struct Alpha;

impl BinderMode for Alpha {
    type Env = AlphaEnv;

    fn var(env: &AlphaEnv, lhs_name: Spur, rhs_name: Spur) -> bool {
        env.corresponds(lhs_name, rhs_name)
    }

    fn bind(
        env: &AlphaEnv,
        lhs_names: impl ExactSizeIterator<Item = Spur>,
        rhs_names: impl ExactSizeIterator<Item = Spur>,
    ) -> Option<AlphaEnv> {
        Some(env.bind(lhs_names.zip(rhs_names)))
    }
}

/// Check if two terms are alpha-equivalent (equal modulo consistent renaming
/// of bound variables).
///
/// Alpha equivalence is important for comparing quantified formulas and
/// let-bindings that may use different variable names but represent the same
/// logical structure.
///
/// # Examples
///
/// `(forall ((x Int)) (> x 0))` and `(forall ((y Int)) (> y 0))` are
/// alpha-equivalent even though they use different variable names (`x` vs
/// `y`).
#[must_use]
pub fn alpha_equivalent(lhs: TermId, rhs: TermId, manager: &TermManager) -> bool {
    terms_equal::<Alpha>(lhs, rhs, manager)
}
