//! Grammar-driven arithmetic purification.
//!
//! Under arithmetic contexts (`+`, `-`, `*`, `div`, `mod`, comparisons), any
//! subterm whose head is **not** an arithmetic constructor is replaced by a
//! fresh constant of the same numeric sort, and an interface equality
//! `fresh = original` is recorded.
//!
//! ```text
//! ArithCtor  ::= IntConst | RealConst | Var
//!              | Neg | Add | Sub | Mul | Div | Mod
//!              | Ite   (condition purified as formula; branches as arith)
//!
//! Foreign    ::= Select | Store | Apply | …  (anything else with numeric sort)
//! ```
//!
//! This is the standard SMT purification step: the arithmetic solver only ever
//! sees pure polynomials over variables; array/UF theories own the foreign
//! structure via the interface equalities.

use crate::prelude::FxHashMap;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::SortId;

/// Result of purifying one assertion.
#[derive(Debug)]
pub(crate) struct PurifyResult {
    /// Assertion rewritten so every arith context is pure.
    pub term: TermId,
}

/// Fresh-name counter shared across assertions in one solver.
#[derive(Debug, Default)]
pub(crate) struct PurifyState {
    next_id: u64,
    /// Memo: original foreign term → fresh constant (stable across asserts).
    foreign_to_fresh: FxHashMap<TermId, TermId>,
}

impl PurifyState {
    pub fn new() -> Self {
        Self::default()
    }

    /// The purification proxy for `original`, if one was minted
    /// (`(set.card s)` is a foreign numeric leaf, so every card term the
    /// set reduction reasons about has one). Crate-internal: the set model
    /// synthesizer reads the proxy's arithmetic value as the card target.
    pub(super) fn proxy_of(&self, original: TermId) -> Option<TermId> {
        self.foreign_to_fresh.get(&original).copied()
    }

    /// The term `proxy` was minted for, if it is one of the proxies (the
    /// reverse of [`Self::proxy_of`]).  Crate-internal: the set model
    /// synthesizer follows an ite's proxy to the `ite` over the chooses'
    /// proxies it stands for.
    pub(super) fn original_of(&self, proxy: TermId) -> Option<TermId> {
        self.foreign_to_fresh
            .iter()
            .find(|(_, fresh)| **fresh == proxy)
            .map(|(original, _)| *original)
    }
}

fn is_numeric_sort(manager: &TermManager, sort: SortId) -> bool {
    sort == manager.sorts.int_sort || sort == manager.sorts.real_sort
}

fn is_array_sort(manager: &TermManager, sort: SortId) -> bool {
    manager
        .sorts
        .get(sort)
        .is_some_and(|s| matches!(s.kind, nixie_core::sort::SortKind::Array { .. }))
}

/// Head is a pure arithmetic constructor (operands still may need purification).
///
/// `Ite` is kept as a constructor so nested table-style definitions remain
/// available to the boolean layer; its condition is purified as a formula and
/// its branches as arith. Foreign leaves under those branches (select, apply)
/// still become interface constants.
fn is_arith_constructor(kind: &TermKind) -> bool {
    matches!(
        kind,
        TermKind::IntConst(_)
            | TermKind::RealConst(_)
            | TermKind::Var(_)
            | TermKind::Neg(_)
            | TermKind::Add(_)
            | TermKind::Sub(_, _)
            | TermKind::Mul(_)
            | TermKind::Div(_, _)
            | TermKind::Mod(_, _)
            | TermKind::Ite(_, _, _)
            | TermKind::Let { .. }
            // Transcendentals stay INLINE (dReal-style): purifying them
            // into a fresh `$p` var plus a definition atom DOUBLES the
            // effective δ through the definition chain (each atom is
            // weakened independently), and the δ-witness then satisfies
            // the purified form while the original formula is 2δ off –
            // measured on sin(x)+cos(y)=1.  Inline atoms keep one atom =
            // one δ-weakened constraint, and the delta-ICP dispatcher
            // (`check_trans`) interns them natively.
            | TermKind::Exp(_)
            | TermKind::Log(_)
            | TermKind::Sin(_)
            | TermKind::Cos(_)
            | TermKind::Atan(_)
            | TermKind::Sqrt(_)
    )
}

/// Purify `term` for use as a top-level assertion.
pub(crate) fn purify_assertion(
    term: TermId,
    manager: &mut TermManager,
    state: &mut PurifyState,
) -> PurifyResult {
    let mut interface = Vec::new();
    let rewritten = purify_rec(term, manager, state, &mut interface, false);
    // Conjoin interface equalities so array/EUF see `c = select(...)` etc.
    if interface.is_empty() {
        return PurifyResult { term: rewritten };
    }
    let mut parts = vec![rewritten];
    for &(fresh, orig) in &interface {
        parts.push(manager.mk_eq(fresh, orig));
    }
    let term = if parts.len() == 1 {
        parts[0]
    } else {
        manager.mk_and(parts)
    };
    PurifyResult { term }
}

fn purify_rec(
    root: TermId,
    manager: &mut TermManager,
    state: &mut PurifyState,
    interface: &mut Vec<(TermId, TermId)>,
    root_under_arith: bool,
) -> TermId {
    let mut memo: FxHashMap<(TermId, bool), TermId> = FxHashMap::default();
    let mut stack: Vec<(TermId, bool, bool)> = vec![(root, root_under_arith, false)];

    while let Some((term, under_arith, exit)) = stack.pop() {
        let key = (term, under_arith);
        if memo.contains_key(&key) {
            continue;
        }
        let Some(node) = manager.get(term) else {
            memo.insert(key, term);
            continue;
        };
        let sort = node.sort;

        // Under arith, a numeric non-constructor is a foreign leaf -> fresh const.
        if under_arith && is_numeric_sort(manager, sort) && !is_arith_constructor(&node.kind) {
            let fresh = allocate_fresh(term, sort, manager, state, interface);
            memo.insert(key, fresh);
            continue;
        }

        if !exit {
            let mut pushed = false;
            let mut schedule =
                |child: TermId, child_arith: bool, stack: &mut Vec<(TermId, bool, bool)>| {
                    if !memo.contains_key(&(child, child_arith)) {
                        if !pushed {
                            stack.push((term, under_arith, true));
                            pushed = true;
                        }
                        stack.push((child, child_arith, false));
                    }
                };
            match &node.kind {
                TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::Var(_)
                | TermKind::True
                | TermKind::False
                | TermKind::StringLit(_)
                | TermKind::BitVecConst { .. } => {
                    memo.insert(key, term);
                    continue;
                }
                TermKind::Neg(a) => schedule(*a, true, &mut stack),
                TermKind::Add(args) | TermKind::Mul(args) => {
                    for &a in args.iter().rev() {
                        schedule(a, true, &mut stack);
                    }
                }
                TermKind::Sub(a, b)
                | TermKind::Div(a, b)
                | TermKind::Mod(a, b)
                | TermKind::Lt(a, b)
                | TermKind::Le(a, b)
                | TermKind::Gt(a, b)
                | TermKind::Ge(a, b) => {
                    schedule(*b, true, &mut stack);
                    schedule(*a, true, &mut stack);
                }
                TermKind::Ite(c, t, e) => {
                    let branch_arith = under_arith || is_numeric_sort(manager, sort);
                    schedule(*e, branch_arith, &mut stack);
                    schedule(*t, branch_arith, &mut stack);
                    schedule(*c, false, &mut stack);
                }
                TermKind::Let { bindings, body } => {
                    schedule(*body, under_arith, &mut stack);
                    for &(_, val) in bindings.iter().rev() {
                        schedule(val, under_arith, &mut stack);
                    }
                }
                TermKind::Eq(a, b) => {
                    let a_sort = manager.get(*a).map(|t| t.sort);
                    let b_sort = manager.get(*b).map(|t| t.sort);
                    let array_eq = a_sort.is_some_and(|s| is_array_sort(manager, s))
                        || b_sort.is_some_and(|s| is_array_sort(manager, s));
                    if array_eq {
                        memo.insert(key, term);
                        continue;
                    }
                    let numeric = a_sort.is_some_and(|s| is_numeric_sort(manager, s))
                        || b_sort.is_some_and(|s| is_numeric_sort(manager, s));
                    schedule(*b, numeric, &mut stack);
                    schedule(*a, numeric, &mut stack);
                }
                TermKind::Not(a) => schedule(*a, false, &mut stack),
                TermKind::And(args) | TermKind::Or(args) => {
                    for &a in args.iter().rev() {
                        schedule(a, false, &mut stack);
                    }
                }
                TermKind::Xor(a, b) | TermKind::Implies(a, b) => {
                    schedule(*b, false, &mut stack);
                    schedule(*a, false, &mut stack);
                }
                TermKind::Distinct(args) => {
                    for &a in args.iter().rev() {
                        let s = manager.get(a).map(|t| t.sort);
                        let num = s.is_some_and(|s| is_numeric_sort(manager, s));
                        schedule(a, num, &mut stack);
                    }
                }
                _ => {
                    memo.insert(key, term);
                    continue;
                }
            }
            if pushed {
                continue;
            }
        }

        let Some(kind) = manager.get(term).map(|n| n.kind.clone()) else {
            memo.insert(key, term);
            continue;
        };
        let get = |memo: &FxHashMap<(TermId, bool), TermId>, child: TermId, arith: bool| {
            memo.get(&(child, arith)).copied().unwrap_or(child)
        };
        let rebuilt = match kind {
            TermKind::Neg(a) => {
                let na = get(&memo, a, true);
                if na == a { term } else { manager.mk_neg(na) }
            }
            TermKind::Add(args) => {
                let new_args: Vec<TermId> = args.iter().map(|&a| get(&memo, a, true)).collect();
                if new_args.as_slice() == args.as_slice() {
                    term
                } else {
                    manager.mk_add(new_args)
                }
            }
            TermKind::Mul(args) => {
                let new_args: Vec<TermId> = args.iter().map(|&a| get(&memo, a, true)).collect();
                if new_args.as_slice() == args.as_slice() {
                    term
                } else {
                    manager.mk_mul(new_args)
                }
            }
            TermKind::Sub(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_sub(na, nb)
                }
            }
            TermKind::Div(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_div(na, nb)
                }
            }
            TermKind::Mod(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_mod(na, nb)
                }
            }
            TermKind::Ite(c, t, e) => {
                let branch_arith = under_arith || is_numeric_sort(manager, sort);
                let nc = get(&memo, c, false);
                let nt = get(&memo, t, branch_arith);
                let ne = get(&memo, e, branch_arith);
                if nc == c && nt == t && ne == e {
                    term
                } else {
                    manager.mk_ite(nc, nt, ne)
                }
            }
            TermKind::Let { body, .. } => get(&memo, body, under_arith),
            TermKind::Eq(a, b) => {
                let a_sort = manager.get(a).map(|t| t.sort);
                let b_sort = manager.get(b).map(|t| t.sort);
                let numeric = a_sort.is_some_and(|s| is_numeric_sort(manager, s))
                    || b_sort.is_some_and(|s| is_numeric_sort(manager, s));
                let (na, nb) = (get(&memo, a, numeric), get(&memo, b, numeric));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_eq(na, nb)
                }
            }
            TermKind::Lt(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_lt(na, nb)
                }
            }
            TermKind::Le(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_le(na, nb)
                }
            }
            TermKind::Gt(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_gt(na, nb)
                }
            }
            TermKind::Ge(a, b) => {
                let (na, nb) = (get(&memo, a, true), get(&memo, b, true));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_ge(na, nb)
                }
            }
            TermKind::Not(a) => {
                let na = get(&memo, a, false);
                if na == a { term } else { manager.mk_not(na) }
            }
            TermKind::And(args) => {
                let new_args: Vec<TermId> = args.iter().map(|&a| get(&memo, a, false)).collect();
                if new_args.as_slice() == args.as_slice() {
                    term
                } else {
                    manager.mk_and(new_args)
                }
            }
            TermKind::Or(args) => {
                let new_args: Vec<TermId> = args.iter().map(|&a| get(&memo, a, false)).collect();
                if new_args.as_slice() == args.as_slice() {
                    term
                } else {
                    manager.mk_or(new_args)
                }
            }
            TermKind::Xor(a, b) => {
                let (na, nb) = (get(&memo, a, false), get(&memo, b, false));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_xor(na, nb)
                }
            }
            TermKind::Implies(a, b) => {
                let (na, nb) = (get(&memo, a, false), get(&memo, b, false));
                if na == a && nb == b {
                    term
                } else {
                    manager.mk_implies(na, nb)
                }
            }
            TermKind::Distinct(args) => {
                let new_args: Vec<TermId> = args
                    .iter()
                    .map(|&a| {
                        let s = manager.get(a).map(|t| t.sort);
                        let num = s.is_some_and(|s| is_numeric_sort(manager, s));
                        get(&memo, a, num)
                    })
                    .collect();
                if new_args.as_slice() == args.as_slice() {
                    term
                } else {
                    manager.mk_distinct(new_args)
                }
            }
            _ => term,
        };
        memo.insert(key, rebuilt);
    }

    memo.get(&(root, root_under_arith)).copied().unwrap_or(root)
}

fn allocate_fresh(
    original: TermId,
    sort: SortId,
    manager: &mut TermManager,
    state: &mut PurifyState,
    interface: &mut Vec<(TermId, TermId)>,
) -> TermId {
    if let Some(&f) = state.foreign_to_fresh.get(&original) {
        // Ensure this assertion's interface list mentions it (for callers that
        // only look at the per-assert interface vec).
        if !interface.iter().any(|(c, o)| *c == f && *o == original) {
            interface.push((f, original));
        }
        return f;
    }
    let name = nixie_core::reserved::reserved_name("arith-proxy", &state.next_id.to_string());
    state.next_id += 1;
    let fresh = manager.mk_var(&name, sort);
    state.foreign_to_fresh.insert(original, fresh);
    interface.push((fresh, original));
    fresh
}

#[cfg(test)]
#[cfg(feature = "nlsat")]
mod tests;
