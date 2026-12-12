//! Iterative (explicit-stack) term-DAG walk primitives shared across Spacer.
//!
//! Every predicate and collector in this crate that used to descend a term
//! with native recursion is expressed here instead. Two independent failure
//! modes motivated the rewrite:
//!
//! * **Unbounded native recursion.** Term nesting in Spacer comes straight
//!   from parsed CHC/SMT input, so a `(and (and (and …)))` chain of arbitrary
//!   depth is attacker-controlled. Every one of these walks returns a plain
//!   `bool`/`()`/`usize` with *no* error channel, so a depth cap could only
//!   ever produce a silently wrong answer – strictly worse than the stack
//!   overflow it would replace. The fix is a heap-allocated `Vec` stack,
//!   which is bounded only by available memory.
//! * **Exponential re-expansion.** Terms are hash-consed, so the "tree" is
//!   really a DAG: a term built by `n` doublings has `2^n` tree paths but
//!   only `O(n)` distinct nodes. A recursive walk with no visited set
//!   re-expands every path. Every walk here keeps a `visited` set keyed on
//!   [`TermId`], which is sound for all of them because none of them
//!   interprets binders (they only classify or collect).
//!
//! Child enumeration uses [`nixie_core::ast::traversal::get_children`], which
//! matches *exhaustively* over [`TermKind`] with no catch-all arm – so a new
//! term variant becomes a compile error there rather than a silently skipped
//! subterm here. The per-site hand-written `match` arms these walks replaced
//! all ended in `_ => false` / `_ => {}`, which silently ignored whole
//! families of terms (`Ite`, `Implies`, `Apply`, `Select`/`Store`, every
//! bitvector and string operation, quantifier bodies, `Let` bodies…). For a
//! *conservative* predicate such as "does this contain an existential
//! variable" that fallthrough is an unsoundness: answering "no" for a term
//! that does contain one lets Spacer keep a conjunct it must have projected
//! away.
//!
//! Reference: Z3's `ast.cpp` / `ast_util.cpp` perform the analogous walks
//! with explicit stacks for the same reasons.

use nixie_core::ast::traversal::get_children;
use nixie_core::{TermId, TermKind, TermManager};
use rustc_hash::FxHashSet;

/// Walk every distinct node reachable from `root` and report whether `pred`
/// holds for at least one of them.
///
/// `pred` receives the node's own [`TermId`] together with its kind, or
/// `None` when the id is absent from `manager` (a dangling id – callers
/// decide what that means for them, since the honest answer is "unknown").
/// The walk stops as soon as `pred` returns `true`.
///
/// Every node is visited at most once, so a shared DAG costs `O(nodes)`,
/// not `O(paths)`.
pub(crate) fn any_node(
    manager: &TermManager,
    root: TermId,
    mut pred: impl FnMut(TermId, Option<&TermKind>) -> bool,
) -> bool {
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = vec![root];

    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        let kind = manager.get(current).map(|t| &t.kind);
        if pred(current, kind) {
            return true;
        }
        if let Some(kind) = kind {
            stack.extend(get_children(kind).iter().copied());
        }
    }

    false
}

/// Walk every distinct node reachable from `root` in pre-order (parent
/// before children, children left to right), calling `visit` on each node
/// that exists in `manager`.
///
/// The ordering matches what the recursive implementations this replaces
/// produced, so collectors that push into an order-sensitive `Vec` keep
/// their exact output sequence. Dangling ids are skipped, exactly as the
/// old `let Some(t) = manager.get(term) else { return }` guards did.
pub(crate) fn for_each_node(
    manager: &TermManager,
    root: TermId,
    mut visit: impl FnMut(TermId, &TermKind),
) {
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = vec![root];

    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        let Some(term) = manager.get(current) else {
            continue;
        };
        visit(current, &term.kind);
        // Push children reversed so they pop left to right.
        let children = get_children(&term.kind);
        stack.extend(children.iter().rev().copied());
    }
}

/// Collect the distinct [`TermKind::Var`] nodes reachable from `root`, in
/// pre-order of first occurrence.
#[must_use]
pub fn collect_vars(manager: &TermManager, root: TermId) -> Vec<TermId> {
    let mut vars = Vec::new();
    for_each_node(manager, root, |id, kind| {
        if matches!(kind, TermKind::Var(_)) {
            vars.push(id);
        }
    });
    vars
}

/// Flatten a nested `And` tree into its non-`And` conjuncts, left to right.
///
/// Only `And` nodes are descended; anything else is emitted verbatim, which
/// is exactly what the recursive `collect_conjuncts` / `assert_flat`
/// implementations did. A dangling id is emitted verbatim too (the old code
/// returned `vec![term]` for it), so no conjunct is ever silently dropped.
///
/// An `And` node already expanded is not expanded again. Conjunction is
/// idempotent, so re-emitting a shared sub-conjunction adds nothing
/// logically, while re-expanding it costs exponential time and output size
/// on a shared DAG (`c_n = (and c_{n-1} c_{n-1})` has `2^n` tree leaves and
/// `n` distinct nodes).
#[must_use]
pub(crate) fn flatten_conjuncts(manager: &TermManager, root: TermId) -> Vec<TermId> {
    let mut out = Vec::new();
    let mut expanded: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = vec![root];

    while let Some(current) = stack.pop() {
        match manager.get(current).map(|t| &t.kind) {
            Some(TermKind::And(args)) => {
                if !expanded.insert(current) {
                    continue;
                }
                // Reversed so the conjuncts pop in source order.
                stack.extend(args.iter().rev().copied());
            }
            _ => out.push(current),
        }
    }

    out
}

#[cfg(test)]
mod tests;
