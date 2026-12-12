//! Simple per-term metrics: groundness, complexity, size/depth statistics,
//! and predicate-based search.
//!
//! `find_terms`, `count_operations`, `max_term_id` and
//! `collect_unique_subterms` were already iterative (a `VecDeque`-driven BFS
//! with a `visited` set, never a recursive call) before this conversion pass;
//! they are unchanged here beyond moving into this file and switching to
//! absolute `crate::ast::...` paths now that they are one module level
//! deeper. `is_ground` and `term_complexity` are the two that actually
//! recursed and are rewritten below.

use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;
/// Find all terms matching a predicate
#[cfg(test)]
pub(crate) fn find_terms<F>(term_id: TermId, manager: &TermManager, predicate: F) -> Vec<TermId>
where
    F: Fn(TermId, &TermManager) -> bool,
{
    let mut result = Vec::new();
    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();
    queue.push_back(term_id);

    while let Some(current) = queue.pop_front() {
        if !visited.insert(current) {
            continue;
        }

        if predicate(current, manager) {
            result.push(current);
        }

        if let Some(term) = manager.get(current) {
            let children = crate::ast::traversal::get_children(&term.kind);
            queue.extend(children);
        }
    }

    result
}

/// Count the number of operations of a specific kind in a term
#[cfg(test)]
pub(crate) fn count_operations<F>(term_id: TermId, manager: &TermManager, predicate: F) -> usize
where
    F: Fn(&TermKind) -> bool,
{
    let mut count = 0;
    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();
    queue.push_back(term_id);

    while let Some(current) = queue.pop_front() {
        if !visited.insert(current) {
            continue;
        }

        if let Some(term) = manager.get(current) {
            if predicate(&term.kind) {
                count += 1;
            }

            let children = crate::ast::traversal::get_children(&term.kind);
            queue.extend(children);
        }
    }

    count
}

/// Collect all unique subterms (deduplicated by ID)
#[must_use]
#[cfg(test)]
pub(crate) fn collect_unique_subterms(term_id: TermId, manager: &TermManager) -> FxHashSet<TermId> {
    let mut result = FxHashSet::default();
    let mut queue = VecDeque::new();
    queue.push_back(term_id);

    while let Some(current) = queue.pop_front() {
        if !result.insert(current) {
            continue;
        }

        if let Some(term) = manager.get(current) {
            let children = crate::ast::traversal::get_children(&term.kind);
            queue.extend(children);
        }
    }

    result
}

/// Check if a term is ground (contains no variables)
///
/// # Why this can be a flat, single-phase walk
///
/// The original recursive form combines every compound kind's children with
/// `&&`/`.all()` (never `||`), and forces `false` unconditionally -- without
/// even inspecting `body` -- for `Forall`/`Exists`. By structural induction
/// over that definition: `is_ground(t)` is `true` exactly when *no* node
/// reachable from `t` (via [`crate::ast::traversal::get_children`], `t`
/// itself included) is a `Var`, `Forall`, or `Exists`. That means groundness
/// can be decided by a single walk that returns `false` the instant it meets
/// a `Var`/`Forall`/`Exists`, without ever needing to combine children's
/// results afterward -- unlike `term_complexity` below, there is no numeric
/// formula here that depends on a child's *specific* value, only a yes/no
/// search. This also reproduces the original's refusal to descend into a
/// quantifier's body: the `Forall`/`Exists` arm returns immediately rather
/// than falling into the generic `get_children` extension.
#[must_use]
pub fn is_ground(term_id: TermId, manager: &TermManager) -> bool {
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = vec![term_id];

    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }

        let Some(term) = manager.get(id) else {
            continue;
        };

        match &term.kind {
            TermKind::Var(_) => return false,
            TermKind::Forall { .. } | TermKind::Exists { .. } => return false,
            _ => stack.extend(crate::ast::traversal::get_children(&term.kind)),
        }
    }

    true
}

/// Get term complexity (weighted sum of operations)
///
/// Different operations have different complexity weights:
/// - Constants and variables: 1
/// - Unary operations: 2
/// - Binary operations: 3
/// - N-ary operations: N + 1
/// - Quantifiers: 10 * body_complexity
///
/// Unlike `is_ground`, this is a genuine numeric fold (a parent's complexity
/// is an arithmetic function of its children's exact values, e.g. `10 *
/// body_complexity`), so it needs a real memoized combine step rather than a
/// yes/no search. The iterative version below is a standard two-phase
/// (`expand`, then `combine`) post-order walk driven by an explicit stack:
/// each id is pushed once as `(id, false)` ("not yet expanded") and, if not
/// already cached, re-pushed as `(id, true)` *underneath* its children before
/// they are pushed on top. Because a LIFO stack fully drains everything
/// pushed on top of a frame before returning to it, every child is
/// guaranteed to be in `cache` by the time `(id, true)` is popped.
#[must_use]
#[cfg(test)]
pub(crate) fn term_complexity(term_id: TermId, manager: &TermManager) -> usize {
    let mut cache: FxHashMap<TermId, usize> = FxHashMap::default();
    crate::ast::traversal::fold_dag_postorder(term_id, manager, &mut cache, |_id, term, done| {
        combine_complexity(term.map(|t| &t.kind), done)
    });
    cache.get(&term_id).copied().unwrap_or(1)
}

/// Combine a node's already-folded child complexities into its own complexity.
///
/// Almost every `TermKind` follows `1 + child_count + sum(child_complexities)`
/// (nullary = `1`, unary = `2 + c`, binary = `3 + c0 + c1`, ternary = `4 + ...`,
/// n-ary = `len + 1 + sum`). Only the five non-uniform forms below override it.
#[cfg(test)]
fn combine_complexity(kind: Option<&TermKind>, cache: &FxHashMap<TermId, usize>) -> usize {
    let get = |c: TermId| cache.get(&c).copied().unwrap_or(1);

    match kind {
        None => 1,
        // `bag.map`/`bag.filter` carry a function symbol (and `map` its
        // codomain) – one node beyond the plain unary shape.
        Some(TermKind::BagMap { bag: a, .. } | TermKind::BagFilter { bag: a, .. }) => 3 + get(*a),
        Some(TermKind::Forall { body, .. } | TermKind::Exists { body, .. }) => 10 * get(*body),
        Some(TermKind::Let { bindings, body }) => {
            bindings.len() + bindings.iter().map(|(_, t)| get(*t)).sum::<usize>() + get(*body)
        }
        Some(TermKind::DtConstructor { args, .. }) => {
            2 + args.iter().map(|&a| get(a)).sum::<usize>()
        }
        Some(TermKind::Match { scrutinee, cases }) => {
            5 + get(*scrutinee) + cases.iter().map(|c| get(c.body)).sum::<usize>()
        }
        Some(other) => {
            let mut count = 0usize;
            let mut sum = 0usize;
            other.for_each_child(|c| {
                count += 1;
                sum += get(c);
            });
            1 + count + sum
        }
    }
}

/// Collect statistics about a term
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct TermStatistics {
    /// Total number of unique subterms
    pub unique_subterms: usize,
    /// Maximum depth
    pub depth: usize,
    /// Number of variables
    pub num_variables: usize,
    /// Number of constants
    pub num_constants: usize,
}

/// Compute detailed statistics for a term
///
/// Every walk reachable from here is iterative. `manager.term_depth()` (used
/// for the `depth` field) lives in `ast::manager::query::size_depth`; it was
/// once a native recursion, and this comment used to record that as a residual
/// gap, but it now drives an explicit `Vec<(TermId, bool)>` stack of its own,
/// so a long unshared chain no longer risks the native stack.
#[must_use]
#[cfg(test)]
pub(crate) fn compute_statistics(term_id: TermId, manager: &TermManager) -> TermStatistics {
    let unique = collect_unique_subterms(term_id, manager);
    let depth = manager.term_depth(term_id);

    let mut num_variables = 0;
    let mut num_constants = 0;

    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();
    queue.push_back(term_id);

    while let Some(current) = queue.pop_front() {
        if !visited.insert(current) {
            continue;
        }

        if let Some(term) = manager.get(current) {
            match &term.kind {
                TermKind::Var(_) => num_variables += 1,
                TermKind::True
                | TermKind::False
                | TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. } => num_constants += 1,
                _ => {}
            }

            term.kind.for_each_child(|c| queue.push_back(c));
        }
    }

    TermStatistics {
        unique_subterms: unique.len(),
        depth,
        num_variables,
        num_constants,
    }
}
