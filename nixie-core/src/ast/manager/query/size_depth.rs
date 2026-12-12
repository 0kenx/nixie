//! Iterative term-size and term-depth queries.
//!
//! Split out of `ast/manager/query.rs`. [`TermManager::term_size`] and
//! [`TermManager::term_depth`] walk a term's *entire* structure, recursing
//! once per level of nesting. The prior implementation did this via native
//! recursion with no depth guard at all: a pathologically deep (but validly
//! constructed, e.g. built via a long chain of `mk_not`/`mk_add` calls) term
//! could overflow the call stack and abort the process. Both functions
//! return a plain `usize` with no error channel, so a depth cap (the way
//! `substitute`/`simplify` used to have one -- see `super::substitute`'s
//! module doc comment) could only ever produce a silently *wrong* number
//! past the cap, which would be worse than the crash it replaces. The fix
//! here is instead to walk with an explicit, heap-allocated stack: a `Vec`
//! can grow arbitrarily (bounded only by available memory, not the fixed
//! native stack), so there is no depth at which this crashes or silently
//! misbehaves.
//!
//! Reference: Z3's `ast.cpp` computes analogous term metrics.

use super::TermManager;
use crate::ast::term::{TermId, TermKind};
use crate::ast::traversal::fold_dag_postorder;
use crate::prelude::*;

impl TermManager {
    // ======== Term Analysis ========

    /// Compute the size (number of nodes) of a term.
    #[must_use]
    pub fn term_size(&self, id: TermId) -> usize {
        self.term_size_cached(id, &mut FxHashMap::default())
    }

    /// Compute the size with memoization via [`fold_dag_postorder`].
    fn term_size_cached(&self, id: TermId, cache: &mut FxHashMap<TermId, usize>) -> usize {
        fold_dag_postorder(id, self, cache, |_current, term, done| match term {
            None => 1,
            Some(t) => {
                let mut total = 1usize;
                t.kind.for_each_child(|child| {
                    total += done.get(&child).copied().unwrap_or(0);
                });
                total
            }
        });
        cache.get(&id).copied().unwrap_or(0)
    }

    /// Compute the depth of a term.
    #[must_use]
    pub fn term_depth(&self, id: TermId) -> usize {
        self.term_depth_cached(id, &mut FxHashMap::default())
    }

    /// Compute the depth with memoization via [`fold_dag_postorder`].
    ///
    /// Preserves the historical distinction between core leaves (`True`,
    /// `False`, `IntConst`, `RealConst`, `BitVecConst`, `StringLit`, `Var`,
    /// and missing terms) having depth `0` and other zero-child kinds (e.g. FP
    /// literals) having depth `1`.
    fn term_depth_cached(&self, id: TermId, cache: &mut FxHashMap<TermId, usize>) -> usize {
        fold_dag_postorder(id, self, cache, |_current, term, done| {
            match term.map(|t| &t.kind) {
                None
                | Some(
                    TermKind::True
                    | TermKind::False
                    | TermKind::IntConst(_)
                    | TermKind::RealConst(_)
                    | TermKind::BitVecConst { .. }
                    | TermKind::StringLit(_)
                    | TermKind::Var(_),
                ) => 0,
                Some(kind) => {
                    let mut max_child = 0usize;
                    kind.for_each_child(|child| {
                        max_child = max_child.max(done.get(&child).copied().unwrap_or(0));
                    });
                    1 + max_child
                }
            }
        });
        cache.get(&id).copied().unwrap_or(0)
    }
}
