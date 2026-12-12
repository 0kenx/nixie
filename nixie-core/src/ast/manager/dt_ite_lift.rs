//! Bounded distribution of datatype selectors/testers over ITE DAGs.
//!
//! Applying an accessor to `ite(c, a, b)` is equivalent to
//! `ite(c, accessor(a), accessor(b))`. The traversal is iterative and memoized;
//! a leaf callback performs only the local constructor rewrite. Equality uses
//! the shared worklist in `dt_eq`, so alternating constructor/ITE nesting never
//! introduces native recursion.
//!
//! The upstream limit of 256 ITE nodes bounds term expansion. Above the limit,
//! retain the original accessor and let the solver handle the ITE/proxy. This
//! is an omitted optimization, never permission to omit datatype semantics.

use super::super::term::{TermId, TermKind};
use super::TermManager;
use crate::prelude::*;

/// `ite` nodes one lift may rebuild (and the bound on the product of the two
/// sides of a lifted equality).
pub(crate) const MAX_ITE_LIFT_NODES: usize = 256;

impl TermManager {
    /// The `ite` nodes of the datatype-sorted `ite` tree rooted at `root`, in
    /// post-order (branches before the `ite` that holds them); `None` when
    /// `root` is not a datatype-sorted `ite` or the tree has more than
    /// [`MAX_ITE_LIFT_NODES`] `ite` nodes.
    pub(super) fn dt_ite_nodes(&self, root: TermId) -> Option<Vec<TermId>> {
        let node = self.get(root)?;
        if !matches!(node.kind, TermKind::Ite(..)) || !self.sorts.is_datatype(node.sort) {
            return None;
        }
        let sort = node.sort;
        let mut order: Vec<TermId> = Vec::new();
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        // (node, branches already pushed)
        let mut stack: Vec<(TermId, bool)> = vec![(root, false)];
        while let Some((current, expanded)) = stack.pop() {
            if expanded {
                order.push(current);
                continue;
            }
            if !seen.insert(current) {
                continue;
            }
            if seen.len() > MAX_ITE_LIFT_NODES {
                return None;
            }
            let TermKind::Ite(_, then_branch, else_branch) = self.get(current)?.kind else {
                continue;
            };
            stack.push((current, true));
            for branch in [else_branch, then_branch] {
                if self
                    .get(branch)
                    .is_some_and(|t| matches!(t.kind, TermKind::Ite(..)) && t.sort == sort)
                    && !seen.contains(&branch)
                {
                    stack.push((branch, false));
                }
            }
        }
        Some(order)
    }

    /// `leaf` applied to every leaf (every branch that is not itself an
    /// `ite`) of the datatype-sorted `ite` tree `arg`, with the tree rebuilt
    /// over the results; `None` when `arg` is not such an `ite` or is too
    /// large to lift (see the module docs).
    pub(super) fn lift_over_dt_ite(
        &mut self,
        arg: TermId,
        leaf: &mut dyn FnMut(&mut Self, TermId) -> TermId,
    ) -> Option<TermId> {
        let order = self.dt_ite_nodes(arg)?;
        let mut lifted: FxHashMap<TermId, TermId> = FxHashMap::default();
        let mut leaves: FxHashMap<TermId, TermId> = FxHashMap::default();
        for ite in order {
            let TermKind::Ite(condition, then_branch, else_branch) = self.get(ite)?.kind else {
                return None;
            };
            let mut branch_value = |manager: &mut Self, branch: TermId| -> TermId {
                if let Some(&done) = lifted.get(&branch) {
                    return done;
                }
                if let Some(&done) = leaves.get(&branch) {
                    return done;
                }
                let value = leaf(manager, branch);
                leaves.insert(branch, value);
                value
            };
            let then_value = branch_value(self, then_branch);
            let else_value = branch_value(self, else_branch);
            let rebuilt = self.mk_ite(condition, then_value, else_value);
            lifted.insert(ite, rebuilt);
        }
        lifted.get(&arg).copied()
    }
}

#[cfg(test)]
mod tests;
