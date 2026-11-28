//! Array Term Rewriter
//!
//! This module provides rewriting rules for array expressions:
//! - Select-Store simplification (select(store(a, i, v), i) → v)
//! - Store-Store merging (store(store(a, i, v1), i, v2) → store(a, i, v2))
//! - Array extensionality handling

use super::{RewriteContext, RewriteResult, Rewriter};
use crate::ast::{TermId, TermKind, TermManager};

/// Array rewriter
#[derive(Debug, Clone)]
pub struct ArrayRewriter {
    /// Enable store-store merging
    pub merge_stores: bool,
    /// Enable array map simplification
    pub simplify_map: bool,
}

impl Default for ArrayRewriter {
    fn default() -> Self {
        Self::new()
    }
}

impl ArrayRewriter {
    /// Create a new array rewriter
    pub fn new() -> Self {
        Self {
            merge_stores: true,
            simplify_map: true,
        }
    }

    /// Check if two terms are syntactically equal
    fn terms_equal(&self, t1: TermId, t2: TermId) -> bool {
        t1 == t2
    }

    /// Check if two integer constants are different
    fn indices_different(&self, idx1: TermId, idx2: TermId, manager: &TermManager) -> bool {
        if let (Some(t1), Some(t2)) = (manager.get(idx1), manager.get(idx2)) {
            match (&t1.kind, &t2.kind) {
                (TermKind::IntConst(a), TermKind::IntConst(b)) => a != b,
                (
                    TermKind::BitVecConst {
                        value: a,
                        width: w1,
                    },
                    TermKind::BitVecConst {
                        value: b,
                        width: w2,
                    },
                ) => a != b || w1 != w2,
                _ => false,
            }
        } else {
            false
        }
    }

    /// Rewrite array select
    fn rewrite_select(
        &mut self,
        array: TermId,
        index: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        let Some(arr_term) = manager.get(array).cloned() else {
            return RewriteResult::Unchanged(manager.mk_select(array, index));
        };

        match &arr_term.kind {
            // select(store(a, i, v), i) → v  (same index)
            TermKind::Store(_, stored_idx, value) if self.terms_equal(*stored_idx, index) => {
                ctx.stats_mut().record_rule("array_select_store_same");
                RewriteResult::Rewritten(*value)
            }

            // select(store(a, j, v), i) where i ≠ j → select(a, i)
            // This requires disequality proving, so we only do it for constant indices
            TermKind::Store(inner_array, stored_idx, _) => {
                if self.indices_different(index, *stored_idx, manager) {
                    ctx.stats_mut().record_rule("array_select_store_diff");
                    return RewriteResult::Rewritten(manager.mk_select(*inner_array, index));
                }
                RewriteResult::Unchanged(manager.mk_select(array, index))
            }

            // select(ite(c, a1, a2), i) → ite(c, select(a1, i), select(a2, i))
            // Only apply if we're simplifying aggressively
            TermKind::Ite(cond, then_arr, else_arr) => {
                ctx.stats_mut().record_rule("array_select_ite");
                let then_sel = manager.mk_select(*then_arr, index);
                let else_sel = manager.mk_select(*else_arr, index);
                RewriteResult::Rewritten(manager.mk_ite(*cond, then_sel, else_sel))
            }

            _ => RewriteResult::Unchanged(manager.mk_select(array, index)),
        }
    }

    /// Rewrite array store
    fn rewrite_store(
        &mut self,
        array: TermId,
        index: TermId,
        value: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        let Some(arr_term) = manager.get(array).cloned() else {
            return RewriteResult::Unchanged(manager.mk_store(array, index, value));
        };

        match &arr_term.kind {
            // store(store(a, i, v1), i, v2) → store(a, i, v2)  (merge stores to same index)
            TermKind::Store(inner_array, stored_idx, _)
                if self.merge_stores && self.terms_equal(*stored_idx, index) =>
            {
                ctx.stats_mut().record_rule("array_store_store_merge");
                RewriteResult::Rewritten(manager.mk_store(*inner_array, index, value))
            }

            // store(a, i, select(a, i)) → a  (storing same value from array)
            _ => {
                if let Some(val_term) = manager.get(value)
                    && let TermKind::Select(sel_array, sel_idx) = &val_term.kind
                    && self.terms_equal(*sel_array, array)
                    && self.terms_equal(*sel_idx, index)
                {
                    ctx.stats_mut().record_rule("array_store_select_same");
                    return RewriteResult::Rewritten(array);
                }
                RewriteResult::Unchanged(manager.mk_store(array, index, value))
            }
        }
    }

    /// Rewrite array equality
    fn rewrite_array_eq(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // a = a → true
        if self.terms_equal(lhs, rhs) {
            ctx.stats_mut().record_rule("array_eq_self");
            return RewriteResult::Rewritten(manager.mk_true());
        }

        RewriteResult::Unchanged(manager.mk_eq(lhs, rhs))
    }

    /// Check if a term is an array term
    fn is_array_term(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(t.kind, TermKind::Select(_, _) | TermKind::Store(_, _, _))
    }
}

impl Rewriter for ArrayRewriter {
    fn rewrite(
        &mut self,
        term: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        let Some(t) = manager.get(term).cloned() else {
            return RewriteResult::Unchanged(term);
        };

        match &t.kind {
            TermKind::Select(array, index) => self.rewrite_select(*array, *index, ctx, manager),
            TermKind::Store(array, index, value) => {
                self.rewrite_store(*array, *index, *value, ctx, manager)
            }
            TermKind::Eq(lhs, rhs) => {
                // Check if it's an array equality
                if self.is_array_term(*lhs, manager) || self.is_array_term(*rhs, manager) {
                    self.rewrite_array_eq(*lhs, *rhs, ctx, manager)
                } else {
                    RewriteResult::Unchanged(term)
                }
            }
            _ => RewriteResult::Unchanged(term),
        }
    }

    fn name(&self) -> &str {
        "ArrayRewriter"
    }

    fn can_handle(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(
            t.kind,
            TermKind::Select(_, _) | TermKind::Store(_, _, _) | TermKind::Eq(_, _)
        )
    }
}

#[cfg(test)]
mod tests;
