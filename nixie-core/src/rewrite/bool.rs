//! Boolean Term Rewriter
//!
//! This module provides rewriting rules for Boolean expressions:
//! - Constant propagation (true ∧ x → x)
//! - Complement simplification (x ∧ ¬x → false)
//! - Idempotence (x ∧ x → x)
//! - Double negation (¬¬x → x)
//! - Absorption (x ∧ (x ∨ y) → x)
//! - De Morgan's laws
//! - ITE simplification
//! - Implication normalization

use super::{RewriteContext, RewriteResult, Rewriter};
use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;
use smallvec::SmallVec;

/// `and` or `or`, for [`BoolRewriter::rewrite_connective`]: the two are
/// duals, and every difference between them is one of these items.
#[derive(Clone, Copy)]
enum Conn {
    And,
    Or,
}

impl Conn {
    /// The truth of the constant that forces the connective's value; its
    /// negation is the identity. `false` for `and`, `true` for `or`.
    fn dominant(self) -> bool {
        matches!(self, Conn::Or)
    }

    /// The operands, when `kind` is this connective.
    fn nested(self, kind: &TermKind) -> Option<&[TermId]> {
        match (self, kind) {
            (Conn::And, TermKind::And(args)) | (Conn::Or, TermKind::Or(args)) => Some(args),
            _ => None,
        }
    }

    /// The connective over `args`.
    fn build(self, manager: &mut TermManager, args: impl IntoIterator<Item = TermId>) -> TermId {
        match self {
            Conn::And => manager.mk_and(args),
            Conn::Or => manager.mk_or(args),
        }
    }

    /// The statistics key of the fired rule – the name the separate
    /// rewrite always had.
    fn rule(self, and: &'static str, or: &'static str) -> &'static str {
        match self {
            Conn::And => and,
            Conn::Or => or,
        }
    }
}

/// Boolean rewriter
#[derive(Debug, Clone)]
pub struct BoolRewriter {
    /// Enable absorption law
    pub enable_absorption: bool,
    /// Enable De Morgan transformation
    pub enable_demorgan: bool,
    /// Enable implication to disjunction conversion
    pub normalize_implies: bool,
    /// Flatten nested AND/OR
    pub flatten: bool,
    /// Sort arguments for AC normalization
    pub sort_args: bool,
}

impl Default for BoolRewriter {
    fn default() -> Self {
        Self::new()
    }
}

impl BoolRewriter {
    /// Create a new boolean rewriter
    pub fn new() -> Self {
        Self {
            enable_absorption: false, // Can be expensive
            enable_demorgan: false,   // May not always be beneficial
            normalize_implies: true,
            flatten: true,
            sort_args: true,
        }
    }

    /// Create with all optimizations enabled
    pub fn aggressive() -> Self {
        Self {
            enable_absorption: true,
            enable_demorgan: true,
            normalize_implies: true,
            flatten: true,
            sort_args: true,
        }
    }

    /// Check if term is true constant
    fn is_true(&self, term: TermId, manager: &TermManager) -> bool {
        manager
            .get(term)
            .is_some_and(|t| matches!(t.kind, TermKind::True))
    }

    /// Check if term is false constant
    fn is_false(&self, term: TermId, manager: &TermManager) -> bool {
        manager
            .get(term)
            .is_some_and(|t| matches!(t.kind, TermKind::False))
    }

    /// Check if one term is the negation of another
    fn is_negation_of(&self, t1: TermId, t2: TermId, manager: &TermManager) -> bool {
        if let Some(term1) = manager.get(t1)
            && let TermKind::Not(inner) = &term1.kind
        {
            return *inner == t2;
        }
        if let Some(term2) = manager.get(t2)
            && let TermKind::Not(inner) = &term2.kind
        {
            return *inner == t1;
        }
        false
    }

    /// Get the inner term of a negation, if any
    fn get_negated(&self, term: TermId, manager: &TermManager) -> Option<TermId> {
        manager.get(term).and_then(|t| {
            if let TermKind::Not(inner) = &t.kind {
                Some(*inner)
            } else {
                None
            }
        })
    }

    /// Rewrite NOT
    fn rewrite_not(
        &mut self,
        arg: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        let Some(t) = manager.get(arg).cloned() else {
            return RewriteResult::Unchanged(manager.mk_not(arg));
        };

        match &t.kind {
            // ¬true → false
            TermKind::True => {
                ctx.stats_mut().record_rule("bool_not_true");
                RewriteResult::Rewritten(manager.mk_false())
            }
            // ¬false → true
            TermKind::False => {
                ctx.stats_mut().record_rule("bool_not_false");
                RewriteResult::Rewritten(manager.mk_true())
            }
            // ¬¬x → x
            TermKind::Not(inner) => {
                ctx.stats_mut().record_rule("bool_double_neg");
                RewriteResult::Rewritten(*inner)
            }
            // De Morgan: ¬(x ∧ y) → ¬x ∨ ¬y
            TermKind::And(args) if self.enable_demorgan => {
                ctx.stats_mut().record_rule("bool_demorgan_and");
                let negated: Vec<_> = args.iter().map(|&a| manager.mk_not(a)).collect();
                RewriteResult::Rewritten(manager.mk_or(negated))
            }
            // De Morgan: ¬(x ∨ y) → ¬x ∧ ¬y
            TermKind::Or(args) if self.enable_demorgan => {
                ctx.stats_mut().record_rule("bool_demorgan_or");
                let negated: Vec<_> = args.iter().map(|&a| manager.mk_not(a)).collect();
                RewriteResult::Rewritten(manager.mk_and(negated))
            }
            _ => RewriteResult::Unchanged(manager.mk_not(arg)),
        }
    }

    /// Rewrite `and` or `or` (`conn`): one body, since the two are duals –
    /// the constant one operand forces on the whole connective, the
    /// constant that is the identity, the nested form it flattens, and the
    /// rule names are [`Conn`]'s.
    fn rewrite_connective(
        &mut self,
        args: &[TermId],
        conn: Conn,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // The truth of a Boolean constant, `None` for anything else.
        let dominant = conn.dominant();
        let truth_of = |t: TermId| match manager.get(t).map(|n| &n.kind) {
            Some(TermKind::True) => Some(true),
            Some(TermKind::False) => Some(false),
            _ => None,
        };
        let mut result: SmallVec<[TermId; 8]> = SmallVec::new();
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        let mut changed = false;

        for &arg in args {
            // The dominating constant: `false ∧ ... → false`, `true ∨ ... → true`.
            if truth_of(arg) == Some(dominant) {
                ctx.stats_mut()
                    .record_rule(conn.rule("bool_and_false", "bool_or_true"));
                return RewriteResult::Rewritten(manager.mk_bool(dominant));
            }

            // The identity: `true ∧ x → x`, `false ∨ x → x`.
            if truth_of(arg) == Some(!dominant) {
                changed = true;
                continue;
            }

            // Flatten nested connectives of the same kind.
            if self.flatten
                && let Some(t) = manager.get(arg)
                && let Some(nested) = conn.nested(&t.kind)
            {
                changed = true;
                for &nested_arg in nested {
                    if !seen.contains(&nested_arg) {
                        // Check for complement
                        for &existing in &result {
                            if self.is_negation_of(nested_arg, existing, manager) {
                                ctx.stats_mut().record_rule(
                                    conn.rule("bool_and_complement", "bool_or_tautology"),
                                );
                                return RewriteResult::Rewritten(manager.mk_bool(dominant));
                            }
                        }
                        seen.insert(nested_arg);
                        result.push(nested_arg);
                    }
                }
                continue;
            }

            // Complement: `x ∧ ¬x → false`, `x ∨ ¬x → true`.
            for &existing in &result {
                if self.is_negation_of(arg, existing, manager) {
                    ctx.stats_mut()
                        .record_rule(conn.rule("bool_and_complement", "bool_or_tautology"));
                    return RewriteResult::Rewritten(manager.mk_bool(dominant));
                }
            }

            // Idempotence: `x ∧ x → x`, `x ∨ x → x`.
            if !seen.contains(&arg) {
                seen.insert(arg);
                result.push(arg);
            } else {
                changed = true;
            }
        }

        // Sort for canonicalization
        if self.sort_args {
            let mut sorted = result.clone();
            sorted.sort_by_key(|t| t.0);
            if sorted != result {
                changed = true;
                result = sorted;
            }
        }

        if !changed {
            return RewriteResult::Unchanged(conn.build(manager, args.iter().copied()));
        }

        ctx.stats_mut()
            .record_rule(conn.rule("bool_and_simplify", "bool_or_simplify"));

        match result.len() {
            0 => RewriteResult::Rewritten(manager.mk_bool(!dominant)),
            1 => RewriteResult::Rewritten(result[0]),
            _ => RewriteResult::Rewritten(conn.build(manager, result.iter().copied())),
        }
    }

    /// Rewrite IMPLIES
    fn rewrite_implies(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // false → x  =  true
        if self.is_false(lhs, manager) {
            ctx.stats_mut().record_rule("bool_implies_false_lhs");
            return RewriteResult::Rewritten(manager.mk_true());
        }

        // true → x  =  x
        if self.is_true(lhs, manager) {
            ctx.stats_mut().record_rule("bool_implies_true_lhs");
            return RewriteResult::Rewritten(rhs);
        }

        // x → true  =  true
        if self.is_true(rhs, manager) {
            ctx.stats_mut().record_rule("bool_implies_true_rhs");
            return RewriteResult::Rewritten(manager.mk_true());
        }

        // x → false  =  ¬x
        if self.is_false(rhs, manager) {
            ctx.stats_mut().record_rule("bool_implies_false_rhs");
            return RewriteResult::Rewritten(manager.mk_not(lhs));
        }

        // x → x  =  true
        if lhs == rhs {
            ctx.stats_mut().record_rule("bool_implies_self");
            return RewriteResult::Rewritten(manager.mk_true());
        }

        // x → ¬x  =  ¬x
        if self.get_negated(rhs, manager) == Some(lhs) {
            ctx.stats_mut().record_rule("bool_implies_neg");
            return RewriteResult::Rewritten(rhs);
        }

        // ¬x → x  =  x
        if self.get_negated(lhs, manager) == Some(rhs) {
            ctx.stats_mut().record_rule("bool_neg_implies");
            return RewriteResult::Rewritten(rhs);
        }

        // Normalize to disjunction: x → y  =  ¬x ∨ y
        if self.normalize_implies {
            ctx.stats_mut().record_rule("bool_implies_to_or");
            let not_lhs = manager.mk_not(lhs);
            return RewriteResult::Rewritten(manager.mk_or([not_lhs, rhs]));
        }

        RewriteResult::Unchanged(manager.mk_implies(lhs, rhs))
    }

    /// Rewrite ITE (if-then-else)
    fn rewrite_ite(
        &mut self,
        cond: TermId,
        then_br: TermId,
        else_br: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // ite(true, x, y) → x
        if self.is_true(cond, manager) {
            ctx.stats_mut().record_rule("bool_ite_true_cond");
            return RewriteResult::Rewritten(then_br);
        }

        // ite(false, x, y) → y
        if self.is_false(cond, manager) {
            ctx.stats_mut().record_rule("bool_ite_false_cond");
            return RewriteResult::Rewritten(else_br);
        }

        // ite(c, x, x) → x
        if then_br == else_br {
            ctx.stats_mut().record_rule("bool_ite_same_branches");
            return RewriteResult::Rewritten(then_br);
        }

        // ite(c, true, false) → c
        if self.is_true(then_br, manager) && self.is_false(else_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_to_cond");
            return RewriteResult::Rewritten(cond);
        }

        // ite(c, false, true) → ¬c
        if self.is_false(then_br, manager) && self.is_true(else_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_to_not_cond");
            return RewriteResult::Rewritten(manager.mk_not(cond));
        }

        // ite(c, true, x) → c ∨ x
        if self.is_true(then_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_true_then");
            return RewriteResult::Rewritten(manager.mk_or([cond, else_br]));
        }

        // ite(c, false, x) → ¬c ∧ x
        if self.is_false(then_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_false_then");
            let not_cond = manager.mk_not(cond);
            return RewriteResult::Rewritten(manager.mk_and([not_cond, else_br]));
        }

        // ite(c, x, true) → ¬c ∨ x
        if self.is_true(else_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_true_else");
            let not_cond = manager.mk_not(cond);
            return RewriteResult::Rewritten(manager.mk_or([not_cond, then_br]));
        }

        // ite(c, x, false) → c ∧ x
        if self.is_false(else_br, manager) {
            ctx.stats_mut().record_rule("bool_ite_false_else");
            return RewriteResult::Rewritten(manager.mk_and([cond, then_br]));
        }

        // ite(¬c, x, y) → ite(c, y, x)
        if let Some(inner_cond) = self.get_negated(cond, manager) {
            ctx.stats_mut().record_rule("bool_ite_neg_cond");
            return RewriteResult::Rewritten(manager.mk_ite(inner_cond, else_br, then_br));
        }

        RewriteResult::Unchanged(manager.mk_ite(cond, then_br, else_br))
    }

    /// Rewrite equality (for Boolean terms)
    fn rewrite_eq(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // x = x → true
        if lhs == rhs {
            ctx.stats_mut().record_rule("bool_eq_self");
            return RewriteResult::Rewritten(manager.mk_true());
        }

        // true = x → x
        if self.is_true(lhs, manager) {
            ctx.stats_mut().record_rule("bool_eq_true_lhs");
            return RewriteResult::Rewritten(rhs);
        }
        if self.is_true(rhs, manager) {
            ctx.stats_mut().record_rule("bool_eq_true_rhs");
            return RewriteResult::Rewritten(lhs);
        }

        // false = x → ¬x
        if self.is_false(lhs, manager) {
            ctx.stats_mut().record_rule("bool_eq_false_lhs");
            return RewriteResult::Rewritten(manager.mk_not(rhs));
        }
        if self.is_false(rhs, manager) {
            ctx.stats_mut().record_rule("bool_eq_false_rhs");
            return RewriteResult::Rewritten(manager.mk_not(lhs));
        }

        // x = ¬x → false
        if self.is_negation_of(lhs, rhs, manager) {
            ctx.stats_mut().record_rule("bool_eq_complement");
            return RewriteResult::Rewritten(manager.mk_false());
        }

        RewriteResult::Unchanged(manager.mk_eq(lhs, rhs))
    }

    /// Check if a term is a Boolean term
    fn is_bool_term(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(
            t.kind,
            TermKind::True
                | TermKind::False
                | TermKind::Not(_)
                | TermKind::And(_)
                | TermKind::Or(_)
                | TermKind::Implies(_, _)
                | TermKind::Ite(_, _, _)
        )
    }
}

impl Rewriter for BoolRewriter {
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
            TermKind::Not(arg) => self.rewrite_not(*arg, ctx, manager),
            TermKind::And(args) | TermKind::Or(args) => {
                let conn = match &t.kind {
                    TermKind::Or(_) => Conn::Or,
                    _ => Conn::And,
                };
                let args_cloned = args.clone();
                self.rewrite_connective(&args_cloned, conn, ctx, manager)
            }
            TermKind::Implies(lhs, rhs) => self.rewrite_implies(*lhs, *rhs, ctx, manager),
            TermKind::Ite(cond, then_br, else_br) => {
                // Only apply to Boolean ITE
                if self.is_bool_term(*then_br, manager) || self.is_bool_term(*else_br, manager) {
                    self.rewrite_ite(*cond, *then_br, *else_br, ctx, manager)
                } else {
                    RewriteResult::Unchanged(term)
                }
            }
            TermKind::Eq(lhs, rhs) => {
                // Only apply to Boolean equality
                if self.is_bool_term(*lhs, manager) || self.is_bool_term(*rhs, manager) {
                    self.rewrite_eq(*lhs, *rhs, ctx, manager)
                } else {
                    RewriteResult::Unchanged(term)
                }
            }
            _ => RewriteResult::Unchanged(term),
        }
    }

    fn name(&self) -> &str {
        "BoolRewriter"
    }

    fn can_handle(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(
            t.kind,
            TermKind::Not(_)
                | TermKind::And(_)
                | TermKind::Or(_)
                | TermKind::Implies(_, _)
                | TermKind::Ite(_, _, _)
                | TermKind::Eq(_, _)
        )
    }
}

#[cfg(test)]
mod tests;
