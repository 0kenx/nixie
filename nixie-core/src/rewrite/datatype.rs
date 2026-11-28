//! Datatype/ADT Term Rewriter
//!
//! This module provides rewriting rules for algebraic data type expressions:
//! - Selector-constructor simplification: `sel_i(C(args)) → args[i]`
//! - Tester simplification: `is_C(C(args)) → true`
//! - Constructor equality simplification
//!
//! # Theory Background
//!
//! Algebraic Data Types (ADTs) in SMT-LIB support:
//! - Constructors: Create values of the datatype
//! - Selectors: Extract fields from constructed values
//! - Testers: Test which constructor was used

use super::{RewriteContext, RewriteResult, Rewriter};
use crate::SortId;
use crate::ast::{TermId, TermKind, TermManager};
use crate::interner::Spur;
use crate::prelude::*;

/// Datatype rewriter for ADT simplification
#[derive(Debug, Clone)]
pub struct DatatypeRewriter {
    /// Enable selector-constructor simplification
    pub simplify_selectors: bool,
    /// Enable tester simplification
    pub simplify_testers: bool,
    /// Enable constructor-based equality
    pub constructor_eq: bool,
    /// Cache for constructor-selector mapping: constructor name -> list of selector names
    selector_cache: FxHashMap<Spur, Vec<Spur>>,
    /// Cache for constructor-tester mapping: constructor name -> tester name
    tester_cache: FxHashMap<Spur, Spur>,
}

impl Default for DatatypeRewriter {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeRewriter {
    /// Create a new datatype rewriter
    pub fn new() -> Self {
        Self {
            simplify_selectors: true,
            simplify_testers: true,
            constructor_eq: true,
            selector_cache: FxHashMap::default(),
            tester_cache: FxHashMap::default(),
        }
    }

    /// Create with all optimizations enabled
    pub fn aggressive() -> Self {
        Self {
            simplify_selectors: true,
            simplify_testers: true,
            constructor_eq: true,
            selector_cache: FxHashMap::default(),
            tester_cache: FxHashMap::default(),
        }
    }

    /// Register constructor info for selector lookup
    pub fn register_constructor(&mut self, constructor: Spur, selectors: Vec<Spur>, tester: Spur) {
        self.selector_cache.insert(constructor, selectors);
        self.tester_cache.insert(constructor, tester);
    }

    /// Check if a term is a constructor application
    fn is_constructor(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };
        matches!(t.kind, TermKind::DtConstructor { .. })
    }

    /// Find the index of a selector within a constructor
    fn find_selector_index(&self, constructor: Spur, selector: Spur) -> Option<usize> {
        if let Some(selectors) = self.selector_cache.get(&constructor) {
            return selectors.iter().position(|s| *s == selector);
        }
        None
    }

    /// Rewrite selector application
    /// sel_i(C(a0, a1, ..., an)) → a_i (if sel_i is the i-th selector of C)
    fn rewrite_selector(
        &mut self,
        selector: Spur,
        arg: TermId,
        result_sort: SortId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // Convert Spur to String upfront to avoid borrow issues
        let sel_str = manager.resolve_str(selector).to_string();

        if !self.simplify_selectors {
            return RewriteResult::Unchanged(manager.mk_dt_selector(&sel_str, arg, result_sort));
        }

        let Some(t) = manager.get(arg).cloned() else {
            return RewriteResult::Unchanged(manager.mk_dt_selector(&sel_str, arg, result_sort));
        };

        match &t.kind {
            TermKind::DtConstructor {
                constructor, args, ..
            } => {
                // Check if this selector corresponds to a field of this constructor
                if let Some(index) = self.find_selector_index(*constructor, selector)
                    && index < args.len()
                {
                    ctx.stats_mut().record_rule("dt_selector_constructor");
                    return RewriteResult::Rewritten(args[index]);
                }
                RewriteResult::Unchanged(manager.mk_dt_selector(&sel_str, arg, result_sort))
            }
            // sel(ite(c, t, e)) → ite(c, sel(t), sel(e))
            TermKind::Ite(cond, then_br, else_br) => {
                ctx.stats_mut().record_rule("dt_selector_ite");
                let sel_then = manager.mk_dt_selector(&sel_str, *then_br, result_sort);
                let sel_else = manager.mk_dt_selector(&sel_str, *else_br, result_sort);
                RewriteResult::Rewritten(manager.mk_ite(*cond, sel_then, sel_else))
            }
            _ => RewriteResult::Unchanged(manager.mk_dt_selector(&sel_str, arg, result_sort)),
        }
    }

    /// Rewrite tester application
    /// is_C(C(args)) → true
    /// is_C(D(args)) → false (if C ≠ D and same datatype)
    fn rewrite_tester(
        &mut self,
        constructor: Spur,
        arg: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        // Convert Spur to String upfront to avoid borrow issues
        let con_str = manager.resolve_str(constructor).to_string();

        if !self.simplify_testers {
            return RewriteResult::Unchanged(manager.mk_dt_tester(&con_str, arg));
        }

        let Some(t) = manager.get(arg).cloned() else {
            return RewriteResult::Unchanged(manager.mk_dt_tester(&con_str, arg));
        };

        match &t.kind {
            TermKind::DtConstructor {
                constructor: arg_con,
                ..
            } => {
                // Check if tester matches constructor
                if *arg_con == constructor {
                    ctx.stats_mut().record_rule("dt_tester_true");
                    return RewriteResult::Rewritten(manager.mk_true());
                }
                // Different constructors → false (assuming same datatype)
                ctx.stats_mut().record_rule("dt_tester_false");
                RewriteResult::Rewritten(manager.mk_false())
            }
            // is_C(ite(cond, t, e)) → ite(cond, is_C(t), is_C(e))
            TermKind::Ite(cond, then_br, else_br) => {
                ctx.stats_mut().record_rule("dt_tester_ite");
                let test_then = manager.mk_dt_tester(&con_str, *then_br);
                let test_else = manager.mk_dt_tester(&con_str, *else_br);
                RewriteResult::Rewritten(manager.mk_ite(*cond, test_then, test_else))
            }
            _ => RewriteResult::Unchanged(manager.mk_dt_tester(&con_str, arg)),
        }
    }

    /// Rewrite constructor equality
    /// C(a1, ..., an) = C(b1, ..., bn) → a1=b1 ∧ ... ∧ an=bn
    /// C(args) = D(args') → false (if C ≠ D)
    fn rewrite_constructor_eq(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        ctx: &mut RewriteContext,
        manager: &mut TermManager,
    ) -> RewriteResult {
        if !self.constructor_eq {
            return RewriteResult::Unchanged(manager.mk_eq(lhs, rhs));
        }

        let (Some(lhs_t), Some(rhs_t)) = (manager.get(lhs).cloned(), manager.get(rhs).cloned())
        else {
            return RewriteResult::Unchanged(manager.mk_eq(lhs, rhs));
        };

        match (&lhs_t.kind, &rhs_t.kind) {
            (
                TermKind::DtConstructor {
                    constructor: lhs_con,
                    args: lhs_args,
                    ..
                },
                TermKind::DtConstructor {
                    constructor: rhs_con,
                    args: rhs_args,
                    ..
                },
            ) => {
                // Same constructor: decompose into field equalities
                if lhs_con == rhs_con && lhs_args.len() == rhs_args.len() {
                    if lhs_args.is_empty() {
                        // Nullary constructor: always equal
                        ctx.stats_mut().record_rule("dt_eq_nullary");
                        return RewriteResult::Rewritten(manager.mk_true());
                    }
                    ctx.stats_mut().record_rule("dt_eq_decompose");
                    let equalities: Vec<_> = lhs_args
                        .iter()
                        .zip(rhs_args.iter())
                        .map(|(&a, &b)| manager.mk_eq(a, b))
                        .collect();
                    return RewriteResult::Rewritten(manager.mk_and(equalities));
                }
                // Different constructors: always false
                if lhs_con != rhs_con {
                    ctx.stats_mut().record_rule("dt_eq_diff_constructor");
                    return RewriteResult::Rewritten(manager.mk_false());
                }
                RewriteResult::Unchanged(manager.mk_eq(lhs, rhs))
            }
            _ => RewriteResult::Unchanged(manager.mk_eq(lhs, rhs)),
        }
    }

    /// Check if this is an equality between datatype terms
    fn is_datatype_eq(&self, lhs: TermId, rhs: TermId, manager: &TermManager) -> bool {
        self.is_constructor(lhs, manager) || self.is_constructor(rhs, manager)
    }
}

impl Rewriter for DatatypeRewriter {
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
            TermKind::DtSelector { selector, arg } => {
                // Get the result sort from the term
                let result_sort = t.sort;
                self.rewrite_selector(*selector, *arg, result_sort, ctx, manager)
            }
            TermKind::DtTester { constructor, arg } => {
                self.rewrite_tester(*constructor, *arg, ctx, manager)
            }
            TermKind::Eq(lhs, rhs) => {
                if self.is_datatype_eq(*lhs, *rhs, manager) {
                    self.rewrite_constructor_eq(*lhs, *rhs, ctx, manager)
                } else {
                    RewriteResult::Unchanged(term)
                }
            }
            _ => RewriteResult::Unchanged(term),
        }
    }

    fn name(&self) -> &str {
        "DatatypeRewriter"
    }

    fn can_handle(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(
            t.kind,
            TermKind::DtSelector { .. } | TermKind::DtTester { .. } | TermKind::Eq(_, _)
        )
    }
}

#[cfg(test)]
mod tests;
