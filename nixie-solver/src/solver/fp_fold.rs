//! Thin orchestrator dispatcher for floating-point constant folding.
//!
//! Both the term-level folding and the lemma driver live in
//! `nixie_theories::fp::fold`, written against
//! [`nixie_theories::fp::fold::FpFoldHost`] (ADR 0030). This shim hands the
//! driver its scoped [`FpFoldState`] and re-exports the pure helpers the
//! other solver modules reach through this module's name.

use nixie_core::ast::TermManager;
pub(super) use nixie_theories::fp::fold::{
    eval_rational, fp_const_key, fp_const_value, fp_value_rational, rational_to_fp,
};

use super::Solver;

impl Solver {
    /// One round of FP constant folding, delegated to `nixie_theories::fp::fold`.
    pub(super) fn instantiate_fp_folds(&mut self, manager: &mut TermManager) -> bool {
        let mut fold = core::mem::take(&mut self.fp.fold);
        let added = fold.instantiate_fp_folds(self, manager);
        self.fp.fold = fold;
        added
    }
}
