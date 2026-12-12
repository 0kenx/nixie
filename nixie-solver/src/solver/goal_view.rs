//! The views and write channels the orchestrator hands a theory's passes.
//!
//! A theory pass that reads or writes the asserted goal lives in
//! `nixie-theories` beside its theory, written against the read views
//! ([`Goal`], [`FpGoal`]) and write channels ([`LemmaSink`], [`ModelSink`])
//! defined in `nixie_theories::goal`. This file is the one place those views
//! and channels are implemented over the orchestrator's state, so what a
//! theory pass may read or change of the orchestrator is what is named here
//! (ADR 0030).

use crate::prelude::*;
use nixie_core::ast::{TermId, TermManager};
use nixie_sat::LBool;
use nixie_theories::arithmetic::parity::{IteDef, ParityHost};
use nixie_theories::array::axioms::ArrayAxiomHost;
use nixie_theories::euf::EufSolver;
use nixie_theories::fp::fold::{FpConstKey, FpFoldHost};
use nixie_theories::goal::{FpGoal, Goal, LemmaSink, LemmaTrailEntry, ModelSink};
use num_rational::{BigRational, Rational64};
use smallvec::SmallVec;

use super::EvalVal;
use super::Solver;
use super::trail::TrailOp;
use super::types::Model;

impl Solver {
    /// The assertion roots, as a theory's ground passes read them.
    pub(crate) fn goal(&self) -> Goal<'_> {
        Goal::new(&self.asserted.assertions)
    }

    /// The goal with the floating-point scan's per-assertion cache.
    pub(super) fn fp_goal(&mut self) -> FpGoal<'_> {
        FpGoal {
            assertions: &self.asserted.assertions,
            fp_constraint_cache: &mut self.fp.fp_constraint_cache,
        }
    }

    /// Drop the floating-point scan's cache (the assertion stack moved).
    pub(super) fn invalidate_fp_cache(&mut self) {
        self.fp.fp_constraint_cache.clear();
    }
}

impl From<LemmaTrailEntry> for TrailOp {
    fn from(entry: LemmaTrailEntry) -> Self {
        match entry {
            LemmaTrailEntry::DtAxiomInstance(term) => Self::DtAxiomInstanceAdded { term },
            LemmaTrailEntry::FpFoldLemma(term) => Self::FpFoldLemmaAdded { term },
            LemmaTrailEntry::ArithDefinedTerm(term) => Self::ArithDefinedTermAdded { term },
            LemmaTrailEntry::ParityScan {
                rows_len,
                watermark,
            } => Self::ParityScanAdded {
                rows_len,
                watermark,
            },
            LemmaTrailEntry::ParityLemma(term) => Self::ParityLemmaAdded { term },
            LemmaTrailEntry::ArrayAxiomInstance(term) => Self::ArrayAxiomInstanceAdded { term },
        }
    }
}

impl LemmaSink for Solver {
    fn assert_ground_lemma(&mut self, lemma: TermId, manager: &mut TermManager) {
        let lit = self.encode(lemma, manager);
        let _ = self.sat.add_clause([lit]);
    }

    fn ensure_atom(&mut self, term: TermId, manager: &mut TermManager) {
        let _ = self.encode(term, manager);
    }

    fn record_trail(&mut self, entry: LemmaTrailEntry) {
        self.scopes.trail.push(entry.into());
    }
}

impl FpFoldHost for Solver {
    fn assertions(&self) -> &[TermId] {
        &self.asserted.assertions
    }

    fn euf(&self) -> &EufSolver {
        &self.euf
    }

    fn declare_fp_const(&mut self, lit: TermId, key: FpConstKey) {
        self.euf.declare_fp_const(lit, key);
    }
}

impl ParityHost for Solver {
    fn assertions(&self) -> &[TermId] {
        &self.asserted.assertions
    }

    fn is_integer(&self) -> bool {
        self.arith.is_integer()
    }

    fn ite_defs(&self) -> &FxHashMap<TermId, IteDef> {
        &self.ite.ite_defs
    }

    fn extract_linear_terms(
        &self,
        term_id: TermId,
        scale: Rational64,
        terms: &mut SmallVec<[(TermId, Rational64); 4]>,
        constant: &mut BigRational,
        manager: &TermManager,
        overflow: &mut bool,
    ) -> Option<()> {
        Solver::extract_linear_terms(self, term_id, scale, terms, constant, manager, overflow)
    }
}

impl ArrayAxiomHost for Solver {
    fn assertions(&self) -> &[TermId] {
        &self.asserted.assertions
    }

    fn ground_instance_roots(&self) -> &FxHashSet<TermId> {
        &self.quant.ground_instance_roots
    }

    fn euf(&self) -> &EufSolver {
        &self.euf
    }

    fn has_atom(&self, atom: TermId) -> bool {
        self.atoms.term_to_var.contains_key(&atom)
    }

    fn decided_true_atoms(&self) -> FxHashSet<TermId> {
        self.atoms
            .term_to_var
            .iter()
            .filter(|(_, var)| self.sat.model_value(**var) == LBool::True)
            .map(|(&term, _)| term)
            .collect()
    }

    fn is_atom_root_false(&self, atom: TermId) -> bool {
        if let Some(&var) = self.atoms.term_to_var.get(&atom)
            && self.sat.model_value(var).is_false()
        {
            return self.sat.trail().level(var) == 0;
        }
        false
    }

    fn model_satisfies(&self, term: TermId, manager: &TermManager) -> bool {
        self.outcome.model.as_ref().is_some_and(|m| {
            matches!(
                self.eval_in_model(term, m, manager, 0),
                Some(EvalVal::Bool(true))
            )
        })
    }

    fn emit_collision_trichotomy(&mut self, lhs: TermId, rhs: TermId, manager: &mut TermManager) {
        Solver::emit_collision_trichotomy(self, lhs, rhs, manager);
    }

    fn record_array_lemma_stat(&mut self) {
        self.statistics.array_lemma_instances =
            self.statistics.array_lemma_instances.saturating_add(1);
    }
}

impl ModelSink for Model {
    fn get(&self, term: TermId) -> Option<TermId> {
        Model::get(self, term)
    }

    fn set(&mut self, term: TermId, value: TermId) {
        Model::set(self, term, value);
    }

    fn set_default(&mut self, term: TermId, value: TermId) {
        Model::set_default(self, term, value);
    }

    fn remove(&mut self, term: TermId) {
        Model::remove(self, term);
    }

    fn is_defaulted(&self, term: TermId) -> bool {
        Model::is_defaulted(self, term)
    }

    fn assignments(&self) -> &FxHashMap<TermId, TermId> {
        Model::assignments(self)
    }
}
