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
use nixie_theories::euf::EufSolver;
use nixie_theories::fp::fold::{FpConstKey, FpFoldHost};
use nixie_theories::goal::{FpGoal, Goal, LemmaSink, LemmaTrailEntry, ModelSink};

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
