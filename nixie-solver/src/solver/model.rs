//! `Solver`: the model half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Get the proof (if proof generation is enabled and the result is unsat)
    #[must_use]
    pub fn get_proof(&self) -> Option<&Proof> {
        self.proof.as_ref()
    }

    /// Get the solver statistics
    #[must_use]
    pub fn get_statistics(&self) -> &Statistics {
        &self.statistics
    }

    /// Check satisfiability of the asserted formulas.
    ///
    /// Wraps the private `Solver::check_core` with the arithmetic-definition
    /// fixpoint.
    /// `div`/`mod`/numeric-`ite` terms are opaque atoms to the linear solver and
    /// only carry meaning once `Solver::instantiate_arith_axioms` has asserted
    /// their defining axioms.  `check_core` axiomatises everything reachable
    /// from the assertions up front, but a lemma generated *during* the search
    /// can internalise a fresh such term afterwards – an MBQI instantiation, or
    /// an array read-over-write lemma whose `ite` is Int-sorted.  Each round
    /// here supplies the missing definitions and re-solves; when no definition
    /// can be supplied (a symbolic divisor) the verdict degrades to `Unknown`
    /// rather than trusting an atom the SAT core treated as a free Boolean.
    ///
    /// # Repeating a check on an unchanged goal costs nothing
    ///
    /// One `check` is one MBQI search, and it leaves no trace of itself behind:
    /// the candidate pool, dedup filter, blind-instantiation guard and round
    /// budget are snapshotted on entry and restored on exit – see
    /// [`MBQIIntegration::restore_search_state`] for the field-by-field split
    /// between goal state and search state.
    ///
    /// Above that, a repeated query on a goal the caller has not touched is
    /// answered from the previous verdict rather than run again.  Re-running is
    /// not idempotent – the SAT solver keeps what it learned, so the second
    /// search ends on a different model, and a model-based instantiator handed a
    /// different model emits lemmas over ground terms that did not exist before
    /// – and those clauses can never be retracted, because the assertion stack
    /// never moved (task #28).  The cache is dropped by
    /// `Solver::invalidate_results`, the same hook that drops the model and
    /// unsat core beside it, and is additionally gated on a structural
    /// fingerprint of the goal; the `solver::verdict_cache` module carries the
    /// full argument for why it cannot go stale.  Everything the caller is
    /// entitled to keep across
    /// checks is kept: the asserted and lemma clauses, the Tseitin memo, the
    /// registered quantifiers, and any candidate registered outside a check.
    /// Audit accessors for the in-process false-sat circuit audit
    /// (`check_bv::nlz_audit`; see agent/memory/handoffs/2026-09-09-bv-false-sat.md).
    #[cfg(test)]
    pub(crate) fn trail_lit_value_audit(&self, lit: nixie_sat::Lit) -> nixie_sat::LBool {
        use nixie_sat::LBool;
        let v = self.sat.model_value(lit.var());
        if lit.is_neg() {
            match v {
                LBool::True => LBool::False,
                LBool::False => LBool::True,
                LBool::Undef => LBool::Undef,
            }
        } else {
            v
        }
    }

    #[cfg(test)]
    pub(crate) fn bv_debug_terms_for_audit(
        &self,
    ) -> impl Iterator<Item = (TermId, u32, &[nixie_sat::Var])> + '_ {
        self.bv.debug_bv_terms()
    }

    #[cfg(test)]
    pub(crate) fn bv_debug_bits_for_audit(&self, term: TermId) -> Option<&[nixie_sat::Var]> {
        self.bv.debug_bits(term)
    }

    /// Get the model (if sat)
    #[must_use]
    pub fn model(&self) -> Option<&Model> {
        self.outcome.model.as_ref()
    }

    /// Congruence-closed function-application entries from the EUF solver for
    /// the given function symbol id (crate-internal use only).
    ///
    /// Each entry's argument and result classes have already been canonicalized
    /// through the union-find, so callers building a `FuncInterp` get congruence
    /// applied for free (e.g. `f(a)` and `f(b)` collapse when `a = b`).  The
    /// `func_id` is the EUF function symbol id, which for an `Apply` term is the
    /// underlying value of the function-name `Spur` (`spur.into_inner().get()`).
    #[must_use]
    pub(crate) fn euf_function_entries(
        &self,
        func_id: u32,
    ) -> Vec<nixie_theories::euf::FuncAppEntry> {
        self.model_euf().function_application_entries(func_id)
    }

    /// The member lists of every congruence class of the E-graph state the
    /// model reads, built in one pass. Every entry of
    /// [`euf_function_entries`](Self::euf_function_entries) names its
    /// classes by the representatives this snapshot is indexed by, so one
    /// snapshot serves all the functions a model reading asks for.
    pub(crate) fn euf_class_members(&self) -> nixie_theories::euf::ClassMembers {
        self.model_euf().class_member_snapshot()
    }

    pub(crate) fn model_euf(&self) -> &EufSolver {
        self.model_euf_snapshot.as_deref().unwrap_or(&self.euf)
    }

    pub(crate) fn euf_class_terms(&self, term: TermId) -> Vec<TermId> {
        let euf = self.model_euf();
        let Some(node) = euf.term_to_node(term) else {
            return vec![term];
        };
        euf.class_members(euf.find_immutable(node))
            .into_iter()
            .filter_map(|node| euf.node_term(node))
            .collect()
    }

    pub(crate) fn euf_interned_terms(&self) -> Vec<TermId> {
        let euf = self.model_euf();
        euf.all_node_indices()
            .filter_map(|node| euf.node_term(node))
            .collect()
    }

    /// Get solver statistics (SAT counters plus the theory propagation
    /// count from the CDCL(T) layer's own statistics, and the embedded
    /// bit-vector search's counters beside the core's: one record for a
    /// whole run's search, whatever engine did it).
    #[must_use]
    pub fn stats(&self) -> nixie_sat::SolverStats {
        let mut stats = self.sat.stats().clone();
        stats.theory_propagations = self.statistics.theory_propagations;
        let nixie_theories::bv::EmbeddedStats {
            conflicts,
            decisions,
            propagations,
            restarts,
        } = self.bv.embedded_stats();
        stats.embedded_conflicts = conflicts;
        stats.embedded_decisions = decisions;
        stats.embedded_propagations = propagations;
        stats.embedded_restarts = restarts;
        stats
    }

    /// The solver's own statistics (the combination pass's counters).
    #[must_use]
    pub fn solver_statistics(&self) -> &Statistics {
        &self.statistics
    }

    /// The incremental bookkeeping across checks, with the SAT core's
    /// root-propagation counter (issue #102's `--stats` line).
    #[must_use]
    pub fn incremental_stats(&self) -> (IncrementalStats, u64) {
        (
            self.statistics.incremental,
            self.sat.stats().root_propagations,
        )
    }

    /// Absorb final counters from an out-of-band `nixie_sat::Solver` run.
    ///
    /// The CLI's DIMACS fast path solves a dedicated SAT core without this
    /// CDCL(T) solver; this forwards the counters so `--stats` (and the
    /// perf landing gate, `bench/perf_gate/run_gate.sh`) see the work that
    /// actually happened instead of zeros.
    pub fn absorb_sat_stats(&mut self, s: &nixie_sat::SolverStats) {
        self.sat.absorb_stats(s);
    }
}
