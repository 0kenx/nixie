//! `TheoryManager`: the scope half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl TheoryManager<'_> {
    /// The polarity a theory variable is currently assigned, or `None` if it is
    /// unassigned (not yet decided/propagated by the SAT core).
    #[inline]
    pub(crate) fn assigned_pol_of(&self, var: Var) -> Option<bool> {
        let idx = var.index();
        // `assigned_pol_cur` is constant within a manager (this map is never
        // cleared -- `assigned_level` is the liveness authority), so a stamp
        // equal to `cur` simply means "this var was set at some point".
        let stamp = *self.sat.assigned_pol_gen.get(idx)?;
        if stamp == self.sat.assigned_pol_cur {
            Some(self.sat.assigned_pol_val[idx])
        } else {
            None
        }
    }

    /// Record `var`'s current polarity (direct-indexed, generation-stamped).
    #[inline]
    pub(crate) fn set_assigned_polarity(&mut self, var: Var, polarity: bool) {
        let idx = var.index();
        if idx >= self.sat.assigned_pol_gen.len() {
            self.sat.assigned_pol_gen.resize(idx + 1, 0);
            self.sat.assigned_pol_val.resize(idx + 1, false);
        }
        self.sat.assigned_pol_gen[idx] = self.sat.assigned_pol_cur;
        self.sat.assigned_pol_val[idx] = polarity;
    }

    /// Index of `var` in `assignment_trail`, or `None` if it is not on it.
    #[inline]
    pub(crate) fn trail_idx_of(&self, var: Var) -> Option<usize> {
        match self.sat.trail_index.get(var.index()) {
            Some(&idx) if idx != u32::MAX => Some(idx as usize),
            _ => None,
        }
    }

    /// Record `var -> idx` in the shadow-trail index (direct-indexed).
    #[inline]
    pub(crate) fn trail_idx_set(&mut self, var: Var, idx: usize) {
        let slot = var.index();
        if slot >= self.sat.trail_index.len() {
            self.sat.trail_index.resize(slot + 1, u32::MAX);
        }
        self.sat.trail_index[slot] = idx as u32;
    }

    /// Whether `var` is currently assigned at some decision level (the
    /// liveness authority for shadow-trail entries and propagations).
    #[inline]
    pub(crate) fn is_level_assigned(&self, var: Var) -> bool {
        self.sat
            .assigned_level
            .get(var.index())
            .is_some_and(|&l| l != 0)
    }

    /// Record `var` as assigned at `level` (direct-indexed, `level + 1`).
    #[inline]
    pub(crate) fn set_assigned_level(&mut self, var: Var, level: u32) {
        let slot = var.index();
        if slot >= self.sat.assigned_level.len() {
            self.sat.assigned_level.resize(slot + 1, 0);
        }
        self.sat.assigned_level[slot] = level + 1;
    }

    /// Open one theory scope on the EUF, arithmetic and bit-vector solvers.
    ///
    /// Every push of the three solvers goes through here (and every pop through
    /// [`Self::pop_theory_scope`]) so that `derived_reasons` – which outlives
    /// this manager – tracks their true depth.  Counting scopes from
    /// `level_stack` instead would restart at zero for every manager, while a
    /// CDCL(T) search that ends in `Sat` never backtracks and therefore hands
    /// the next manager solvers that are still several scopes deep.
    pub(crate) fn push_theory_scope(&mut self) {
        self.memo.level_stack.push(self.memo.processed_count);
        self.memo
            .asserted_arith_eq_marks
            .push(self.memo.asserted_arith_eq_trail.len());
        self.memo
            .processed_lit_marks
            .push(self.memo.processed_lit_trail.len());
        self.memo
            .lazy_eq_marks
            .push(self.memo.lazy_eq_trail.len());
        // Every theory's scope push through the trait: the four built-in
        // slots in their established order, then any registered theory.
        for theory in self.theories.iter_mut() {
            theory.push();
        }
        self.accounting.derived_reasons.push_scope();
    }

    /// Close one theory scope on the EUF, arithmetic and bit-vector solvers,
    /// dropping the derived-equality explanations that belonged to it.
    pub(crate) fn pop_theory_scope(&mut self) {
        self.memo.level_stack.pop();
        // Retract the EUF-derived equality rows asserted inside this scope,
        // mirroring the arithmetic solver's own scope pop (which removed the
        // rows themselves).  Without this the memo would keep claiming rows
        // exist after a backtrack removed them, permanently suppressing
        // re-assertion of equalities whose rows are gone.
        if let Some(mark) = self.memo.asserted_arith_eq_marks.pop() {
            while self.memo.asserted_arith_eq_trail.len() > mark {
                if let Some(pair) = self.memo.asserted_arith_eq_trail.pop() {
                    self.memo.asserted_arith_eqs.remove(&pair);
                }
            }
        }
        // Same discipline for the per-literal processed guards: the scope pop
        // just rolled the theory solvers back, so literals processed inside
        // it must become processable again.
        if let Some(mark) = self.memo.processed_lit_marks.pop() {
            while self.memo.processed_lit_trail.len() > mark {
                if let Some(lit) = self.memo.processed_lit_trail.pop() {
                    self.memo.processed_lits.remove(&lit);
                }
            }
        }
        if let Some(mark) = self.memo.lazy_eq_marks.pop() {
            while self.memo.lazy_eq_trail.len() > mark {
                if let Some((var, prev)) = self.memo.lazy_eq_trail.pop() {
                    let idx = var.index();
                    if idx < self.memo.lazy_eq_reasons.len() {
                        self.memo.lazy_eq_reasons[idx] = prev;
                    }
                }
            }
        }
        for theory in self.theories.iter_mut() {
            theory.pop();
        }
        self.accounting.derived_reasons.pop_scope();
    }

    /// Rebuild all incremental theory state from the deduplicated shadow trail.
    ///
    /// Invoked when the SAT core overwrites a variable's assignment in place
    /// (flips a decision literal's polarity without a matching backtrack – a
    /// wrong assertion-level result from its conflict analysis).  The
    /// incremental EUF / arith / BV solvers still reflect the stale polarity and,
    /// because they support only level-scoped `pop` (not point removal of a
    /// single mid-level assertion), the stale fact cannot be surgically undone.
    /// We therefore reset the theory solvers and replay the corrected
    /// trail level by level, re-establishing exactly one push scope per decision
    /// level so subsequent `on_backtrack` pops stay aligned with `level_stack`.
    ///
    /// Replay continues through every level even after a conflict is found, so
    /// that `level_stack` ends fully populated (`current_level + 1` entries) and
    /// any later backtrack – to any level – pops a matching number of scopes.
    /// The first conflict encountered is remembered and returned; a returned
    /// `Conflict` triggers the SAT core to backtrack, which the now-consistent
    /// scope stack handles correctly.
    /// Re-run the assert-time eager bit-blasting after the embedded BV solver
    /// was reset (see [`Self::resync_theory_state`] and
    /// [`crate::solver::Solver::blast_bv_circuits_at_base_scope`]).  A reset
    /// wipes the clause database *and* the term→bits registry together –
    /// consistent – but the replay that follows re-interns atoms at scoped
    /// levels, and any circuit first wired there is popped by the next
    /// backtrack while its registry entry survives: the encode memo then skips
    /// rebuilding it and the atom is asserted against unwired bits (false
    /// `sat`, see `bv_soundness_integration::issue_17`).  Blasting the whole
    /// constraint vocabulary right after the reset, while no scope is open,
    /// makes the circuits permanent before the replay touches anything.
    pub(crate) fn blast_bv_vocabulary_at_base_scope(&mut self) {
        if !self.theories.bv().at_base_scope() {
            return;
        }
        // Unified generation: the vocabulary's circuits already live in the
        // main SAT core (permanent, base scope) and this re-blast would
        // target the *embedded* instance the manager alone can reach – two
        // var spaces aliased.  Nothing to rebuild: the unified memo survived
        // the reset (`BvSolver::reset_embedded_state`).
        if self.theories.bv().is_unified() {
            return;
        }
        let mut roots: Vec<TermId> = Vec::new();
        for c in self.tables.var_to_constraint.values() {
            match c {
                Constraint::Eq(l, r)
                | Constraint::Lt(l, r)
                | Constraint::Le(l, r)
                | Constraint::Gt(l, r)
                | Constraint::Ge(l, r) => {
                    roots.push(*l);
                    roots.push(*r);
                }
                Constraint::BoolApp(t) => roots.push(*t),
            }
        }
        let mut encoded = FxHashSet::default();
        for root in roots {
            super::super::encode::blast_bv_term(
                self.theories.bv(),
                root,
                self.manager,
                &mut encoded,
            );
        }
    }

    pub(crate) fn resync_theory_state(&mut self) -> TheoryCheckResult {
        // Materialize any live on-demand EUF explanations (at level > 0) BEFORE
        // `euf.reset()` discards the pre-reset proof forest, tagged by their
        // assigned level so the level-by-level replay below re-trails them.
        let mut preserved_lazy: Vec<(u32, Var, Lit, smallvec::SmallVec<[Lit; 8]>)> = Vec::new();
        if self.sat.current_level > 0 && !self.memo.lazy_eq_trail.is_empty() {
            let n = self.memo.lazy_eq_reasons.len();
            for vi in 0..n {
                if let Some((lit, _)) = &self.memo.lazy_eq_reasons[vi] {
                    let lit = *lit;
                    let var = Var::new(vi as u32);
                    if let Some(&stamp) = self.sat.assigned_level.get(vi)
                        && stamp != 0
                        && let Some(reasons) = self.explain_lazy_eq_propagation(lit)
                    {
                        preserved_lazy.push((stamp - 1, var, lit, reasons));
                    }
                }
            }
        }
        // Drop all incremental theory state and derived caches.
        //
        // EUF/BV/DL/arith are rebuilt wholesale (the congruence-loss backstop
        // this function exists for).
        //
        // NOTE: an earlier attempt replaced `arith.reset()` with a pop to the
        // base scope (keeping the interned rows so the replay below hits the
        // row cache) and had to be reverted: with rows surviving, the replay
        // is NOT equivalent to a fresh assert path – measured as read6 going
        // 0.18 s -> 22 s and fb_var_5_12 1.6 s -> timeout.  Root cause not
        // yet isolated (candidates: the Diophantine `int_equalities`
        // bookkeeping that `assert_eq` records per replay, or the
        // propagation-bound undo trail).  Do not re-apply without profiling
        // those paths.
        // Every theory's reset through the trait, except the bit-vector
        // solver's (below).
        for theory in self
            .theories
            .iter_mut()
            .filter(|theory| theory.id() != nixie_theories::TheoryId::BV)
        {
            theory.reset();
        }
        // Unified BV generation (`bv_unified`, Option A stage 1): the tables
        // name main-core vars whose base-scope circuits are permanent, so the
        // resync keeps them and drops only the embedded path's per-probe
        // state.  A full `Theory::reset` here would wipe the memo mid-search,
        // silently end the generation inside the solver while the owning
        // `Solver` still believes it is active, and make the next link pass
        // re-blast fresh duplicate circuits besides the surviving ones.
        if self.theories.bv().is_unified() {
            self.theories.bv().reset_embedded_state();
        } else {
            self.theories.bv().retract_assertions();
        }
        self.interned_bv_constants.clear();
        self.interned_string_constants.clear();
        self.bool_true_node = None;
        self.bool_false_node = None;
        // The proof forest these explanations were read out of is gone; the
        // equalities they justified are gone from the tableau with it.
        self.accounting.derived_reasons.clear();
        // The pops above undid every EUF-derived equality bound (they are
        // scoped), so the memo that claims they are asserted must go with
        // them; the replay re-asserts each surviving equality against its
        // (still cached) row.
        self.memo.asserted_arith_eqs.clear();
        self.memo.asserted_arith_eq_trail.clear();
        self.memo.asserted_arith_eq_marks = vec![0];
        self.memo.processed_lits.clear();
        self.memo.processed_lit_trail.clear();
        self.memo.processed_lit_marks = vec![0];
        self.memo.lazy_eq_reasons.clear();
        self.memo.lazy_eq_trail.clear();
        self.memo.lazy_eq_marks = vec![0];
        if let Some(ref mut idx) = self.arith_bound_prop {
            idx.atom_ver.fill(None);
        }
        if self.eager_interned {
            self.intern_all_euf_terms();
        }
        // Make the bit-vector circuits permanent again before the level-by-level
        // replay re-interns anything (see the method's docs).
        self.blast_bv_vocabulary_at_base_scope();

        // Rebuild the level-scope bookkeeping to match the current level.
        self.memo.level_stack = vec![0];
        self.memo.processed_count = 0;

        let max_level = self.sat.current_level;
        // Snapshot the trail so we can call `&mut self` methods while iterating.
        let trail = self.sat.assignment_trail.clone();
        let mut first_conflict: Option<TheoryCheckResult> = None;

        for lvl in 0..=max_level {
            if lvl > 0 {
                self.push_theory_scope();
                for &(plvl, var, lit, ref reasons) in &preserved_lazy {
                    if plvl == lvl {
                        self.record_lazy_eq_justification(
                            var,
                            lit,
                            super::state::LazyEqJustification::Materialized(reasons.clone()),
                        );
                    }
                }
            }
            for atom in trail.iter().filter(|a| a.level == lvl) {
                // `reset()` also clears the BV solver's mirror of outer
                // Boolean assignments.  Lazy-mode shadow trails contain every
                // SAT variable (not only theory atoms), so restore that mirror
                // before replaying the associated theory constraint.
                if let Some(term) = self.tables.var_to_term.get(atom.var.index()).copied() {
                    self.theories.bv().assert_bool_value(term, atom.is_positive);
                }
                let Some(constraint) = self.tables.var_to_constraint.get(&atom.var).cloned() else {
                    continue;
                };
                self.memo.processed_count += 1;
                let result =
                    self.process_constraint(atom.var, constraint, atom.is_positive, self.manager);
                if first_conflict.is_none() && matches!(result, TheoryCheckResult::Conflict(_)) {
                    first_conflict = Some(result);
                }
            }
        }

        first_conflict.unwrap_or(TheoryCheckResult::Sat)
    }
}
