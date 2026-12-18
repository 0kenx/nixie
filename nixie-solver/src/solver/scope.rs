//! `Solver`: the scope half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Record a nullary `define-fun` alias (`name ≡ body`) for the solver's
    /// unit-equality representative machinery, without asserting anything.
    ///
    /// The Context no longer asserts `(= name body)` (quadratic ingestion on
    /// macro-heavy inputs; the equality is definitionally satisfiable and the
    /// parser inlines every use), but the unit-equality representative
    /// fold (`fold_unit_eq_reps`) still
    /// wants later assertions that carry the raw `body` DAG to fold onto the
    /// named representative – this feeds it exactly the entry the asserted
    /// equality used to produce.
    pub fn note_define_fun_alias(&mut self, name: TermId, body: TermId, manager: &mut TermManager) {
        let eq = manager.mk_eq(name, body);
        self.note_unit_eq_alias(eq, manager);
        self.asserted.define_fun_equations.push(eq);
    }

    /// Register a declared constant as an MBQI ground instantiation candidate.
    ///
    /// This must be called from the context layer whenever a `declare-const`
    /// command is processed, so that trigger-free quantifiers can be
    /// instantiated with constants that exist in scope.
    pub(crate) fn register_declared_const(&mut self, term: TermId, sort: SortId) {
        self.mbqi.register_declared_const(term, sort);
    }

    /// Assert multiple terms at once
    /// This is more efficient than calling assert() multiple times
    pub fn assert_many(&mut self, terms: &[TermId], manager: &mut TermManager) {
        for &term in terms {
            self.assert(term, manager);
        }
    }

    /// Get the number of assertions in the solver
    #[must_use]
    pub fn num_assertions(&self) -> usize {
        self.asserted.assertions.len()
    }

    /// Get the number of variables in the SAT solver
    #[must_use]
    pub fn num_variables(&self) -> usize {
        self.atoms.term_to_var.len()
    }

    /// Check if the solver has any assertions
    #[must_use]
    #[cfg(test)]
    pub(crate) fn has_assertions(&self) -> bool {
        !self.asserted.assertions.is_empty()
    }

    /// Get the current context level (push/pop depth)
    #[must_use]
    pub fn context_level(&self) -> usize {
        self.scopes.context_stack.len()
    }

    /// Whether unified-path assertions defer their blast to the next check
    /// (`NIXIE_BV_DEFER_BLAST`).
    pub(crate) fn bv_defer_blast_enabled(&self) -> bool {
        self.config.knobs.bv_defer_blast
    }

    /// Emit every deferred assertion raw (the assert-time semantics) and
    /// clear the deferral.  Window breakers and any check that cannot use
    /// the rewritten forms take this path.
    pub(crate) fn flush_deferred_bv_asserts_raw(&mut self, manager: &mut TermManager) {
        if self.bv_route.deferred_bv_asserts.is_empty() {
            return;
        }
        let deferred = core::mem::take(&mut self.bv_route.deferred_bv_asserts);
        for d in deferred {
            self.emit_assertion_clauses(d, manager);
            self.link_or_blast_bv_circuits(d, manager);
        }
    }

    /// Mark the deferral for raw flush at the next manager-touching point:
    /// `push` has no manager argument, and the raw emission must happen at
    /// the base scope – the next `assert` (which flushes before encoding)
    /// or `check` (which flushes before anything else) does it.  A pop that
    /// returns to the base scope also re-arms it via the same flag.
    pub(crate) fn defer_flush_raw(&mut self) {
        self.bv_route.deferred_flush_pending = !self.bv_route.deferred_bv_asserts.is_empty();
    }

    /// Push a context level
    pub fn push(&mut self) {
        self.arrays.certified_array_model = None;
        self.defer_flush_raw();
        self.bv_route.bv_preprocess_cache = None;
        // The interface-repair memo compares vocabulary *sizes*; a pop can
        // shrink the vocabulary back to a size a later assert re-reaches with
        // different content, so invalidate here (usize::MAX never matches).
        self.bv_route.last_iface_repair_vocab = usize::MAX;
        // A `push` opens a scope the previous verdict knew nothing about.  It
        // adds no assertion by itself, so the old model would still satisfy the
        // stack *at this instant* – but the only way to observe it is to ask
        // after the `assert`s that follow, by which time it is stale.  Dropping
        // it here rather than at the first following `assert` keeps the rule
        // stated once ("the verdict belongs to the stack it was computed on")
        // instead of depending on what the caller does next.
        self.invalidate_results();
        // A user scope ends any unified BV generation (Option A stage 1):
        // circuits added above the base scope would be retracted by the
        // matching `sat.pop()` while the BV memo entries stayed, the
        // pop-decapitation hazard of the embedded solver all over again.
        // Scope-journalled memo retraction is stage-2 work; until then,
        // scoped sessions keep the lazy embedded path from the first push.
        self.end_bv_unified_generation();
        self.bv_route.all_assertions_bv_fragment = false;
        self.scopes.context_stack.push(ContextState {
            set_terms_unconstrained: self.sets.set_terms_unconstrained,
            ff_terms_unconstrained: self.ff.ff_terms_unconstrained,
            num_assertions: self.asserted.assertions.len(),
            num_vars: self.atoms.var_to_term.len(),
            has_false_assertion: self.asserted.has_false_assertion,
            trail_position: self.scopes.trail.len(),
            num_mbqi_quantifiers: self.mbqi.num_quantifiers(),
            unowned_quantifier_seen: self.quant.unowned_quantifier_seen,
            arith_abstracted_big_const: self.arith_enc.arith_abstracted_big_const,
            num_ematch_quantifiers: self.ematch_engine.num_quantifiers(),
            has_quantifiers: self.quant.has_quantifiers,
            quantifier_uf_funcs: self.quant.quantifier_uf_funcs.clone(),
            has_bv_arith_ops: self.bv_route.has_bv_arith_ops,
            has_array_ops: self.arrays.has_array_ops,
            encode_depth_exceeded: self.asserted.encode_depth_exceeded,
            dt_axioms_incomplete: self.dt.axioms.dt_axioms_incomplete,
            array_theory_scope: self.arrays.array_theory.snapshot(),
            model_blocking_active: self.outcome.model_blocking_active,
            model_blocks_nongenuine: self.outcome.model_blocks_nongenuine,
        });
        self.sat.push();
        // No EUF / arithmetic scope is opened here on purpose.
        //
        // It used to be, and it was an *untracked* scope: it bypassed
        // `TheoryManager::push_theory_scope`, so the absolute depth counter in
        // `derived_reasons` did not see it, and the matching `Solver::pop`
        // resets the two solvers wholesale rather than popping (see the comment
        // there for why a single pop retracted an arbitrary search scope).  A
        // push with no pop, invisible to the one counter that tracks the true
        // depth, is exactly the shape of defect `rebase_theory_state` exists to
        // remove.
        //
        // Dropping it is behaviour-preserving: every `check` now rebases the
        // three theory solvers at its entry and re-derives their state from the
        // SAT trail, so nothing between this `push` and the next verdict can
        // observe the scope, and `pop` resets regardless.
        #[cfg(feature = "nlsat")]
        if let Some(nlsat) = &mut self.nlsat {
            nlsat.push();
        }
        self.debug_check_invariants("after push");
    }

    /// Pop a context level using trail-based undo
    pub fn pop(&mut self) {
        self.arrays.certified_array_model = None;
        self.defer_flush_raw();
        self.bv_route.bv_preprocess_cache = None;
        // Same reasoning as `push`: the size-based memo must not survive a
        // scope retraction.
        self.bv_route.last_iface_repair_vocab = usize::MAX;
        // Retracting a scope changes the parity-lemma basis (assertions of
        // the scope disappear; their rows and lemmas go with the trail ops).
        self.parity.bump_generation();
        if let Some(state) = self.scopes.context_stack.pop() {
            // The verdict on the table was computed against the scope being
            // retracted.  Its unsat core indexes an `assertions` vector this
            // call is about to truncate, so keeping it hands
            // `minimize_unsat_core` a dangling index (it panicked outright on
            // `(push)(assert)(check-sat)(pop)(get-unsat-core)`) and trips
            // `invariants::check_unsat_core` in the debug net below.  See
            // `invalidate_results` for the rule.
            self.invalidate_results();

            // Undo all operations in the trail since the push
            while self.scopes.trail.len() > state.trail_position {
                if let Some(op) = self.scopes.trail.pop() {
                    match op {
                        TrailOp::AssertionAdded { index } => {
                            if self.asserted.assertions.len() > index {
                                self.asserted.assertions.truncate(index);
                            }
                            if self.asserted.certificate_assertions.len() > index {
                                self.asserted.certificate_assertions.truncate(index);
                            }
                        }
                        TrailOp::NumericEqSplitPairAdded { pair } => {
                            // The trichotomy clause this entry deduped was
                            // emitted into the popped SAT scope and is gone
                            // with it; drop the key so a later check re-emits
                            // it (the memo's "persists forever" assumption
                            // only holds within one scope).
                            self.distinct.numeric_eq_split_pairs.remove(&pair);
                        }
                        TrailOp::NumericEqSplitPairDeferred { pair } => {
                            // The assertion carrying the pair went with the
                            // scope; so does its deferral, and the next
                            // `check` decides the pair afresh.
                            self.distinct.deferred_numeric_eq_splits.remove(&pair);
                        }
                        TrailOp::ArithConstAxiomPairAdded { pair } => {
                            // Same contract for the triangle axioms of
                            // `axiomatize_arith_constant_equalities`.
                            self.arith_enc.arith_const_axiom_pairs.remove(&pair);
                        }
                        TrailOp::VarCreated { term } => {
                            // Remove the term-to-var mapping
                            self.atoms.term_to_var.remove(&term);
                        }
                        TrailOp::ConstraintAdded { var } => {
                            // Remove the constraint.  Every site that records a
                            // parsed linear constraint for a variable also
                            // records this op for the same variable, so the two
                            // maps are retracted together – a surviving
                            // `var_to_parsed_arith` entry would keep feeding a
                            // retracted inequality to the arithmetic solver.
                            self.atoms.var_to_constraint.remove(&var);
                            self.atoms.var_to_parsed_arith.remove(&var);
                        }
                        TrailOp::FalseAssertionSet => {
                            // Reset the flag
                            self.asserted.has_false_assertion = false;
                        }
                        TrailOp::NamedAssertionAdded { index } => {
                            // Remove the named assertion
                            if self.asserted.named_assertions.len() > index {
                                self.asserted.named_assertions.truncate(index);
                            }
                        }
                        TrailOp::BvTermAdded { term } => {
                            // Remove the bitvector term
                            self.bv_route.bv_terms.remove(&term);
                        }
                        TrailOp::ArithTermAdded { term } => {
                            // Remove the arithmetic term
                            self.arith_enc.arith_terms.remove(&term);
                        }
                        TrailOp::DtVarConstructorAdded { term } => {
                            // Forget the constructor this variable was pinned
                            // to; keeping it would make a later, unrelated
                            // constructor equality look mutually exclusive with
                            // a retracted one and force a wrong `unsat`.
                            self.dt.dt_var_constructors.remove(&term);
                        }
                        TrailOp::TrackedCompoundAdded { term } => {
                            // Re-open this compound term for traversal: the
                            // theory-variable registrations the walk performed
                            // are themselves undone above, so the memo must go
                            // too or the sub-terms would never be re-registered.
                            self.atoms.tracked_compound_terms.remove(&term);
                        }
                        TrailOp::ArrayAxiomInstanceAdded { term } => {
                            // The lemma clause for this instance is retracted
                            // with the scope's clauses, so its dedup entry must
                            // go as well – otherwise a later scope would never
                            // re-assert an axiom it still needs.
                            self.arrays.axioms.array_axiom_instances.remove(&term);
                        }
                        TrailOp::LazySetRootsLen { len } => {
                            self.sets.lazy_set_roots.truncate(len);
                        }
                        TrailOp::SetAxiomsLen { len } => {
                            self.sets.asserted_set_axioms.truncate(len);
                            self.sets.asserted_set_axiom_set.clear();
                            self.sets
                                .asserted_set_axiom_set
                                .extend(self.sets.asserted_set_axioms.iter().copied());
                        }
                        TrailOp::ArithDefinedTermAdded { term } => {
                            // The defining lemmas for this `div`/`mod`/`ite`
                            // term are retracted with the scope's clauses, so
                            // the mark must go too: keeping it would let the
                            // honesty gate trust an atom whose meaning has just
                            // been dropped from the SAT core.
                            self.arith_enc.axioms.arith_defined_terms.remove(&term);
                        }
                        TrailOp::ParityScanAdded {
                            rows_len,
                            watermark,
                        } => {
                            // Take back the rows harvested in the popped
                            // scope and restore the assertion watermark so
                            // only assertions of the popped scope are
                            // re-scanned later.
                            self.parity.retract_scan(rows_len, watermark);
                        }
                        TrailOp::ParityLemmaAdded { term } => {
                            // The unit clause is retracted with the popped
                            // SAT scope; forget the dedup entry so a later
                            // scope re-emits the lemma if it still holds.
                            self.parity.retract_lemma(term);
                        }
                        TrailOp::FpFoldLemmaAdded { term } => {
                            // Same contract as the parity lemmas: the fold
                            // clause is retracted with the popped SAT scope;
                            // forget the dedup entry so a later scope can
                            // re-emit the (still valid) lemma.
                            self.fp.fold.fp_fold_lemmas.remove(&term);
                        }
                        TrailOp::ArithConstAxiomAdded { term, const_val } => {
                            // The triangle clauses for this `(term, const)` pair
                            // are retracted with the scope's clauses; drop the
                            // dedup mark so a later `check` re-axiomatizes it.
                            self.arith_enc
                                .arith_const_axiom_pairs
                                .remove(&(term, const_val));
                        }
                        TrailOp::CareSplitAdded { a, b } => {
                            self.distinct.care_split_pairs.remove(&(a, b));
                        }
                        TrailOp::DistinctSpecAdded => {
                            self.distinct.injective_distinct_specs.pop();
                        }
                        TrailOp::NumericDistinctSpecAdded => {
                            self.distinct.numeric_distinct_specs.pop();
                        }
                        TrailOp::HallLemmaAdded { lemma } => {
                            self.distinct.hall_lemmas.remove(&lemma);
                        }
                        TrailOp::ColocatedSplitPairAdded { pair } => {
                            self.distinct.colocated_split_done.remove(&pair);
                        }
                        TrailOp::DistinctGuardClauseAdded { term } => {
                            // The clause is retracted with the popped SAT scope; the dedup
                            // key goes with it.
                            self.distinct.distinct_guard_clauses.remove(&term);
                        }
                        TrailOp::EncodedTermAdded { term, previous } => {
                            // Take back exactly this one memo write.  `None`
                            // means the term's whole encoding was emitted inside
                            // this scope (forget it, so the next `encode`
                            // re-emits); `Some` means only the implication
                            // direction that *widened* the coverage was (restore
                            // the narrower coverage, whose clauses predate the
                            // push and survive `sat.pop()`).
                            match previous {
                                Some(entry) => {
                                    self.atoms.encoded_terms.insert(term, entry);
                                }
                                None => {
                                    self.atoms.encoded_terms.remove(&term);
                                }
                            }
                        }
                        TrailOp::UnpinnedUfAppAdded { term } => {
                            self.certify.unpinned_uf_apps.remove(&term);
                        }
                        TrailOp::ArrayIteDefined { term } => {
                            self.arrays.array_ite_definitions.remove(&term);
                        }
                        TrailOp::GroundInstancePrepared { term, conditional } => {
                            self.quant
                                .prepared_ground_instances
                                .remove(&(term, conditional));
                        }
                        TrailOp::GroundInstanceRootAdded { term } => {
                            self.quant.ground_instance_roots.remove(&term);
                        }
                        TrailOp::DtAxiomInstanceAdded { term } => {
                            // Same reasoning as the array axioms: the lemma
                            // clause is retracted with the scope's clauses, so
                            // its dedup entry must go too or a later scope would
                            // never re-assert a datatype axiom it still needs.
                            self.dt.axioms.dt_axiom_instances.remove(&term);
                        }
                    }
                }
            }

            // Use state to restore other fields
            self.asserted.assertions.truncate(state.num_assertions);

            // Every entailed-constant entry was justified by *some* assertion,
            // and the truncation above may have retracted it.  Dropping the map
            // wholesale (rather than journalling each entry) keeps a popped
            // `(assert (= n 5))` from making a later quantifier's `(< i n)`
            // look like the concrete bound `i <= 4` – an unsound expansion.
            // The next quantified assertion re-folds the surviving assertions,
            // so the only cost is one linear re-scan per `pop`.
            self.arith_enc.entailed_int_consts.clear();
            self.arith_enc.entailed_int_consts_upto = 0;
            self.atoms.var_to_term.truncate(state.num_vars);
            self.asserted.has_false_assertion = state.has_false_assertion;
            // Undo the `select`/`store` index entries encoded in this scope
            // (Stage 5 array theory).  Encode runs at `assert` time, so these
            // are not individual `TrailOp`s; the scope snapshot retracts them.
            self.arrays.array_theory.pop(state.array_theory_scope);
            // The blocking clauses are retracted by `self.sat.pop()` above;
            // roll the counter back in lockstep (see the field doc).
            self.outcome.model_blocking_active = state.model_blocking_active;
            self.outcome.model_blocks_nongenuine = state.model_blocks_nongenuine;
            // The FF tripwire is restored, not invariant: the dispatch
            // legitimately clears it when it answers a validated `Sat`,
            // and a `pop` must not inherit that cleared state into the
            // outer scope where the terms are unowned again (the next
            // `check` re-runs assert encoding from the trail anyway).
            self.ff.ff_terms_unconstrained = state.ff_terms_unconstrained;

            // Quantifier reasoning state: MBQI and the e-matching engine turn a
            // registered quantifier into hard ground lemmas, so a quantifier
            // whose only asserting scope has been popped must stop being
            // instantiated (it produced a false `unsat` otherwise).  Both
            // registries are append-only, so the push-time counts restore them
            // exactly.
            self.mbqi.truncate_quantifiers(state.num_mbqi_quantifiers);
            self.ematch_engine
                .truncate_quantifiers(state.num_ematch_quantifiers);
            self.quant.has_quantifiers = state.has_quantifiers;
            self.quant
                .quantifier_uf_funcs
                .clone_from(&state.quantifier_uf_funcs);
            self.quant.unowned_quantifier_seen = state.unowned_quantifier_seen;
            self.arith_enc.arith_abstracted_big_const = state.arith_abstracted_big_const;

            // Sticky encoder flags derived from the retracted assertions.
            self.bv_route.has_bv_arith_ops = state.has_bv_arith_ops;
            self.arrays.has_array_ops = state.has_array_ops;
            self.asserted.encode_depth_exceeded = state.encode_depth_exceeded;
            self.dt.axioms.dt_axioms_incomplete = state.dt_axioms_incomplete;
            // The set gate is raised by an assertion whose set constraints
            // this reduction does not cover. Retract the assertion and the
            // gap goes with it, so the flag has to come back down – it was
            // snapshotted on `push` and, until now, never restored, which
            // left every later `Sat` in the outer scope reading `Unknown`.
            // Conservative rather than wrong, but it made a `push`/`pop` pair
            // permanently poison the session.
            self.sets.set_terms_unconstrained = state.set_terms_unconstrained;

            // The Tseitin memo is retracted per entry, by the
            // `TrailOp::EncodedTermAdded` arm of the undo loop above – not
            // cleared wholesale, as it once was.  The clear was justified by
            // "`sat.pop()` retracts the definitional clauses of everything in
            // the memo", which holds only for entries written *inside* the
            // scope: an entry written outside keeps its clauses and (because
            // `TrailOp::VarCreated` is journalled) its SAT variable, so dropping
            // it made the next `encode` walk the term again and re-emit
            // byte-identical clauses that `nixie_sat::Solver::add_clause` cannot
            // recognise as duplicates – one extra copy of the encoding per
            // `(push)(pop)` pair, growing without bound (task #28).  See
            // `Solver::memoize_encoding` for why the journalled `previous` value
            // makes the per-entry retraction exact.
            self.sat.pop();

            // Drop the incremental theory state instead of popping one scope off
            // it, through the *same seam* the search-time rebase uses.
            //
            // Their scope stacks are NOT aligned with the assertion scopes: the
            // CDCL(T) search pushes one theory scope per *decision level* and
            // `TheoryManager::resync_theory_state` rebuilds the stack from
            // scratch, so after a `check` the depth bears no relation to the
            // depth `Solver::push` left behind.  A single `pop` here therefore
            // retracted an arbitrary search scope and left facts derived from the
            // retracted assertions committed – an MBQI instantiation lemma
            // (`f(7) = 1`) survived its scope and refuted the satisfiable
            // `(= (f k) 2)` that followed the `pop`.
            //
            // Resetting is safe because the theory state is fully re-derived on
            // every `check`: `Solver::check` builds a fresh `TheoryManager` and
            // `solve_with_theory` replays the *entire* SAT trail through it, so
            // each solver is repopulated from exactly the constraints that are
            // active in the current context – which is precisely what
            // [`Self::rebase_theory_state`] documents and does.
            //
            // Routing through it (rather than repeating three of its five lines
            // here) is what keeps the two teardowns from drifting: this site used
            // to reset `euf` and `arith` and clear `derived_reasons` but *not*
            // reset `bv`, so a bit-vector unit fact pinned at the BV solver's own
            // base level (`assert_const` for `x = 5`) outlived the scope that
            // asserted it, until the next `check`'s rebase happened to clear it.
            // The `sat.backtrack_to_root()` the rebase performs first is a no-op
            // here: `sat.pop()` above already ends at decision level 0, and
            // `Trail::backtrack_to_with_callback` returns immediately when asked
            // for a level it is already at – in particular it does not disturb
            // the propagation head that `sat.pop()` deliberately rewound.
            self.rebase_theory_state(RebaseReason::Pop);
            #[cfg(feature = "nlsat")]
            if let Some(nlsat) = &mut self.nlsat {
                nlsat.pop();
            }

            #[cfg(debug_assertions)]
            self.debug_assert_scope_restored(&state);
            // Structural counterpart to the scope check above: the undo trail
            // must have left the term/variable maps, the side tables and the
            // remaining context snapshots mutually consistent.
            self.debug_check_invariants("after pop");
        }
    }

    /// Reset the solver
    pub fn reset(&mut self) {
        self.arrays.reset();
        self.user_state = user_propagation::UserState::default();
        self.sat.reset();
        self.outcome.reset();
        self.euf.reset();
        self.arith.reset();
        // `Theory::reset` on the BV solver ends any unified generation from
        // the theory side; the solver-side flag follows here.
        self.bv.reset();
        self.bv_route.reset();
        self.distinct.reset();
        self.arith_enc.reset();
        self.diff.reset();
        self.derived_reasons.clear();
        // Quantifier reasoning state must be cleared too: leaving the previous
        // problem's quantifiers, e-matching triggers, Skolem candidates, and the
        // `has_quantifiers` flag in place would make a subsequent `check` apply
        // stale quantifiers (and take the MBQI path) for a brand-new formula –
        // a correctness defect.  Rebuild the engines from scratch.
        self.mbqi = MBQIIntegration::new();
        self.ematch_engine = EmatchingEngine::new(EmatchingConfig::default());
        self.quant.reset();
        #[cfg(feature = "nlsat")]
        {
            self.nlsat = None;
        }
        self.atoms.reset();
        self.asserted.reset();
        self.sets.reset();
        self.invalidate_results();
        self.scopes.reset();
        // `reset` clears the logic without going through `set_logic`, so it owes
        // the same announcement every setter in `solver::config` makes.
        self.settings_changed();
        self.ite.reset();
        self.parity.reset();
        self.dt.reset();
        self.fp.reset();
        self.certify.reset();
        self.debug_check_invariants("after reset");
        // Registered theories follow the same discipline as the built-ins.
        for theory in self.registered_theories.iter_mut() {
            theory.reset();
        }
    }

    /// Register a theory solver that integrates through
    /// [`Theory`](nixie_theories::Theory) alone (issue #59).
    ///
    /// The theory hears every term the SAT core asserts, with its polarity,
    /// through [`Theory::assert_true`] / [`Theory::assert_false`] (only for
    /// terms it [`Theory::can_handle`]); its [`Theory::push`], [`Theory::pop`]
    /// and [`Theory::reset`] follow the search's scopes; and its
    /// [`Theory::check`] runs at every final check, after the built-in
    /// theories' own. A check's `Unsat` over the theory's terms becomes a
    /// conflict clause through the path every theory's does; an `Unknown`
    /// makes the answer `Unknown`, never a `Sat` the theory did not give.
    ///
    /// Nothing in the theory manager changes for a theory added this way;
    /// `spec/system/architecture.md` §5 reproduces this example.
    ///
    /// # Example
    ///
    /// A theory with a budget: satisfiable until it has been shown more than
    /// `max` atoms, then honest about not knowing – and so is the solver.
    ///
    /// ```
    /// use nixie_core::ast::{TermId, TermManager};
    /// use nixie_solver::{Solver, SolverResult};
    /// use nixie_theories::{Theory, TheoryCheckResult, TheoryId};
    ///
    /// struct AtomBudget {
    ///     max: usize,
    ///     shown: Vec<TermId>,
    ///     marks: Vec<usize>,
    /// }
    ///
    /// impl Theory for AtomBudget {
    ///     fn id(&self) -> TheoryId {
    ///         TheoryId::Bool
    ///     }
    ///     fn name(&self) -> &str {
    ///         "atom-budget"
    ///     }
    ///     fn can_handle(&self, _term: TermId) -> bool {
    ///         true
    ///     }
    ///     fn assert_true(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
    ///         self.shown.push(term);
    ///         Ok(TheoryCheckResult::Sat)
    ///     }
    ///     fn assert_false(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
    ///         self.shown.push(term);
    ///         Ok(TheoryCheckResult::Sat)
    ///     }
    ///     fn check(&mut self) -> nixie_core::Result<TheoryCheckResult> {
    ///         Ok(if self.shown.len() > self.max {
    ///             TheoryCheckResult::Unknown // never a `Sat` it cannot back
    ///         } else {
    ///             TheoryCheckResult::Sat
    ///         })
    ///     }
    ///     fn push(&mut self) {
    ///         self.marks.push(self.shown.len());
    ///     }
    ///     fn pop(&mut self) {
    ///         if let Some(mark) = self.marks.pop() {
    ///             self.shown.truncate(mark);
    ///         }
    ///     }
    ///     fn reset(&mut self) {
    ///         self.shown.clear();
    ///         self.marks.clear();
    ///     }
    /// }
    ///
    /// let mut solver = Solver::new();
    /// solver.register_theory(Box::new(AtomBudget {
    ///     max: 0,
    ///     shown: Vec::new(),
    ///     marks: Vec::new(),
    /// }));
    /// assert_eq!(
    ///     solver.registered_theories().collect::<Vec<_>>(),
    ///     vec!["atom-budget"]
    /// );
    ///
    /// let mut manager = TermManager::new();
    /// let x = manager.mk_var("x", manager.sorts.int_sort);
    /// let zero = manager.mk_int(0);
    /// solver.assert(manager.mk_gt(x, zero), &mut manager);
    /// // One atom shown, budget 0: the theory does not know, and neither
    /// // does the solver.
    /// assert_eq!(solver.check(&mut manager), SolverResult::Unknown);
    /// ```
    pub fn register_theory(&mut self, theory: Box<dyn nixie_theories::Theory>) {
        self.registered_theories.push(theory);
    }

    /// Whether this solver routes pure QF_BV goals through the unified
    /// main core instead of the eager embedded dispatch.
    ///
    /// [`SolverConfig::bv_dispatch_unified`] decides: `Some(b)` is this
    /// solver's own setting, `None` the `NIXIE_BV_DISPATCH_UNIFIED` knob's
    /// value (default on – see `knobs::SolverKnobs::bv_dispatch_unified`). Per
    /// solver, so two solvers in one process can route differently
    /// (issue #55).
    #[must_use]
    pub fn bv_dispatch_unified(&self) -> bool {
        self.config
            .bv_dispatch_unified
            .unwrap_or(self.config.knobs.bv_dispatch_unified)
    }

    /// The theories registered through [`Solver::register_theory`], by name.
    pub fn registered_theories(&self) -> impl Iterator<Item = &str> {
        self.registered_theories.iter().map(|t| t.name())
    }
}
