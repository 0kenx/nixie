//! `Solver`: the solve half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Solve the currently registered clause set without assumptions.
    pub fn solve(&mut self) -> SolverResult {
        // Env-gated CNF snapshot (blast-vs-search split tool): the first
        // solve entry writes the current formula – live clauses plus
        // level-0 trail units – to `NIXIE_DUMP_CNF`'s path. One-shot per
        // process.
        #[cfg(feature = "std")]
        if let Some(path) = crate::diagnostics::diag().dump_cnf {
            use core::sync::atomic::{AtomicBool, Ordering};
            static DUMPED: AtomicBool = AtomicBool::new(false);
            if !DUMPED.swap(true, Ordering::Relaxed) {
                self.debug_dump_cnf(path);
            }
        }
        #[cfg(feature = "clause-traffic")]
        let _traffic_session = self.begin_clause_traffic_session();
        #[cfg(feature = "bcp-groups")]
        self.clear_watch_group_history();
        // Defensive deferral flush: a bulk loader that aborted between
        // `begin_deferred_big` and `finish_deferred_big` must not reach
        // propagation with an unmaterialized graph (a missing BIG edge is
        // a lost binary implication).  Same for the long-watch deferral –
        // an unwatched clause is a missed propagation or conflict.
        self.finish_deferred_big();
        self.finish_deferred_watches();
        // A prior `add_clause` reintroduced a BVE-eliminated variable with no
        // sound way to honor it: refuse rather than risk a wrong verdict.
        if self.fatal_error.is_some() {
            return SolverResult::Unknown;
        }
        // LRAT: emit the derived units that `add_clause`'s effective-unit
        // path deferred during parsing. Safe here – the original-clause
        // prefix is complete, so these derived ids start past it. Must run
        // before the initial propagation below: that propagate's own unit
        // flushes reference these literals as antecedents, and the search's
        // first RUP chains reference their unit ids.
        self.flush_pending_parse_units();
        // Check if trivially unsatisfiable
        if self.trivially_unsat {
            self.drat_emit_empty(None);
            return SolverResult::Unsat;
        }

        // Initial propagation
        if let Some(conflict) = self.propagate() {
            // The conflict clause is required to seed the LRAT hint chain for
            // the final empty clause. Dropping it emitted `0 0` after initial
            // propagation, which is not a proof even though the verdict is
            // genuinely UNSAT.
            self.drat_emit_empty(Some(conflict));
            return SolverResult::Unsat;
        }

        // Cancellation entry gate (cadical `terminated_asynchronously` at
        // loop top, hoisted to the pre-search phase): a flag already raised
        // before `solve()` must abandon *before* the preprocessing passes,
        // not after burning through their budgets. The search loop re-checks
        // every iteration; the passes themselves are budgeted, so a flag
        // raised mid-preprocessing is honored at the latest when the loop is
        // entered.
        if self.should_stop_search() {
            return SolverResult::Unknown;
        }

        // Lucky pre-solving (CaDiCaL `lucky_phases`): try to satisfy the
        // formula without search via a small set of structured phase guesses
        // (uniform / Horn / ordered-with-flip). On by default, matching
        // CaDiCaL – each strategy is soundness-preserving (a pure scan or a
        // single-literal-at-a-time probe that bails to the root on failure, so
        // a doomed guess never perturbs the watched-literal state).
        // BIG slack posture at solve entry: after a deferred bulk load the
        // graph was just CSR-built exact-size by `finish_deferred_big`, so
        // this is a no-op margin drop; for incremental callers that
        // attached clauses since the last rebuild it releases the overflow
        // lists' capacity slack before the search's transients stack on
        // top. Trajectory-neutral (contents and order untouched).
        self.binary_graph.shrink();
        // Same posture for the clause arena's `Vec`-doubling overshoot: the
        // parser appends clause by clause, so the last doubling can leave
        // capacity ≈ 2× live right as the search's first transients (walk
        // rounds, elimination scratch) stack on top. Capacity-only trim;
        // ids and bytes untouched.
        self.clauses.trim_arena_slack();
        if self.config.enable_lucky {
            match self.lucky_phases() {
                Some(SolverResult::Sat) => {
                    self.save_model();
                    // The eliminations of an earlier call retired clauses
                    // this assignment must still satisfy.
                    if let Some((entry, lits)) = self.first_unsatisfied_retired_clause() {
                        self.debug_fail_reconstruction(entry, &lits);
                        return SolverResult::Unknown;
                    }
                    return SolverResult::Sat;
                }
                Some(SolverResult::Unsat) => return SolverResult::Unsat,
                _ => {}
            }
        }

        if self.presearch_backward_simplify() {
            return SolverResult::Unsat;
        }

        // Bounded variable elimination (cadical `elim.cpp` port,
        // `solver/eliminate.rs`): collapses the original clause set via
        // resolution + interleaved subsumption rounds before search, with a
        // growing elimination bound. Re-armed mid-search from the conflict
        // handler whenever new units or removed/shrunken original clauses
        // appear. Runs at level 0 / base scope only. Scheduled *after* lucky
        // pre-solving: a lucky guess is a pure scan that answers some
        // structured families (Simon) in microseconds, which the elimination
        // phase would otherwise bury under seconds of occurrence-list work
        // before the guess ever runs.
        // Conflict scheduling (cadical parity, see
        // `SolverConfig::presearch_collapse`): with the default `false`, the
        // pre-search fixpoint, the ELS one-shot and the inprocess/vivify
        // pre-passes are all skipped; the conflict handlers schedule them
        // instead (`eliminating()`'s first-phase arm fires once `lim_elim`
        // is crossed, and `try_scheduled_elimination` runs the one-shot ELS
        // alongside the first phase).
        let sched_parity = !self.config.presearch_collapse;

        // Pre-search equivalent-literal extraction at full effort (kissat
        // `probe_initially` shape; follow-up to the 2026-09-05 study):
        // iterate the ELS round – BIG refresh, AND/XOR gate-congruence
        // augmentation, SCC fold, clause rewrite – to a fixpoint (bounded)
        // *before* search, instead of the single mid-search one-shot at
        // `lim_elim`.  Equivalences extracted here shrink the formula the
        // search actually sees (kissat merges ~27 % of 6s167-opt's variables
        // this way pre-search; our mid-search one-shot measured 0.349× on
        // that file but −9 files at cap corpus-wide).  Consumes the
        // one-shot latch so the mid-search slot does not fire a second ELS
        // on top (the arm under test is "pre-search extraction", not
        // "pre-search + mid-search").  Soundness gates identical to the
        // round's own (level 0 by construction here, base scope, no proof,
        // theory-safe under freeze-set collapse).
        if self.config.els_presearch
            && self.config.enable_equiv_substitution
            && self.destructive_preprocessing_safe()
        {
            self.recon.did_equiv_subst = true;
            for _ in 0..ELS_PRESEARCH_MAX_ROUNDS {
                let subst_before = self.stats.substitutions;
                let orig_before = self.clauses.num_original();
                if self.substitute_equivalent_literals_round() == equiv::SubstOutcome::Unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                if self.trivially_unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                // Fixpoint: a round that folded no equivalences and retired
                // no original clause has nothing new to feed the next
                // round's congruence detection.
                if self.stats.substitutions == subst_before
                    && self.clauses.num_original() == orig_before
                {
                    break;
                }
            }
        }

        if self.config.enable_bve && !sched_parity {
            // Iterate elimination phases to a fixpoint before search
            // (cadical's preprocessing interleaves elim/subsume rounds
            // back-to-back; a single bound-0 phase leaves most of the
            // collapse on the table and the mid-search schedule then waits
            // `elim_interval * (phases + 1)` conflicts for the next one).
            // Each completed phase grows the elimination bound and re-marks
            // every variable, so `eliminate_phase` itself reports when
            // another phase is worth running via `eliminating()`.
            while self.eliminating_presearch() {
                if self.eliminate_phase() == equiv::SubstOutcome::Unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                if self.trivially_unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                if self.recon.elim_finished {
                    break;
                }
            }
        }
        // Structured bounded variable addition (k-way common-literal-set
        // extraction): one-shot pre-search introduction of aux vars that
        // merge clause groups sharing a common part.  The encoding is
        // equisatisfiable AND model-preserving in both directions (see
        // `solver/bva.rs`), so no reconstruction record is needed.  Slice
        // gates inside the pass: level 0, base scope, no theory, no proof
        // tracer, bounded budgets.  Default off.
        if self.config.enable_sbva || self.config.knobs.sbva {
            let (added, saved) = self.structured_bva();
            if added > 0 {
                #[cfg(feature = "std")]
                tracing::debug!("c [bva] introduced={} literals_saved={}", added, saved);
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }
        // Pre-search XOR (parity) reasoning, phase-seeding slice
        // (`solver/xor.rs`): detect strict parity-class clause groups,
        // Gaussian-eliminate the GF(2) system, seed phases with the
        // solution.  Sound by construction (phases are preferences; no
        // verdicts produced – an inconsistent system is traced, not
        // answered, pending a proof story).  Telemetry: 22 standing-corpus
        // files carry strict groups, incl. mdp-28-14 (one of the four
        // unsolved).  Default off pending the corpus A/B.
        if self.config.enable_xor_reasoning || self.config.knobs.xor {
            let (constraints, seeded, inconsistent) = self.xor_phase_seed();
            if constraints > 0 {
                #[cfg(feature = "std")]
                tracing::debug!(
                    "c [xor] constraints={constraints} seeded_phases={seeded} inconsistent={inconsistent}"
                );
            }
        }
        // XOR-aware failed-literal probing (`solver/xor.rs::xor_probe`):
        // build the GF(2) matrix, force pinned units, probe both
        // polarities of every matrix variable with CNF+XOR propagation.
        // Sound by construction (probe pattern: only conflict-derived
        // units survive at level 0); no verdicts beyond the level-0 unit
        // path every probing pass already uses.  Default off.
        if self.config.knobs.xorprobe {
            let (constraints, forced, inconsistent) = self.xor_probe();
            if constraints > 0 {
                #[cfg(feature = "std")]
                tracing::debug!(
                    "c [xorprobe] constraints={constraints} forced_units={forced} inconsistent={inconsistent}"
                );
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }
        // In-search XOR propagation (`solver/xor.rs::xor_search_step`,
        // `NIXIE_XORSEARCH=1`): the CryptoMiniSat-shaped integration – the
        // GF(2) matrix folds every assigned trail literal, derives units
        // with materialized entailed reason clauses (assign-with-reason,
        // full CDCL participation), and surfaces falsified rows as
        // conflicts.  Proof-gated (parity reasoning is not RUP; the
        // reason clauses are entailed but not UP-derivable in general).
        if self.config.knobs.xorsearch {
            let forced = self.xor_search_init();
            if forced > 0 {
                #[cfg(feature = "std")]
                tracing::debug!("c [xorsearch] presearch_forced_units={forced}");
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }

        // One-shot pre-search phase initialisation from a bounded ProbSAT
        // walk (the rephase study's recorded-open "one-shot pre-search
        // phase initialisation"; §11.3 of BENCHMARKING.md): `warmup()` seeds
        // a full assignment decide+propagate-style (conflicts ignored),
        // `walk_round` improves it by bounded flips over the original
        // clauses, and the round's best assignment is written into the
        // saved phases – the search then starts from the walk's local
        // optimum.  Oracle-phase measurements (same day) bound the class:
        // the descent files (worker/shuffling/qwh/stable/x9-09054) are
        // 5-20x better under their own models' phases, with x9-09054
        // collapsing to 0 conflicts.  Default off; `NIXIE_PREWALK=<flips>`
        // is the A/B knob.
        if let Some(flips) = self.config.knobs.prewalk
            && self.trail.decision_level() == 0
            && !self.trivially_unsat
        {
            if self.config.walk_warmup {
                self.warmup();
            }
            self.walk_round(flips);
        }

        // Quotient-chain factoring (the full kissat `factor.c` port;
        // `solver/factor.rs`): grows pivot chains one link at a time, keeps
        // only matched clauses, and rewrites the best prefix cut into
        // dividers `(t ∨ x_i)` + quotients `(¬t ∨ A_j)` over a fresh hub.
        // Equisatisfiable and model-preserving (see the module doc's
        // argument); the measured motivation is worker_550-class instances
        // (kissat `--factor=0` knockout: 21.5x conflicts there).  Default
        // off pending the corpus A/B.
        if self.factor_enabled() {
            let added = self.factor_presearch();
            if added > 0 {
                #[cfg(feature = "std")]
                tracing::debug!(
                    "c [factor] introduced={} clauses_rewritten={} ticks={}",
                    self.stats.factor_introduced,
                    self.stats.factor_clauses_rewritten,
                    self.stats.factor_ticks
                );
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }
        // Equivalent-literal substitution (SCC on the binary implication graph).
        // Collapses binary-heavy formulas before search; a no-op (early-out)
        // when there are no non-trivial SCCs. Runs at level 0 / base scope only.
        if self.config.enable_equiv_substitution && !sched_parity {
            if self.substitute_equivalent_literals() == equiv::SubstOutcome::Unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }
        // Forward subsumption + self-subsumption for callers that ran neither
        // elimination nor substitution (both of those already interleave their
        // own subsumption rounds). Skipped when equivalent-literal substitution
        // rewrote the clause database: the subsumption-after-substitution
        // sequence has a rare (≈1/15k) wrong-model interaction still under
        // investigation, so the two are not run together.
        if !self.config.enable_bve
            && !sched_parity
            && (self.config.enable_equiv_substitution || self.config.enable_inprocessing)
            && !self.recon.did_equiv_subst
        {
            self.forward_subsumption();
            self.self_subsumption_pass();
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }

        // Pre-search inprocessing pass (failed-literal probing + subsumption +
        // strengthening) when enabled. Mirrors cadical's preprocessing: for
        // structured instances (e.g. `longmult`) probing deduces forced units
        // up front. Probing runs once here (not on every periodic inprocess
        // call) because brute-force per-variable probing is too expensive to
        // repeat – cadical schedules it on binary-implication roots, which is a
        // larger follow-up.
        if self.config.enable_inprocessing && !sched_parity {
            if self.config.enable_failed_literal_probing {
                self.failed_literal_probing();
            }
            if !self.trivially_unsat && self.config.enable_hyper_binary_probing {
                self.probe_hyper_binary();
            }
            if !self.trivially_unsat {
                self.inprocess();
            }
            if !self.trivially_unsat {
                self.vivify_clauses();
            }
            if self.trivially_unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }

        // Pre-search SAT sweep (kissat `preprocesssweep = 1` default; the
        // kitten port, `solver/sweep.rs`): prove equivalences and backbone
        // units with the embedded sub-solver over bounded cone
        // environments, then fold through the substitution round. Runs
        // regardless of `sched_parity` – it is new pass content, not a
        // relocation of an existing cadical pass – under its own gates
        // (level 0, base scope, no proof, theory-safe; `sweep_allowed`).
        // Effort: kissat's `SET_EFFORT_LIMIT` reference at preprocess time
        // is its `mineffort` floor, so the window here is 0 and the budget
        // floors at `SWEEP_MIN_EFFORT` × `sweepeffort`‰ inside the round.
        //
        // LATCHED to the first solve of the instance (kissat
        // `probe_initially` is a once-per-formula concept). Without the
        // latch, incrementally-driven embedded solvers (the BV bit-blaster
        // solves hundreds of times per check) re-swept on every solve,
        // and a fold between two solves of a caller-owned protocol
        // desynced it (the pr30 wrong-unsat, 2026-09-08).
        // Inert unless `NIXIE_SWEEP=1` (one cached bool load).
        if !self.simp.sweep_presearch_done {
            self.simp.sweep_presearch_done = true;
            if self.config.knobs.kitten_sweep && self.sweep_round(0) == sweep::SweepOutcome::Unsat {
                self.drat_emit_empty(None);
                return SolverResult::Unsat;
            }
        }
        if self.trivially_unsat {
            self.drat_emit_empty(None);
            return SolverResult::Unsat;
        }

        // Study arm (2026-09-18-ssr-binaries): ONE pre-search ELS round
        // (ternary×binary SSR cascade + gate congruence + fold) BEFORE the
        // conflict-scheduled elimination, mirroring kissat's preprocess
        // order (congruence+substitute first, elimination after).  The
        // default schedule runs elimination first, and on gate-dense
        // formulas the 36M-resolution BVE pass destroys the gate structure
        // the congruence cascade feeds on (129K gates before elim, 4K
        // after on the bv_ILA anatomy).  [`SatKnobs::els_presearch`] selects
        // the arm; all the round's own soundness gates apply.
        if !self.recon.did_equiv_subst
            && self.config.knobs.els_presearch
            && self.destructive_preprocessing_safe()
        {
            self.recon.did_equiv_subst = true;
            // Fold-collapse accounting for the BVE-after-fold policy
            // (`NIXIE_FOLD_BVE_SKIP`): the ratio of originals this fixpoint
            // retires is the gate that decides whether the unconditional
            // phase-1 elimination is skipped (see
            // `try_scheduled_elimination`).
            let fold_orig_at_entry = self.clauses.num_original();
            // Bounded fixpoint (kissat's closure shape): each round's fold
            // rewrites clauses onto representatives, completing further gate
            // patterns for the next round's detection.
            for _ in 0..8 {
                let subst_before = self.stats.substitutions;
                let orig_before = self.clauses.num_original();
                if self.substitute_equivalent_literals_round() == equiv::SubstOutcome::Unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                if self.trivially_unsat {
                    self.drat_emit_empty(None);
                    return SolverResult::Unsat;
                }
                #[cfg(feature = "std")]
                if tracing::enabled!(tracing::Level::DEBUG) {
                    let subst = self.stats.substitutions - subst_before;
                    let retired = orig_before.saturating_sub(self.clauses.num_original());
                    tracing::debug!(
                        "fold_round: substitutions={subst} retired={retired}/{orig_before}"
                    );
                }
                if self.stats.substitutions == subst_before
                    && self.clauses.num_original() == orig_before
                {
                    break;
                }
            }
            self.recon.fold_retired =
                fold_orig_at_entry.saturating_sub(self.clauses.num_original());
            self.recon.fold_orig_at_entry = fold_orig_at_entry;
        }

        // ======== CDCL search ========
        //
        // One search loop for every caller.  Historically `solve` carried its
        // own inlined copy of the CDCL loop while `solve_with_theory` carried
        // another, and the two drifted: the theory loop's `learn_clause` puts
        // binary learned clauses into the binary implication graph, picks the
        // second watch by `watch_rank` (not blindly index 1), and runs
        // on-the-fly subsumption on short low-glue clauses -- none of which the
        // inlined copy did.  On pure-SAT workloads that divergence measured
        // 5x: `mrpp_4x4#12_12` solved in 8.2s through `solve_with_theory`
        // with a no-op theory while the inlined `solve` loop needed >40s for
        // the identical clause set.  `solve` now runs its pre-search passes
        // and hands the search itself to [`Self::solve_with_theory`] with a
        // no-op callback, so the plain-SAT path can never again silently miss
        // an improvement landed on the CDCL(T) path (or vice versa).
        struct NoopTheory;
        impl TheoryCallback for NoopTheory {
            fn on_assignment(&mut self, _lit: Lit) -> TheoryCheckResult {
                TheoryCheckResult::Sat
            }
            fn final_check(&mut self) -> TheoryCheckResult {
                TheoryCheckResult::Sat
            }
            fn on_backtrack(&mut self, _level: u32) {}
        }
        self.solve_with_theory(&mut NoopTheory)
    }

    /// Solve with assumptions and return unsat core if UNSAT
    ///
    /// This is the key method for MaxSAT: it solves under assumptions and
    /// if the result is UNSAT, returns the subset of assumptions in the core.
    ///
    /// # Arguments
    /// * `assumptions` - Literals that must be true
    ///
    /// # Returns
    /// * `(SolverResult, Option<Vec<Lit>>)` - Result and unsat core (if UNSAT)
    pub fn solve_with_assumptions(
        &mut self,
        assumptions: &[Lit],
    ) -> (SolverResult, Option<Vec<Lit>>) {
        #[cfg(feature = "clause-traffic")]
        let _traffic_session = self.begin_clause_traffic_session();
        // Defensive deferral flush (see `Solver::solve`).
        self.finish_deferred_big();
        self.finish_deferred_watches();
        // Gatekeeper (SK-1): refuse to answer once a BVE-eliminated variable
        // was reintroduced (no sound way to honor it).
        if self.fatal_error.is_some() {
            return (SolverResult::Unknown, None);
        }
        // Rewrite any assumption literal naming an ELS-eliminated variable
        // through the substitution map (same sound fix as `add_clause`).
        let original_assumptions = assumptions;
        let mut assumptions: Vec<Lit> = assumptions.to_vec();
        for l in assumptions.iter_mut() {
            *l = self.resolve_reintroduced_literal(*l);
        }
        // Same reintroduction gatekeeper as `add_clause`: an assumption
        // constrains the variable it mentions exactly as a clause would.
        self.void_elimination_promises(&assumptions);
        let assumptions = assumptions.as_slice();
        // While this call is in flight, destructive inprocessing must not
        // fold assumption variables out of the search (cadical freezes
        // assumed variables). Cleared on every exit path below via the
        // epilogue helper.
        self.incr.assumptions_active = true;
        let (res, core) = self.solve_with_assumptions_inner(assumptions);
        self.incr.assumptions_active = false;
        let core = match core {
            Some(core) => {
                let translated: Option<Vec<Lit>> = core
                    .into_iter()
                    .map(|lit| {
                        assumptions
                            .iter()
                            .position(|&resolved| resolved == lit)
                            .map(|index| original_assumptions[index])
                    })
                    .collect();
                let Some(translated) = translated else {
                    return (SolverResult::Unknown, None);
                };
                Some(translated)
            }
            None => None,
        };
        (res, core)
    }

    // Each assumption owns a decision level, including an empty level when
    // already implied. After a backjump/restart, re-install the next assumption
    // before a free decision (CaDiCaL decide.cpp / upstream assumption_search).
    pub(crate) fn solve_with_assumptions_inner(
        &mut self,
        assumptions: &[Lit],
    ) -> (SolverResult, Option<Vec<Lit>>) {
        #[cfg(feature = "bcp-groups")]
        self.clear_watch_group_history();
        self.backtrack_with_phase_saving(0);
        self.flush_pending_parse_units();
        if self.fatal_error.is_some() {
            return (SolverResult::Unknown, None);
        }
        if self.trivially_unsat {
            return (SolverResult::Unsat, Some(Vec::new()));
        }
        for &lit in assumptions {
            self.ensure_vars(lit.var().index() + 1);
        }
        self.analysis.seen.fill(false);
        loop {
            if self.should_stop_search() {
                self.backtrack_with_phase_saving(0);
                return (SolverResult::Unknown, None);
            }
            if let Some(conflict) = self.propagate() {
                self.debug_check_conflict_clause(conflict);
                self.stats.conflicts += 1;
                if self.trail.decision_level() == 0 {
                    self.trivially_unsat = true;
                    self.drat_emit_empty(Some(conflict));
                    return (SolverResult::Unsat, Some(Vec::new()));
                }
                let (bt_level, learnt_clause) = self.analyze(conflict);
                if learnt_clause.is_empty() {
                    self.trivially_unsat = true;
                    self.drat_emit_empty(Some(conflict));
                    self.backtrack_with_phase_saving(0);
                    return (SolverResult::Unsat, Some(Vec::new()));
                }
                self.backtrack_with_phase_saving(bt_level);
                self.debug_check_invariants("after backtrack (assumptions)");
                self.learn_clause(learnt_clause);
                self.decay_vsids();
                self.decay_clause_activity();
                self.handle_clause_deletion_and_restart_limited(0);
                continue;
            }
            let mut next = None;
            while (self.trail.decision_level() as usize) < assumptions.len() {
                let index = self.trail.decision_level() as usize;
                let lit = assumptions[index];
                match self.trail.lit_value(lit) {
                    LBool::True => self.trail.new_decision_level(),
                    LBool::False => {
                        let core = self.extract_assumption_core(assumptions, index);
                        self.backtrack_with_phase_saving(0);
                        return (SolverResult::Unsat, Some(core));
                    }
                    LBool::Undef => {
                        next = Some(lit);
                        break;
                    }
                }
            }
            let decision = match next {
                Some(lit) => lit,
                None => match self.pick_branch_var() {
                    Some(var) => {
                        self.stats.decisions += 1;
                        if self.decision_polarity(var) {
                            Lit::pos(var)
                        } else {
                            Lit::neg(var)
                        }
                    }
                    None => {
                        self.debug_check_fixpoint_invariants("at SAT (assumptions)");
                        self.save_model();
                        if let Some((entry, lits)) = self.first_unsatisfied_retired_clause() {
                            self.debug_fail_reconstruction(entry, &lits);
                            self.backtrack_with_phase_saving(0);
                            return (SolverResult::Unknown, None);
                        }
                        self.debug_verify_model();
                        self.debug_check_invariants("at SAT (assumptions)");
                        self.backtrack_with_phase_saving(0);
                        return (SolverResult::Sat, None);
                    }
                },
            };
            self.trail.new_decision_level();
            self.trail.assign_decision(decision);
        }
    }

    /// Get the model (if sat)
    #[must_use]
    pub fn model(&self) -> &[LBool] {
        &self.model
    }

    /// Get the value of a variable in the model
    #[must_use]
    pub fn model_value(&self, var: Var) -> LBool {
        self.model.get(var.index()).copied().unwrap_or(LBool::Undef)
    }

    /// Get statistics
    #[must_use]
    /// Search-state memory composition (diagnostics: `NIXIE_MEM_STATS` in
    /// the harnesses). Live bytes vs allocation slack for the structures
    /// that dominate long runs: the clause arena, the id→ref table, watch
    /// lists, and the binary implication graph. All are live-data
    /// footprints except the per-list Vec capacity overshoot columns.
    pub fn memory_composition(&self) -> MemoryComposition {
        let arena = self.clauses.arena_stats();
        let (big_edges, big_cap) = self.binary_graph.edge_accounting();
        let watch: (usize, usize) = self.watches.watcher_accounting();
        MemoryComposition {
            arena_used_bytes: arena.used_bytes,
            arena_capacity_bytes: arena.total_bytes,
            arena_wasted_bytes: arena.wasted_bytes,
            refs_bytes: self.clauses.num_slots() * 4,
            watch_bytes: watch.0 * core::mem::size_of::<crate::watched::Watcher>(),
            watch_capacity_bytes: watch.1 * core::mem::size_of::<crate::watched::Watcher>(),
            watch_move_capacity_bytes: self.watches.move_capacity_bytes(),
            big_edge_bytes: big_edges * 8,
            big_capacity_bytes: big_cap * 8,
            arena_compactions: arena.compactions,
        }
    }

    /// Get number of clauses
    /// Soundness gate: does the current trail falsify a live clause?
    ///
    /// With a correct BCP this is never true – a clause whose every literal is
    /// false is a conflict, and `propagate` must have reported it before the
    /// search could run out of variables to assign.  It is checked anyway at the
    /// one place a wrong answer would escape (the `Sat` exit of the CDCL(T)
    /// loop), because a stale watch means `propagate` silently stops enforcing a
    /// clause: the search then assigns every variable, sees no conflict, and
    /// reports a "model" that violates the formula.
    ///
    /// Answering `Unknown` on such a trail is a backstop, not a repair; the
    /// underlying propagation defect still needs fixing.  Cost is one linear
    /// scan of the clause database, paid once per `Sat` verdict.
    ///
    /// Disabled once `push()` has been used: `pop()` leaves retracted clauses
    /// live in the database (watch lists are cleaned lazily), so the scan would
    /// flag them and turn a correct `Sat` into `Unknown`.
    #[must_use]
    pub fn trail_falsifies_live_clause(&self) -> bool {
        // Under `push`/`pop` the old blanket bypass made this guard dead
        // code for exactly its main consumer – the CDCL(T) layer, which
        // always scopes.  The bypass existed because LEARNED clauses from
        // popped scopes can legitimately be falsified by a later model
        // (their scoping assumptions are gone), so scanning them fires
        // spuriously; but ORIGINAL clauses are never retracted: a trail
        // that falsifies one is an invalid candidate no matter the
        // scoping history (observed on Rodin/smt3878551918658299427,
        // where a mid-search snapshot violated a live original binary and
        // the disabled guard was the only release-relevant check on that
        // path).  Scan originals unconditionally; scan learned clauses
        // only in sessions that never pushed, preserving the old
        // strictness where it was sound.
        let check_learned = !self.incr.ever_pushed;
        self.clauses.iter_ids().any(|id| {
            self.clauses.get(id).is_some_and(|c| {
                !c.deleted
                    && (check_learned || !c.learned)
                    && !c.lits.is_empty()
                    && c.lits.iter().all(|l| self.trail.lit_value(*l).is_false())
            })
        })
    }

    /// Push a new assertion level (for incremental solving)
    ///
    /// This saves the current state so that clauses added after this point
    /// can be removed with pop(). Automatically backtracks to decision level 0
    /// to ensure a clean state for adding new constraints.
    pub fn push(&mut self) {
        #[cfg(feature = "clause-traffic")]
        self.clear_clause_traffic();
        #[cfg(feature = "bcp-groups")]
        self.clear_watch_group_history();
        self.incr.ever_pushed = true;
        // Backtrack to level 0 to ensure clean state
        // This is necessary because solve() may leave assignments on the trail
        // Use phase-saving backtrack to properly re-insert variables into decision heaps
        self.backtrack_with_phase_saving(0);

        self.assertion_levels.push(AssertionScope {
            trail_size: self.trail.size(),
            trivially_unsat: self.trivially_unsat,
            clause_ids: Vec::new(),
        });
    }

    /// Pop to previous assertion level
    pub fn pop(&mut self) {
        #[cfg(feature = "clause-traffic")]
        self.clear_clause_traffic();
        #[cfg(feature = "bcp-groups")]
        self.clear_watch_group_history();
        if self.assertion_levels.len() > 1
            && let Some(scope) = self.assertion_levels.pop()
        {
            // Empty clauses and contradictory units can exist only in this
            // flag: they are not necessarily retained in the clause database.
            // Restore the parent's contradiction, while discarding any new
            // contradiction established using clauses from the removed scope.
            self.trivially_unsat = scope.trivially_unsat;
            let trail_size = scope.trail_size;

            // Remove all original and learned clauses owned by this scope.
            // Unlike the watch lists (which lazily skip deleted clauses
            // during propagation), the binary graph is consulted directly,
            // so a retracted binary clause must have its edges physically
            // removed – else it keeps propagating after pop().
            // `retract_clauses` does that per implication list (once for a
            // list shared by several of the scope's clauses) and removes
            // each clause from the proof and the database; the learned-clause
            // registry is filtered against the same marks once, not once
            // per retracted clause.
            let clause_ids = scope.clause_ids;
            self.retract_clauses(&clause_ids, true);

            // Backtrack trail to the exact size it was at push()
            // This properly handles unit clauses that were added after push
            // Note: backtrack_to_size clears values but doesn't re-insert into heaps,
            // so we need to manually re-insert unassigned variables.
            let current_size = self.trail.size();
            if current_size > trail_size {
                // Collect variables that will be unassigned
                let mut unassigned_vars = Vec::new();
                for i in trail_size..current_size {
                    let lit = self.trail.assignments()[i];
                    unassigned_vars.push(lit.var());
                }

                // Drop the lazy theory-propagation explanations of every
                // literal the pop unassigns: they justify assignments this
                // scope introduced, and a later check re-derives fresh ones.
                // A surviving entry for an unassigned var would resolve a
                // FUTURE conflict against antecedents whose truth depended
                // on the popped scope (false unsat across check/pop/check).
                for var in &unassigned_vars {
                    self.incr.theory_prop_reasons.remove(var);
                    // A later propagation of this literal needs a new proof
                    // based on the surviving clauses, not its scoped reason.
                    self.proof_set_unit_id(Lit::pos(*var).to_dimacs(), 0);
                    self.proof_set_unit_id(Lit::neg(*var).to_dimacs(), 0);
                }

                self.trail.backtrack_to_size(trail_size);
                // The conflict-free prefix cannot reach past the surviving
                // trail (same clamp every solver backtrack applies).
                self.phases.no_conflict_until = self.phases.no_conflict_until.min(trail_size);

                // Re-insert unassigned variables into decision heaps
                for var in unassigned_vars {
                    if !self.vsids.contains(var) {
                        self.vsids.insert(var);
                    }
                    if !self.chb.contains(var) {
                        self.chb.insert(var);
                    }
                    self.lrb.unassign(var);
                }
            }

            // Ensure we're at decision level 0 with proper heap re-insertion
            self.backtrack_with_phase_saving(0);

            // Re-arm unit propagation over the retained prefix.
            //
            // `backtrack_to_size` parks the propagation head at the end of the
            // surviving trail, declaring that prefix fully propagated. That is
            // false here for two independent reasons: the discarded suffix held
            // level-0 *consequences* of the retained prefix, and this pop has
            // just removed clauses the prefix was propagated against. The
            // surviving literals are therefore assigned but no longer followed by
            // their implications, and nothing would ever recompute them –
            // `backtrack_with_phase_saving(0)` above only clamps the head when it
            // actually rolls a level back, and after `backtrack_to_size` the
            // solver already sits at level 0.
            //
            // A clause left falsified that way is never revisited: its watched
            // literals were assigned before the head and so are never
            // re-propagated, so the conflict is silently lost and the next
            // `solve()` reports `Sat` on a model violating it. Rewinding costs
            // one extra pass over the retained watch lists; re-propagating an
            // already-assigned literal is a no-op, so it has no semantic effect
            // beyond restoring the facts the pop erased. Mirrors the same rewind
            // in `Solver::restore_to_trail_size`.
            //
            // Rewinding the head only to where `push` left it (with `push`
            // propagating the root level first) was tried for issue #102: it
            // made the root propagations linear in a session of scoped checks
            // and moved no instruction count to speak of, but the pass is not
            // heuristically inert – re-dequeuing the retained literals runs
            // the lazy hyper-binary resolution and the restart ticks of a
            // propagation over them, and the next search runs on the clauses
            // and schedule that leaves behind.  Without it the TLA+ bounded
            // query of a corpus specification went from 196 conflicts to past
            // its budget (`tests/unbounded.rs::the_bounded_answer_is_not_the_proof`).
            self.trail.reset_propagation_head();
            self.replay_root_units();
        }
    }

    /// Backtrack to decision level 0 (for AllSAT enumeration)
    ///
    /// This is necessary after a SAT result before adding blocking clauses
    /// to ensure the new clauses can trigger propagation correctly.
    /// Uses phase-saving backtrack to properly re-insert unassigned variables
    /// into the decision heaps (VSIDS, CHB, LRB).
    pub fn backtrack_to_root(&mut self) {
        self.backtrack_with_phase_saving(0);
    }

    /// Reset the solver
    pub fn reset(&mut self) {
        #[cfg(feature = "clause-traffic")]
        if let Some(stats) = &mut self.probes.clause_traffic {
            stats.clear(0);
        }
        // Clause and variable IDs restart at zero below. A census snapshot
        // belongs to the old database and must never classify reused IDs.
        #[cfg(feature = "bcp-regions")]
        {
            self.probes.region_stats = crate::region_stats::parity_collector();
        }
        self.clauses = ClauseDatabase::new();
        self.trail.clear();
        // The trail is empty now, so no `Reason::Theory` assignment is
        // observable; drop the lazy explanations with it.
        self.incr.theory_prop_reasons.clear();
        self.incr.theory_reason_clauses = 0;
        self.analysis.mini_theory_cache.clear();
        self.analysis.mini_theory_index.clear();
        self.watches.clear();
        self.vsids.clear();
        self.phases.domain_priority.clear();
        self.chb.clear();
        self.stats = SolverStats::default();
        self.analysis.learnt.clear();
        self.analysis.seen.clear();
        self.incr.root_units.clear();
        self.lrat_ids.pending_parse_unit_flushes.clear();
        self.assertion_levels.clear();
        self.assertion_levels.push(AssertionScope::default());
        self.model.clear();
        self.num_vars = 0;
        // Decision heuristics: `vsids`/`chb` are cleared below, but `vmtf`
        // and `lrb` only ever *grow* (`resize` is a no-op when num_vars shrinks),
        // so without resetting them they keep every variable from the pre-reset
        // problem as a live decision candidate.  Reusing the solver then lets
        // `pick_branch_var` return a variable index that no longer exists
        // (`num_vars` was reset to 0 and only the new problem's vars were
        // re-created via `new_var`), which `assign_decision` happily pushes onto
        // the trail – and the next `propagate` indexes the still-small
        // `binary_graph` (and other var-indexed arrays) out of bounds.
        // Rebuild them empty so `new_var` repopulates from scratch.
        self.vmtf = VMTF::new(0);
        self.lrb = LRB::new(0);
        self.phases.best_phase.clear();
        self.phases.target_phase.clear();
        self.phases.sat_caching_phase.clear();
        self.phases.sat_caching_sat_phase = false;
        self.phases.sat_caching_phase_counter = 0;
        self.phases.sat_caching_next_toggle = 400;
        self.phases.sat_caching_unsat_budget = 400;
        self.phases.sat_caching_sat_budget = 400;
        self.phases.sat_caching_best_size = 0;
        self.phases.sat_caching_trail_avg = 0.0;
        self.phases.target_assigned = 0;
        self.phases.best_assigned = 0;
        self.phases.no_conflict_until = 0;
        self.phases.rephased = None;
        self.phases.last_rephase_conflicts = 0;
        self.phases.lim_rephase = 0;
        self.phases.rephase_rounds = [0, 0];
        self.phases.last_walk_ticks = 0;
        // `ever_pushed` latches once push/pop is used and restricts
        // `trail_falsifies_live_clause` to ORIGINAL clauses (scope-stale
        // learned clauses would fire it spuriously).  It must be cleared on
        // reset so a fresh problem gets the full backstop again.
        self.incr.ever_pushed = false;
        self.restarts.restart_threshold = self.config.restart_interval;
        self.trivially_unsat = false;
        self.phases.phase.clear();
        self.phases.deterministic_phase.clear();
        self.restarts.luby_index = 0;
        self.analysis.level_marks.clear();
        self.analysis.lbd_mark = 0;
        self.reduction.learned_clause_ids.clear();
        self.reduction.conflicts_since_deletion = 0;
        self.phases.rng_state = self.phases.rng_seed;
        self.restarts.recent_lbd_sum = 0;
        self.restarts.recent_lbd_count = 0;
        self.binary_graph.clear();
        self.restarts.global_lbd_sum = 0;
        self.restarts.global_lbd_count = 0;
        self.restarts.conflicts_since_local_restart = 0;
        self.inproc.conflicts_since_inprocessing = 0;
        self.inproc.inproc_diag_props = [0; 5];
        self.inproc.inproc_diag_wall = [0; 5];
        self.inproc.inproc_rounds_done = 0;
        // Sweep scheduling state is per-solve (kissat resets its sweep
        // schedule with the solver): a fresh search re-ranks from
        // scratch. Proved equivalences/units are already applied to the
        // formula and survive via the substitution ledger.
        self.simp.sweep_schedule.clear();
        self.simp.sweep_incomplete_flags.clear();
        self.simp.sweep_incomplete = false;
        self.simp.sweep_completed = 0;
        self.simp.sweep_delay_count = 0;
        self.simp.sweep_delay_current = 0;
        self.inproc.inproc_search_props_mark = 0;
        self.inproc.inproc_window_ring = [0, 0];
        self.inproc.inproc_round_props_total = 0;
        self.inproc.inproc_budgets = InprocBudgets::legacy();
        self.analysis.kissat_used_hist = [[0; 32]; 2];
        self.recon.pure_literal_reconstruction.clear();
        // Retired-clause bookkeeping for the pure pins above, and the
        // reintroduced-variable set: both refer to the previous formula's
        // eliminations.
        self.recon.pure_deleted_clauses.clear();
        self.recon.ext_rementioned.clear();
        // Elimination/ELS bookkeeping refers to the previous formula's
        // clauses and variables: stale extension-stack entries (and the
        // `bve_*`/equiv maps feeding `var_eliminated`) would corrupt model
        // reconstruction and branching-skip decisions of the next solve –
        // obligations of clauses that no longer exist.  Cleared with the
        // other per-formula state.
        self.recon.ext_stack.clear();
        self.recon.bve_def.clear();
        self.recon.bve_order.clear();
        self.recon.equiv_substitution.clear();
        self.recon.equiv_subst_inited = false;
        // Drop any proof logger: its clause ids refer to the now-cleared database,
        // so continuing to emit against it would produce a meaningless proof.
        self.disable_proof();
    }

    /// Get the current trail (for theory solvers)
    #[must_use]
    pub fn trail(&self) -> &Trail {
        &self.trail
    }

    /// Get the current decision level
    #[must_use]
    pub fn decision_level(&self) -> u32 {
        self.trail.decision_level()
    }
}
