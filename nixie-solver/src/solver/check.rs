//! `Solver`: the check half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// How many times a `sat` candidate the function-collision gate rejects
    /// is re-solved with the collision lemmas before the gate's `unknown`
    /// stands ([`Self::check`]).
    pub(super) const FUNCTION_COLLISION_REPAIR_ROUNDS: usize = 4;

    /// Check satisfiability of the asserted goal set.
    pub fn check(&mut self, manager: &mut TermManager) -> SolverResult {
        self.user_state.closed = true;
        if manager.sorts.has_sequences()
            && let Some(result) = self.check_sequences(manager)
        {
            return result;
        }
        // Env-gated term sidecar for the CNF dump: NIXIE_DUMP_TERMS=<path>
        // writes term -> bits/atom-var mappings (see the NIXIE_DUMP_CNF
        // hook in nixie-sat; agent/memory/handoffs/2026-09-09-bv-false-sat.md).
        #[cfg(feature = "std")]
        if let Some(path) = crate::diagnostics::diag().dump_terms {
            use std::fmt::Write as _;
            let mut out = String::new();
            for (term, width, bits) in self.bv.debug_bv_terms() {
                let _ = write!(out, "bv {term:?} w={width} bits=");
                for b in bits {
                    let _ = write!(out, "{},", b.index());
                }
                if let Some(t) = manager.get(term) {
                    let kind = match &t.kind {
                        nixie_core::ast::TermKind::Var(nm) => format!("var:{nm:?}"),
                        nixie_core::ast::TermKind::BitVecConst { .. } => "const".into(),
                        nixie_core::ast::TermKind::Ite(c, a, b) => format!("ite {c:?} {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvAdd(a, b) => format!("bvadd {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvSub(a, b) => format!("bvsub {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvAnd(a, b) => format!("bvand {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvOr(a, b) => format!("bvor {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvXor(a, b) => format!("bvxor {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvNot(a) => format!("bvnot {a:?}"),
                        nixie_core::ast::TermKind::BvShl(a, b) => format!("bvshl {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvLshr(a, b) => format!("bvlshr {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvConcat(a, b) => format!("concat {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvExtract { arg, high, low } => {
                            format!("extract {arg:?} {high} {low}")
                        }
                        nixie_core::ast::TermKind::Eq(a, b) => format!("eq {a:?} {b:?}"),
                        _ => "other".into(),
                    };
                    let _ = write!(out, " # {kind}");
                }
                let _ = writeln!(out);
            }
            for (term, var) in self.bv.debug_bool_nodes() {
                let _ = writeln!(out, "bool {term:?} var={}", var.index());
            }
            for (term, var) in self.atoms.term_to_var.iter() {
                let _ = writeln!(out, "t2v {term:?} var={}", var.index());
            }
            let _ = std::fs::write(path, out);
            tracing::debug!("c [dump-terms] sidecar -> {path}");
            // Free-bit scan: which blasted bit vars appear in NO clause?
            // (Names the under-constrained circuits directly.)
            let mut occurrences = vec![0u32; self.sat.num_vars() + 2];
            let mut bump = |lits: &[nixie_sat::Lit]| {
                for l in lits {
                    let idx = l.var().index();
                    if idx + 1 < occurrences.len() {
                        occurrences[idx + 1] += 1;
                    }
                }
            };
            for cid in self.sat.debug_clause_ids() {
                if let Some(view) = self.sat.debug_clause_lits(cid) {
                    bump(view);
                }
            }
            let mut free_terms = 0usize;
            for (term, width, bits) in self.bv.debug_bv_terms() {
                let free: Vec<usize> = bits
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| occurrences.get(b.index() + 1).is_none_or(|&c| c == 0))
                    .map(|(i, _)| i)
                    .collect();
                if !free.is_empty() {
                    let kind = manager
                        .get(term)
                        .map(|t| format!("{:?}", t.kind))
                        .unwrap_or_default();
                    tracing::debug!(
                        "c [free-bits] {term:?} w={width} free={:?} kind={}",
                        &free[..free.len().min(8)],
                        kind
                    );
                    free_terms += 1;
                }
            }
            tracing::debug!("c [free-bits] total terms with free bits: {free_terms}");
        }
        let fingerprint = self.goal_fingerprint();
        if let Some(cached) = self.cached_verdict(&fingerprint) {
            // A cached solve spends no search work, but its publication is a
            // new query and must not inherit an expired certificate budget.
            self.arrays.completion_work =
                Arc::new(array_completion_certify::CompletionWork::cached_query());
            self.budget.check_deadline = (self.config.timeout_ms > 0)
                .then(|| {
                    nixie_time::Instant::now()
                        .checked_add(core::time::Duration::from_millis(self.config.timeout_ms))
                })
                .flatten();
            return cached;
        }

        self.model_euf_snapshot = None;
        self.mbqi.publication_candidate = None;
        self.arrays.completion_work = Arc::default();
        self.arrays.certified_array_model = None;
        self.arrays.replaced_candidate = None;
        self.arrays.candidate_certified_as_printed = false;
        self.begin_check_budget();
        self.outcome.certification_failure = None;
        #[cfg(feature = "std")]
        {
            self.user_state.cp_proof = None;
        }
        self.user_state.recording =
            self.config.proof || self.config.certification_mode == CertificationMode::Certified;
        // Seed only after all assertions have contributed their actual ground
        // inhabitants, and before the search-state checkpoint. Early seeding
        // needlessly enlarges constructor-table universes; late seeding would
        // be rolled back and minted anew on every repeated query.
        self.seed_quantifier_domains(manager);
        let mbqi_checkpoint = self.mbqi.search_checkpoint();
        let mut raw_result = self.check_with_arith_refinement(manager);
        #[cfg(test)]
        self.outcome.search_end_clauses.push(self.sat.num_clauses());
        if raw_result == SolverResult::Sat {
            self.recover_ground_model_definitions(manager);
        }
        if raw_result != SolverResult::Unsat {
            let original_candidate = (raw_result == SolverResult::Sat)
                .then(|| self.outcome.model.clone())
                .flatten();
            if self.certify_sat_by_array_completion(manager) {
                self.arrays.replaced_candidate = original_candidate
                    .map(|model| array_completion_certify::ReplacedCandidate { model });
                raw_result = SolverResult::Sat;
            }
        }
        // A candidate that is not a function is re-solved with the
        // congruence lemmas it exposed.  `functional_collisions` reads the
        // candidate's applications of the uninterpreted functions: two that
        // the model gives equal arguments and different results name a
        // congruence the search never saw – `(f (x + 1))` against `(f 4)`
        // under a decided `x = 3`, where `x + 1 = 4` holds in no arithmetic
        // atom the combination's probe could pair.  The gate below answered
        // `unknown` with that lemma in hand, although the lemma is a
        // consequence of the assertions that a second search can only
        // benefit from: a model is made a function by learning it.  The
        // function's whole vocabulary is Ackermannized at once (a per-pair
        // lemma re-solved into a model colliding on the next pair, one
        // +5-clause step per re-run for 600 re-runs of a two-quantifier
        // goal); the lemmas are asserted as the datatype lemmas are (units,
        // journaled on the trail, capped), the check is repeated a bounded
        // number of times, and the gate still decides on the last candidate.
        for _ in 0..Self::FUNCTION_COLLISION_REPAIR_ROUNDS {
            if raw_result != SolverResult::Sat {
                break;
            }
            let (collisions, functions) = self.functional_collisions(manager, false);
            if collisions.is_empty() {
                break;
            }
            let lemmas = self.ackermannize_functions(&functions, manager);
            // Emitted as the lemmas of the search are: a numeric equality the
            // lemma mints (`(= y 4)`) queues its trichotomy only while the
            // solver is `solving`, and `encode` drains it at depth 0.  Outside
            // that regime the atom reached the SAT core with no strict atoms,
            // the candidate then satisfied the lemma by deciding `(= y 4)`
            // false while the arithmetic solver still held `y = 4`, and the
            // collision came back with the lemma spent.
            let was_solving = core::mem::replace(&mut self.solving, true);
            #[cfg(test)]
            let clauses_before = self.sat.num_clauses();
            for lemma in lemmas {
                self.assert_dt_lemma(lemma, manager);
            }
            self.solving = was_solving;
            #[cfg(test)]
            {
                self.outcome.collision_repair_clauses += self.sat.num_clauses() - clauses_before;
            }
            self.outcome.model = None;
            self.arrays.replaced_candidate = None;
            raw_result = self.check_with_arith_refinement(manager);
            #[cfg(test)]
            self.outcome.search_end_clauses.push(self.sat.num_clauses());
            if raw_result == SolverResult::Sat {
                self.recover_ground_model_definitions(manager);
            }
        }
        if raw_result == SolverResult::Sat
            && (!self.functional_collision_lemmas(manager, false).is_empty()
                || !self.unpinned_function_model_is_consistent(manager))
        {
            raw_result = SolverResult::Unknown;
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            self.outcome.certification_failure = Some("unverified function interpretation".into());
        }
        if self.user_state.active() {
            if raw_result == SolverResult::Sat && !self.validate_user_model(manager) {
                raw_result = SolverResult::Unknown;
            }
            if self.config.certification_mode == CertificationMode::Certified || self.config.proof {
                raw_result = self.certify_cp_result(raw_result, manager);
            }
            // CP exports have their own checked artifact; the generic proof
            // object does not encode client declarations.
            self.proof = None;
            if raw_result == SolverResult::Unknown {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
            }
        }
        self.mbqi.restore_search_state(&mbqi_checkpoint);
        let result = self.certify_result(raw_result, manager);
        self.remember_verdict(result);
        result
    }

    /// The body of [`Self::check`], minus the caching and the MBQI search-state
    /// restore that wrap it.  Split out so both cover every exit, including the
    /// honesty gates' early returns.
    pub(crate) fn check_with_arith_refinement(
        &mut self,
        manager: &mut TermManager,
    ) -> SolverResult {
        /// Refinement rounds allowed before conceding.  Each round strictly
        /// grows `arith_defined_terms`, and the loop exits as soon as it stops
        /// growing, so this is only a guard against pathological growth.
        const MAX_ARITH_DEFINITION_ROUNDS: usize = 4;

        self.debug_check_invariants("check: entry");
        let mut result = self.check_core(manager);
        for _ in 0..MAX_ARITH_DEFINITION_ROUNDS {
            // Nothing left to refine.  `break` rather than `return`: the gates
            // below are the single exit for a `Sat` verdict, and returning here
            // would skip them.
            if result != SolverResult::Sat || !self.arith_defs_incomplete(manager) {
                break;
            }
            let defined_before = self.arith_enc.arith_defined_terms.len();
            self.instantiate_arith_axioms(manager);
            if self.arith_enc.arith_defined_terms.len() == defined_before {
                // Nothing new could be defined: the offending term has no linear
                // axiomatisation (a symbolic divisor).  Fall through to the gate.
                break;
            }
            result = self.check_core(manager);
        }
        // Honesty gate (soundness): the Tseitin encoder can refuse a sub-term
        // *during* the search as well.  MBQI instantiation results and
        // E-matching lemmas are encoded mid-loop, never pass the assert-time
        // depth pre-check, and `encode_depth`'s own cap then fires *after*
        // `check_core` consulted `encode_depth_exceeded` at its top.  A
        // truncated encoding only ever drops clauses, so an `Unsat` stays
        // sound, but a `Sat` may rest on constraints the truncation lost and
        // must degrade to `Unknown`.
        if result == SolverResult::Sat && self.asserted.encode_depth_exceeded {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::mbqi", "[qround] Sat downgraded: encode depth exceeded");
            }
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        // All exit paths must account for any unguarded quantifier left by a
        // capped or declined rewrite, including early ground/model routes.
        if result == SolverResult::Sat
            && self.quant.unowned_quantifier_seen
            && !self.certify_quantified_sat(manager)
        {
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): see `set_terms_unconstrained`. Until the
        // set theory is wired into Nelson-Oppen, a `Sat` over set atoms is not
        // a model of anything.
        if result == SolverResult::Sat && self.sets.set_terms_unconstrained {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::mbqi", "[qround] Sat downgraded: set terms unconstrained");
            }
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): see `ff_terms_unconstrained`. An FF term
        // that reached the CDCL(T) layer has no engine behind it.
        if result == SolverResult::Sat
            && self.ff.ff_terms_unconstrained
            && !self.ff.ff_dispatch_answered
        {
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        // `nl_dispatch_answered`: the nonlinear dispatcher encoded the
        // very terms this gate is about (symbolic-divisor division has a
        // guarded defining clause there; products are native), under its
        // own trust rules – the linear path's "undefined term = free
        // Boolean" hazard does not apply to its verdicts.
        if result == SolverResult::Sat
            && self.arith_defs_incomplete(manager)
            && !self.arith_enc.nl_dispatch_answered
        {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::mbqi", "[qround] Sat downgraded: arith defs incomplete");
            }
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): a linear constraint was parsed with a
        // too-big `IntConst` abstracted to a free tableau column.  The
        // abstraction is exact for refutations (a conflict over the column
        // holds for every value, in particular the constant's true value),
        // so the `Unsat` verdicts that reach here are sound – but a `Sat`
        // is only a model of the *abstracted* system, whose column value is
        // some `Rational64` rather than the constant itself.  Accept it
        // exclusively through an independently verified concrete model (the
        // `model_certify` evaluator is `BigInt`-exact); keep the honest
        // `Unknown` otherwise (the Verus `uHi` pins are why this matters:
        // without the abstraction the whole goal used to be `unknown`, and
        // without this gate the abstraction would print unverified models).
        if result == SolverResult::Sat
            && self.arith_enc.arith_abstracted_big_const
            && !self.certify_quantified_sat(manager)
            // The MBQI certifier is FRAGMENT-LIMITED: a mixed Int/Real
            // goal is declined by both its engines without ever being
            // evaluated (the real engine refuses integer-sorted symbols,
            // the integer engine reals) – a DECLINE, not a refutation.
            // The value-only exact certificate
            // ([`Self::model_certifies_assertions`], the pure-BV
            // dispatch's Sat contract) evaluates the ORIGINAL assertions
            // under the model with the true big constants and fails
            // closed on anything it cannot decide: a pass is a positive
            // verification, which is exactly what this gate exists to
            // demand of the big-const abstraction (item 96's J5-(a)
            // class – measured: the armed search's candidates on the
            // ray members carry z3-valid models the fragment decline was
            // discarding).
            && !self.model_certifies_assertions(manager)
        {
            // A REFUTED candidate (some assertion concretely FALSE under
            // the published model – the dive-leaf divergence class, item
            // 89's map) is blocked-and-retried like any other refuted
            // model: the block excludes only this assignment's projection,
            // and the next candidate may carry the good model.  A DECLINE
            // (`Undecided`) is never blocked – excluding an undecided
            // region can discard the good model.  Bounded like the BV
            // pending rounds; budget out ⇒ the honest `Unknown` this gate
            // always owned.
            const MAX_J5_BLOCK_ROUNDS: u32 = 8;
            let mut certified = false;
            for _ in 0..MAX_J5_BLOCK_ROUNDS {
                match self.model_certificate_status(manager) {
                    crate::solver::model_eval::CertStatus::Pass => {
                        certified = true;
                        break;
                    }
                    crate::solver::model_eval::CertStatus::Refuted => {
                        if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                            tracing::debug!(target: "nixie_solver::mbqi", "[qround] J5 refuted candidate: blocking + re-solve");
                        }
                        if !self.block_refuted_model_and_rebase() {
                            break; // the block budget or projection failed
                        }
                        result = self.check_core(manager);
                        if result != SolverResult::Sat {
                            break; // the blocks closed the space or budgeted out
                        }
                    }
                    crate::solver::model_eval::CertStatus::Undecided => break,
                }
            }
            if !certified {
                if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                    tracing::debug!(target: "nixie_solver::mbqi",
                        "[qround] Sat downgraded: arith big-const abstraction uncertified"
                    );
                }
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                return SolverResult::Unknown;
            }
        }
        // Honesty gate (soundness): the datatype axiom budget ran out, so the
        // formula was solved against a strict subset of the datatype theory.
        // `Unsat` from a subset of the axioms is still `Unsat`; a `Sat` is a
        // guess and is reported as `Unknown`.
        if result == SolverResult::Sat && self.dt.dt_axioms_incomplete {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::mbqi", "[qround] Sat downgraded: dt axioms incomplete");
            }
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        self.debug_check_invariants("check: exit");
        result
    }

    /// Negate every decision literal on the current trail into a blocking
    /// clause, so the CDCL search never revisits this exact decision
    /// assignment.  Returns `false` if there is nothing to block (level 0 or no
    /// true decisions).  Used when an incomplete theory accepts a trail that
    /// concrete evaluation refutes: rather than give up with `Unknown`, block
    /// the spurious model and keep searching (bounded by `model_block_rounds`).
    /// Internalize `(= x y)` atoms for pairs whose tentative arrangement
    /// merge the theory refuted during the last search
    /// ([`TheoryManager::take_arrangement_splits`]), so the next search can
    /// *decide* those arrangements instead of accepting one that was never
    /// jointly checked.  The refutation rests on search-branch facts, so no
    /// clause may be asserted – only the branching dimension is added
    /// (`mk_eq` + `encode_depth`, the same internalization
    /// `pre_encode_care_graph_atoms` performs up front).  Returns `true`
    /// when at least one new atom was created and the caller should re-solve.
    /// Colliding argument pairs of the live injective-map `distinct`
    /// encodings, read off the candidate model: two arguments of one
    /// encoding the model assigns the *same* value.
    ///
    /// This is the encoding's post-model honesty gate.  The certificate
    /// gate cannot do this job – it deliberately evaluates `Distinct` as
    /// undetermined (its arithmetic-model rationale), and the e-graph
    /// guarantees nothing about *tableau* co-locations – so the spec
    /// registry (`injective_distinct_specs`) is checked directly against
    /// the values the model would print.  Value terms are hash-consed
    /// constants, so `TermId` equality *is* value equality here.
    ///
    /// Empty whenever no injective encoding is live (the common case: one
    /// iteration over an empty registry).
    pub(crate) fn injective_distinct_collisions(
        &self,
        manager: &TermManager,
    ) -> Vec<(TermId, TermId)> {
        let true_id = manager.mk_true();
        let Some(model) = self.outcome.model.as_ref() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (result_term, args) in &self.distinct.injective_distinct_specs {
            // Only a model in which this `distinct` term is TRUE demands
            // pairwise-distinct arguments.  A false `distinct` colliding is
            // exactly its meaning – not a dishonesty.
            if model.get(*result_term) != Some(true_id) {
                continue;
            }
            // Chain-shaped, not star-shaped: group the arguments by their
            // (colliding) value, then emit *consecutive* pairs in canonical
            // TermId order.  A strict trichotomy row composes by
            // transitivity, so k−1 chain clauses distinctify a k-member
            // collision group; a star (or clique) of C(k,2)-shaped pairs is
            // redundant work that measurably derails the re-descent.
            let mut by_value: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
            for &arg in args {
                let Some(&value) = model.assignments().get(&arg) else {
                    // No printed value: the model builder's distinct-default
                    // for unconstrained UF arguments covers it.
                    continue;
                };
                by_value.entry(value).or_default().push(arg);
            }
            for mut group in by_value.into_values() {
                if group.len() < 2 {
                    continue;
                }
                group.sort_unstable_by_key(|t| t.raw());
                for w in group.windows(2) {
                    out.push((w[0], w[1]));
                }
            }
        }
        out
    }

    /// The honesty half of the gate: with the round budget exhausted, a
    /// colliding candidate is downgraded to `Unknown` – never printed as
    /// `Sat` (measured: a cap-exhausted n = 60 run answered `sat` with a
    /// colliding model before this gate existed).
    pub(crate) fn downgrade_if_injective_model_dishonest(&mut self, manager: &TermManager) -> bool {
        if self.injective_distinct_collisions(manager).is_empty() {
            return false;
        }
        self.outcome.model = None;
        self.outcome.unsat_core = None;
        self.outcome.certification_failure =
            Some("injective-distinct model collision: separation rounds exhausted".into());
        true
    }

    /// The soft co-located split round (see the call site in `check_core`).
    ///
    /// For each *new* pair, emit one trichotomy clause
    /// `(= x y) ∨ x < y ∨ x > y` via [`Self::add_arith_trichotomy_clause`]
    /// (which also internalizes the equality atom and phases the strict
    /// literals along the acyclic term-order orientation, so the emerging
    /// arrangement is a consistent tournament rather than a pile of cycles
    /// the arithmetic solver must reject one conflict at a time).
    ///
    /// Returns `true` when at least one clause was added – the caller then
    /// resumes the search from the live trail.  `false` (nothing new, or the
    /// round cap) leaves the candidate to the honesty gates downstream,
    /// which answer `Unknown` rather than print a dishonest model.
    pub(crate) fn refine_colocated_splits(
        &mut self,
        manager: &mut TermManager,
        pairs: Vec<(TermId, TermId)>,
    ) -> bool {
        let pairs_len = pairs.len();
        /// Round cap.  Each round adds at least one new clause
        /// (deduplicated), so the loop is monotone and terminates on the
        /// clause count alone; this cap bounds the *rebuild + re-descent*
        /// cost of pathological churn.  At 256 pairs per search (see
        /// `nelson_oppen_combine`) that covers ~65k pairs – n = 200 free
        /// arguments converge, far larger arities fall through to the
        /// honesty gates, which answer `Unknown` rather than print a
        /// dishonest model.
        const MAX_COLOCATED_ROUNDS: u32 = 256;
        if self.distinct.colocated_rounds >= MAX_COLOCATED_ROUNDS {
            return false;
        }
        let mut added = false;
        for (a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.distinct.colocated_split_done.insert(pair) {
                continue;
            }
            // The clause is emitted into the *current* SAT scope, so a later
            // `pop` retracts it; journal the dedup key so the same pop
            // re-arms the pair (same discipline as
            // `NumericEqSplitPairAdded`).
            self.scopes
                .trail
                .push(crate::solver::trail::TrailOp::ColocatedSplitPairAdded { pair });
            self.add_arith_trichotomy_clause(pair.0, pair.1, manager, false);
            // Orient the fresh clause's strict literals along the pair's
            // canonical order, so the chain of proposals is born acyclic.
            // `add_arith_trichotomy_clause`'s own orientation hint is gated
            // to array-bearing problems (its originating family); without an
            // orientation here, a pure-LIA chain arrives as a random
            // tournament and the arithmetic solver pays one conflict per
            // cycle to sort it out.  Phase hints only – both literals stay
            // in the valid clause, every branch reachable.
            let lt_term = manager.mk_lt(pair.0, pair.1);
            let gt_term = manager.mk_gt(pair.0, pair.1);
            if let Some(&lt_var) = self.atoms.term_to_var.get(&lt_term)
                && let Some(&gt_var) = self.atoms.term_to_var.get(&gt_term)
            {
                self.sat.set_deterministic_phase(lt_var, true);
                self.sat.set_deterministic_phase(gt_var, false);
            }
            added = true;
        }
        if added {
            self.distinct.colocated_rounds += 1;
        }
        let _ = pairs_len;
        added
    }

    pub(crate) fn refine_arrangement_splits(
        &mut self,
        manager: &mut TermManager,
        pairs: Vec<(TermId, TermId)>,
    ) -> bool {
        /// Round cap: each round internalizes at least one *new* atom
        /// (deduplicated via `care_split_pairs`), so the loop is monotone;
        /// the cap bounds pathological churn.
        const MAX_ARRANGEMENT_ROUNDS: u32 = 64;
        if self.distinct.arrangement_rounds >= MAX_ARRANGEMENT_ROUNDS {
            return false;
        }
        let mut added = false;
        for (a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.distinct.care_split_pairs.insert(pair) {
                continue;
            }
            let eq_term = manager.mk_eq(pair.0, pair.1);
            let eq_lit = self.encode(eq_term, manager);
            // cvc5 parity: prefer trying the merge first – a true polarity
            // feeds the merge to EUF, where either congruence fires usefully
            // or the diseq side of the pair's context refutes it.
            self.sat.set_preferred_phase(eq_lit.var(), true);
            self.scopes.trail.push(TrailOp::CareSplitAdded {
                a: pair.0,
                b: pair.1,
            });
            added = true;
        }
        if added {
            self.distinct.arrangement_rounds += 1;
        }
        added
    }

    /// Return the incremental theory solvers to their base scope, keeping every
    /// fact the next search round is entitled to and dropping every fact that
    /// belonged to a search *branch*.
    ///
    /// # The leak this closes
    ///
    /// [`TheoryManager`] opens exactly one theory scope per SAT decision level
    /// (`push_theory_scope`) and unwinds them from its own `level_stack` on
    /// backtrack.  A CDCL(T) search that ends `Sat` **never backtracks**, so it
    /// returns with the EUF / arithmetic / bit-vector solvers several scopes
    /// deep, holding every assertion the winning branch made.  A fresh manager –
    /// built for the next MBQI round, or for the next `check` – starts with
    /// `level_stack == vec![0]`, and from that instant those scopes are
    /// *unreachable*: `on_backtrack(l)` pops only while `level_stack.len() > l +
    /// 1`, which is already false.  The branch's facts are committed for the
    /// lifetime of the `Solver`.
    ///
    /// That is a soundness hazard, not merely a leak.  The MBQI round that
    /// follows exists precisely to *retract* the branch the previous round chose:
    /// it adds an instantiation lemma such as `f(1) = 100 ⇒ x ≠ 1`, whose unit
    /// form drops the SAT trail to the root.  The next round then asserts `x ≠ 1`
    /// into a tableau that still contains the leaked `x = 1`, the arithmetic
    /// solver refutes it at decision level 0, and `solve_with_theory` answers
    /// `Unsat` on a satisfiable goal – before conflict analysis runs, so no
    /// honesty net is even consulted.
    ///
    /// # What the next round is entitled to
    ///
    /// Exactly the facts implied by the **root-level** SAT trail: the original
    /// ground assertions, plus every quantifier instance / e-matching lemma MBQI
    /// chose to keep.  The kept lemmas are universally justified instantiations,
    /// so they are sound at the base scope – and they are not stored in the
    /// theory solvers at all.  They live in the SAT clause database, where
    /// [`Self::encode`] put them and `nixie_sat::Solver::add_clause` committed
    /// their unit consequences at the root.  What must *not* survive is the
    /// third category: assertions that were merely a search-branch decision.
    ///
    /// # Why reset-and-replay rather than popping the leaked scopes
    ///
    /// Popping down to the base scope looks more surgical, and it was tried: it
    /// makes the MBQI loop diverge on `tests/mbqi_sat_certification.rs`.  The
    /// reason is that popping addresses only half of the desynchronisation.  The
    /// SAT trail and the theory scope stack must be re-aligned *together*, and
    /// the SAT side is already at the root (`add_clause` calls
    /// `backtrack_to_root` for a unit lemma without notifying the theory layer).
    /// Unwinding the theory scopes alone leaves the next round replaying the
    /// whole trail – decisions included – into what it believes is the base
    /// scope, which commits the *new* branch's facts permanently instead of the
    /// old one's: the same defect, one round later, and now unrecoverable.
    ///
    /// Dropping the trail to the root and re-deriving the theory state from it is
    /// the alignment that actually holds.  `solve_with_theory` restarts with
    /// `theory_processed == 0` and replays the entire trail through
    /// `TheoryManager::on_assignment`, so the three solvers are repopulated –
    /// through the ordinary assert path, re-interning terms and re-registering
    /// theory variables as they go – from exactly the constraints that are active
    /// now.  Nothing is re-encoded, so the clause database and the
    /// [`Self::encoded_terms`] memo are untouched and the clause count plateaus
    /// across rounds (`scope_rebase_tests::clause_count_plateaus_across_rounds`).
    ///
    /// This is the same reset-and-replay strategy the array-axiom refinement
    /// rounds and [`TheoryManager::resync_theory_state`] already rely on; the
    /// solvers support only level-scoped `pop`, never point removal of a single
    /// mid-scope assertion, so it is also the only available way to retract a
    /// fact that a leaked scope has put out of reach.
    ///
    /// # The one seam for theory-state teardown
    ///
    /// Four sites need the theory solvers returned to a state that reflects only
    /// what is currently asserted, and all four call this function: `check`'s
    /// entry, the array-axiom refinement boundary, the MBQI round boundary, and
    /// [`Self::pop`].  They are deliberately *not* allowed to hand-roll the set
    /// – see the comment in `pop`, where an open-coded copy of it drifted (it
    /// omitted `bv.reset()`).  [`Self::reset`] is the one exception: it performs
    /// a strictly larger teardown that also drops the quantifier engines, the
    /// term/variable tables and every side cache, so it does not reduce to this.
    ///
    /// # Invariant: theory-variable registrations are re-derived, never carried
    ///
    /// The encoder registers theory variables directly into these long-lived
    /// solvers as it internalises a term – `Solver::register_arith_atom` calls
    /// `ArithSolver::intern`, the `Var` arm of `encode_depth` calls it and
    /// `BvSolver::new_bv`.  Those registrations are wiped by the resets here, so
    /// the invariant this function relies on is:
    ///
    /// > every theory-variable registration a later round needs is re-performed
    /// > by the trail replay, not inherited from before the rebase.
    ///
    /// It holds because the theory solvers are told about a term only through
    /// an assertion, and every assertion path re-registers what it mentions:
    /// `ArithSolver::assert_{eq,le,ge,lt,gt}` call `intern` on each term of the
    /// linear expression they are given, `TheoryManager::process_constraint`
    /// re-interns EUF nodes through `intern_term_for_congruence` (plus
    /// `intern_arith_shared_terms` for the arithmetic operands), and
    /// `bit_blast_bv_pair` re-blasts both operands – falling back to
    /// `BvSolver::new_bv` for a leaf – before every BV check.  The replay runs
    /// `on_assignment` over the *whole* trail, so each of those paths is taken
    /// again for every atom that is still asserted.
    ///
    /// The encoder-side memos (`Solver::arith_terms`, `Solver::bv_terms`,
    /// `Solver::tracked_compound_terms`) are *not* cleared, and deliberately so:
    /// they gate assert-time work – journalling a `TrailOp`, walking a compound
    /// term – and not the theory-solver registration, which the replay owns.
    /// Clearing them would re-journal trail operations for assertions that are
    /// already on the trail.  The consequence to be aware of is the converse: a
    /// term in `arith_terms` that appears in *no* asserted constraint (so the
    /// replay never re-interns it) loses its `ArithSolver` variable and hence
    /// its model value.  That is a model-completeness matter, not a soundness
    /// one – such a term is unconstrained by construction, so any value
    /// satisfies it, `Model` completion supplies one, and the candidate model is
    /// still put through `Solver::model_refutes_assertions` before any `Sat`.
    pub(crate) fn rebase_theory_state(&mut self) {
        // Root-level facts stay on the trail; only the decisions go.
        self.sat.backtrack_to_root();
        self.euf.reset();
        self.arith.reset();
        // The bit-vector solver additionally accumulates unit facts at its own
        // base level (`assert_const` pinning `x = 5`), which are not wired into
        // `Solver::push` / `pop` at all and would otherwise outlive both the
        // check and a user `pop` – a stale `x = 5` refuting a later `(= x 6)`.
        //
        // A *unified* BV generation is the exception (Option A stage 1 of the
        // BV-circuit unification campaign, `bv_unified`): its tables name
        // vars of this SAT core, whose base-scope circuit clauses are
        // permanent, so the memo stays truthful across rebases and only the
        // embedded path's per-probe state is dropped.  Wiping here would
        // orphan every linked atom into the pending-unlinked honesty gate
        // and re-duplicate their circuits on the next link pass.
        self.reset_bv_theory_for_round();
        self.diff.reset();
        // The tableau these explanations were read out of is gone, and so are
        // the equalities they justified; keeping them would let a later conflict
        // cite literals belonging to a retracted scope.  This also returns the
        // absolute scope-depth counter to zero, matching the solvers.
        self.derived_reasons.clear();
    }

    /// Reset the BV theory solver for a search-round boundary (the rebase
    /// sites and the refinement rounds in `check_core`).
    ///
    /// A *unified* BV generation keeps its tables across rounds: they name
    /// main-core vars whose base-scope circuits are permanent, so the memo
    /// stays truthful and the round's re-drive must not orphan it.  A lazy
    /// generation takes the historical full reset (`assert_const` unit
    /// residue and per-probe learned clauses are real hazards there).
    pub(crate) fn reset_bv_theory_for_round(&mut self) {
        if self.bv_route.bv_unified {
            self.bv.reset_embedded_state();
        } else {
            self.bv.reset();
        }
    }

    pub(crate) fn intern_compound_uf_args_into_arith(&mut self, manager: &TermManager) {
        /// Bound on the number of fresh interface terms per call: the pass
        /// is O(apps × parse) and a pathological lemma set should not
        /// dominate the round.
        const MAX_NEW_INTERFACE_TERMS: usize = 256;

        // Re-run only when the encoded vocabulary grew since the last
        // repair.  A forced re-check of an unchanged goal re-runs the whole
        // search with exactly the same terms; re-walking (and re-parsing
        // every compound argument) on each redo is pure overhead.
        let vocab_size = self.atoms.var_to_term.len() + self.atoms.var_to_constraint.len();
        if vocab_size == self.bv_route.last_iface_repair_vocab {
            return;
        }
        self.bv_route.last_iface_repair_vocab = vocab_size;

        // Candidates come from the encoded vocabulary – the terms reachable
        // from the SAT-variable table and the encoded atom constraints – the
        // same terms the theory manager's eager EUF intern registers as
        // application arguments – so this pass can run *before* the
        // `TheoryManager` constructor takes the theory borrows.
        let mut candidates: Vec<TermId> = Vec::new();
        let mut roots: Vec<TermId> = Vec::new();
        for &term in &self.atoms.var_to_term {
            roots.push(term);
        }
        for constraint in self.atoms.var_to_constraint.values() {
            let (l, r) = match constraint {
                Constraint::Eq(l, r)
                | Constraint::Lt(l, r)
                | Constraint::Le(l, r)
                | Constraint::Gt(l, r)
                | Constraint::Ge(l, r) => (*l, *r),
                _ => continue,
            };
            roots.push(l);
            roots.push(r);
        }
        collect_apply_args(&roots, manager, &mut candidates);
        candidates.sort_unstable();
        candidates.dedup();
        let already: FxHashSet<TermId> = self.arith.interface_terms().iter().copied().collect();
        let mut fresh = 0usize;
        for arg in candidates {
            if fresh >= MAX_NEW_INTERFACE_TERMS {
                break;
            }
            // Leaves need no definition (a plain variable is interned on
            // first use; a constant is pinned by the existing machinery).
            let Some(node) = manager.get(arg) else {
                continue;
            };
            if matches!(
                node.kind,
                TermKind::Var(_) | TermKind::IntConst(_) | TermKind::RealConst(_)
            ) {
                continue;
            }
            // Only arithmetic-sorted arguments live in the linear solver.
            if node.sort != manager.sorts.int_sort && node.sort != manager.sorts.real_sort {
                continue;
            }
            if already.contains(&arg) {
                continue;
            }
            // Parse the argument's linear structure: arg = Σ cᵢ·tᵢ + k.
            // The `overflow` flag is the parser's exact-arithmetic bail (a
            // coefficient outside the rational range): such an argument is
            // not linearly definable here, so skip it.
            let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            let mut constant = num_rational::BigRational::zero();
            let mut overflow = false;
            if self
                .extract_linear_terms(
                    arg,
                    Rational64::one(),
                    &mut terms,
                    &mut constant,
                    manager,
                    &mut overflow,
                )
                .is_none()
                || overflow
            {
                continue;
            }
            // The definitional row's RHS must fit the tableau's bound type;
            // an exact-but-wide constant has no row to write.
            // `i64::MIN` numerators are excluded: the value fits, but its
            // negation (which row normalization performs) does not.
            let narrow = |c: &num_rational::BigRational| -> Option<Rational64> {
                let n = num_traits::ToPrimitive::to_i64(c.numer())?;
                let d = num_traits::ToPrimitive::to_i64(c.denom())?;
                if n == i64::MIN {
                    return None;
                }
                Some(Rational64::new(n, d))
            };
            let Some(constant) = narrow(&constant) else {
                continue;
            };
            if terms.is_empty() {
                // A pure constant (the parse collapsed it): nothing to
                // relate to other interface terms.
                continue;
            }
            // Definitional row: arg − Σ cᵢ·tᵢ = k.  The reason term is the
            // argument itself; it names no SAT atom, and the empty
            // `DerivedReasons` entry below keeps any certificate citing the
            // row contribution-free (same convention as the const pins).
            let mut row: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            row.push((arg, Rational64::one()));
            for (t, c) in terms {
                row.push((t, -c));
            }
            self.arith.assert_eq(&row, constant, arg);
            self.derived_reasons.record(arg, Vec::new());
            fresh += 1;
        }
    }

    /// Get a SAT variable for a term, then check satisfiability
    /// Debug aid for the qlock deep-conflict investigation. When the env var
    /// `NIXIE_TRACE_DECISIONS` is set, emit one line per SAT variable mapping it
    /// to the coarse kind of its term: `nixie-varlegend <var> <kind>`. Join on
    /// `<var>` with the `nixie-dec ... <var> ...` lines the SAT engine emits per
    /// decision (see `nixie_sat::Solver::trace_decision`) to see whether the
    /// search is branching on inequality atoms (`ineq`) or only on boolean
    /// structure (`bool`). No-op otherwise.
    #[cfg(feature = "std")]
    pub(crate) fn dump_var_legend_if_tracing(&self, manager: &TermManager) {
        // The legend belongs to the SAT core's decision trace: the same
        // `nixie_sat::decide` target.
        if !tracing::enabled!(target: "nixie_sat::decide", tracing::Level::DEBUG) {
            return;
        }
        for (var_idx, &term) in self.atoms.var_to_term.iter().enumerate() {
            let tag = manager
                .get(term)
                .map(|t| Self::term_kind_tag(&t.kind))
                .unwrap_or("none");
            tracing::debug!(target: "nixie_sat::decide", "nixie-varlegend\t{var_idx}\t{tag}");
        }
    }

    #[cfg(not(feature = "std"))]
    pub(crate) fn dump_var_legend_if_tracing(&self, _manager: &TermManager) {}

    /// Coarse term-kind bucket for the decision legend. The split that matters
    /// for the qlock/QF_IDL case is `ineq` (the DL conflict-relevant atoms)
    /// versus everything else.
    #[cfg(feature = "std")]
    pub(crate) fn term_kind_tag(kind: &TermKind) -> &'static str {
        match kind {
            TermKind::Lt(_, _) | TermKind::Le(_, _) | TermKind::Gt(_, _) | TermKind::Ge(_, _) => {
                "ineq"
            }
            TermKind::Eq(_, _) | TermKind::Distinct(_) => "eq",
            TermKind::True
            | TermKind::False
            | TermKind::Var(_)
            | TermKind::Not(_)
            | TermKind::And(_)
            | TermKind::Or(_)
            | TermKind::Xor(_, _)
            | TermKind::Implies(_, _)
            | TermKind::Ite(_, _, _) => "bool",
            TermKind::IntConst(_)
            | TermKind::RealConst(_)
            | TermKind::Neg(_)
            | TermKind::Add(_)
            | TermKind::Sub(_, _)
            | TermKind::Mul(_)
            | TermKind::Div(_, _)
            | TermKind::Mod(_, _) => "arith",
            _ => "other",
        }
    }

    /// Whether every assertion is built purely from Bool constants and
    /// Boolean connectives (the fast path's dispatch predicate; see the
    /// fast-path block in [`Self::check_core`]). A conservative structural
    /// walk over the assertions as written – any theory atom, any
    /// non-Bool-sorted sub-term, any quantifier rejects. Evaluated fresh at
    /// every check, so later assertions re-route to the general path.
    pub(crate) fn goal_is_pure_boolean(&self, manager: &TermManager) -> bool {
        !self.quant.has_quantifiers
            && self
                .asserted
                .assertions
                .iter()
                .all(|&a| term_is_pure_boolean(a, manager))
    }

    pub(crate) fn check_core(&mut self, manager: &mut TermManager) -> SolverResult {
        // `check_core` has many early returns, so the flag is set here and
        // cleared by the thin wrapper below rather than at each exit.
        self.solving = true;
        let verdict = self.check_core_solving(manager);
        self.solving = false;
        // Nothing may be left queued across the boundary: every `encode`
        // drains, and the encoder only queues while `solving` is set.
        debug_assert!(self.distinct.pending_numeric_eq_splits.is_empty());
        verdict
    }

    pub(crate) fn check_core_solving(&mut self, manager: &mut TermManager) -> SolverResult {
        // Per-check: the flag describes THIS check's verdict only.
        self.arith_enc.nl_dispatch_answered = false;
        self.ff.ff_dispatch_answered = false;
        self.arrays.array_axioms_saturated = false;
        self.arrays.array_witness_mints = 0;
        self.arrays.array_witness_budget_exhausted = false;
        self.fp.fp_fold_pending = false;
        self.fp.fp_fold_verify = false;
        // Per-goal theory-lemma log (certified mode reads it after the
        // search; see `solver/certification.rs`).
        self.derived_reasons.clear_theory_lemmas();
        // Per-search case-split bookkeeping: each CDCL search starts with a
        // fresh dedup set and round counter.  The case-split lemmas are added
        // at the current SAT assertion scope, so they are retracted by `pop`;
        // resetting here (rather than only on full `reset`) keeps the dedup set
        // consistent with the live clauses across a `push`/`check`/`pop` and a
        // later `check`, so a term a popped scope already split is re-split if
        // the live formula still needs it.  See [`int_case_split`].
        self.arith_enc.case_split_terms.clear();
        self.arith_enc.case_split_rounds = 0;
        // Check for trivial unsat (false assertion)
        if self.asserted.has_false_assertion {
            self.build_unsat_core_trivial_false();
            return SolverResult::Unsat;
        }

        if self.asserted.assertions.is_empty() && !self.user_state.active() {
            self.outcome.model = Some(Model::new());
            return SolverResult::Sat;
        }

        // Collect static formula features once for this goal (cached on
        // `self.asserted.last_features`, dropped by `invalidate_results` whenever the
        // assertion stack moves).  This is the nixie port of Z3's
        // `ast/static_features` walk; the feature-driven knob decisions below
        // – the difference-logic bound-propagation family gate and the VSIDS
        // branching heuristic – read it instead of the declared logic string,
        // because the logic string is only the coarse half of Z3's router
        // (CFG_LOGIC); the real configuration comes from the formula (CFG_AUTO).
        //
        // Z3's `CFG_AUTO` uses the declared logic to pick the setup *family*
        // and lets features refine the knobs within it, so a DL knob applies
        // when the formula is difference-logic-shaped AND the logic is a DL
        // logic (or is absent – the `setup_unknown(st)` path, classified purely
        // from features).  See `solver::static_features` for the mapping to
        // `smt_setup.cpp`.  The `Copy` predicates are read inside a block so
        // the `&mut` borrow of `self.asserted.last_features` ends before
        // `apply_feature_routing` takes `&mut self`.
        // Reuse the feature walk so non-FP goals pay no additional DAG scan.
        // Supported FP goals are decided before legacy pattern checks.
        let has_fp = self
            .asserted
            .last_features
            .get_or_insert_with(|| StaticFeatures::collect(manager, &self.asserted.assertions))
            .has_fp_terms();
        if has_fp && let Some(result) = self.dispatch_fp_hybrid(manager) {
            return result;
        }

        let ufidl_shape = {
            let features = self
                .asserted
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.asserted.assertions));
            // VSIDS is a pure branching heuristic – always sound – so it may
            // follow the features (Z3's `setup_QF_UFIDL(st)` shape: difference
            // logic + uninterpreted functions).  The declared logic still gates
            // the family when present (`is_dl_logic`), the `CFG_AUTO` split.
            // (The bound-propagation `is_dl_family` gate stays logic-driven in
            // `TheoryManager::new` – it is soundness-sensitive and nixie's
            // derived-reason variant is only validated on declared-DL input.)
            //
            // The feature signal is collected on the *preprocessed* assertions
            // (after `assert` runs `purify_numeric_uf_args`, `ite`-elim, …), so
            // a numeric constant purified into a fresh `__nixie_numarg_N`
            // variable turns a difference atom `(+ x c) ≤ k` into the
            // 2-variable `(+ x __nixie_numarg) ≤ k`, which `is_diff_atom`
            // correctly rejects.  That obscures the DL shape of real QF_UFIDL
            // inputs (e.g. the mathsat `vhard` family) and would drop VSIDS,
            // regressing them ~10⁴×.  Because VSIDS is sound, the gate falls
            // back to the declared logic as a second signal: a declared
            // `QF_UFIDL`/`UFIDL` (the validated DL+UF family) also gets VSIDS –
            // exactly the pre-feature logic-string route – so no real QF_UFIDL
            // input loses the heuristic to a purification artifact.
            features.has_uf()
                && (features.is_diff_logic()
                    || matches!(
                        self.asserted.logic.as_deref(),
                        Some("QF_UFIDL") | Some("UFIDL")
                    ))
        };
        self.apply_feature_routing(ufidl_shape);

        // Honesty gate (soundness): if the Tseitin encoder refused a
        // sub-formula because it was pathologically deep, the encoding is
        // incomplete and any model built over it is untrustworthy.
        //
        // This gate is deliberately the *first* thing after the two trivial
        // verdicts above.  `assert` sets the flag by skipping the deep term
        // entirely (see `encode.rs`), and every stage between here and the
        // CDCL(T) loop – the axiom instantiators, the five early-conflict
        // collectors, and the nonlinear/FP/string model attempts – walks those
        // same assertion terms.  Several of those walks recurse natively, so
        // running any of them on a term already known to exceed the encoder's
        // safe depth crashes the process instead of reaching this answer: a
        // flat `(str.++ x1 … x5000)` aborted here via
        // `check_string_constraints` -> `eval_ground_bool`, on a 1 MiB stack,
        // long before the gate was consulted.
        //
        // Cost of the earlier position: one of those collectors could have
        // refuted the assertion set outright, and an `Unsat` derived from a
        // partial encoding is still sound.  That precision is given up
        // knowingly – it only applies to inputs that carry an assertion deeper
        // than `ENCODE_DEPTH_LIMIT`, which the gate was already going to
        // answer `Unknown` for unless a collector happened to refute them
        // first, and "answers `Unknown`" beats "aborts the process".
        if self.asserted.encode_depth_exceeded {
            return SolverResult::Unknown;
        }

        // FP constant folding through EUF class pins: guarded *valid* lemmas
        // `(a = lit1) ∧ (b = lit2) → (fp.op(rm,a,b) = fold(lit1,lit2))` (and
        // the predicate / real-conversion forms) for every ground operation
        // whose operands pin.  Closes the unsat direction the pattern checks
        // miss (`x = c ∧ y = fp.add x x ∧ y = c2`), one round per check; see
        // `solver/fp_fold.rs`.  Runs BEFORE `instantiate_arith_axioms`: the
        // `RealToFp` fold's guard atoms mention `div`-bearing real
        // expressions, and minting them after the ar pass would leave the
        // terms axiom-less – the arith honesty gate and the
        // `arith_defs_incomplete` downgrade then turn every would-be verdict
        // into `Unknown`.
        self.fp.fp_fold_pending = self.instantiate_fp_folds(manager);

        // Supply the defining axioms of every internalised `div` / `mod` /
        // numeric-`ite` term before any stage inspects the arithmetic atoms:
        // without them those terms are free variables and both the honesty gate
        // and the CDCL(T) loop below would reason about a formula that has lost
        // the terms' semantics.
        self.instantiate_arith_axioms(manager);

        // Lift the mod-2 signature of the asserted integer equalities into
        // ground xor lemmas (parity obstructions across Bool/Int views).
        // Runs once per assertion generation, not per theory check.
        self.derive_parity_lemmas(manager);

        // Supply the defining axioms of every datatype term as well.  Without
        // them a selector, a tester and a constructor application are three
        // unrelated free symbols to the CDCL(T) core, and even
        // `(= (head l) 10) ∧ (= (head l) 11)` came back `sat`.
        self.instantiate_dt_axioms(manager);

        // Check string constraints for early conflict detection. Each scan
        // of this family walks every assertion's DAG; when the goal's
        // static features say the theory is absent (no string/fp/dt/array
        // term anywhere) the walk provably collects nothing, so the gate
        // skips it outright – inert by construction and the difference
        // between a per-check full-assertion sweep and a flag read for
        // every goal that isn't using the theory.
        let early_scan_features = {
            let features = self
                .asserted
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.asserted.assertions));
            (
                features.has_string_terms(),
                features.has_fp_terms(),
                features.has_dt_terms(),
                features.has_array_terms(),
                features.num_eqs > 0,
            )
        };
        let (goal_has_string, goal_has_fp, goal_has_dt, goal_has_array, goal_has_eqs) =
            early_scan_features;

        // Check string constraints for early conflict detection
        if goal_has_string && self.goal().check_string_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check floating-point constraints for early conflict detection
        if goal_has_fp && self.fp_goal().check_fp_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check datatype constraints for early conflict detection
        if goal_has_dt && self.goal().check_dt_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check array constraints for early conflict detection
        if goal_has_array && self.goal().check_array_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check bitvector constraints for early conflict detection
        if self.goal().check_bv_constraints(manager) {
            return SolverResult::Unsat;
        }

        // For NIA/NRA logics: dispatch all assertions to the full polynomial
        // solver first (NiaSolver or NlsatSolver). This gives a definitive
        // SAT/UNSAT for most benchmark problems without the CDCL(T) loop.
        // The nonlinear cell-decomposition dispatch is behind the `nlsat`
        // feature; without it this goal falls through to the relaxation
        // engine below and then to the search, whose honesty gate
        // (`arith_atoms_need_theory`) answers `unknown` for the nonlinear
        // atoms no theory could take. (Upstream v0.3.3.)
        // The eager finite-field dispatch (QF_FF Phase 3): pure
        // conjunctive goals over one or more prime fields are decided
        // whole-problem here, model validated exactly before `Sat`; a
        // declined goal falls through to CDCL(T), whose honesty gate
        // answers `unknown` rather than guessing.
        // Transcendental goals (exp/log/sin/cos/atan/sqrt) go to the
        // delta-ICP dispatcher BEFORE the polynomial engines: the NL
        // translator treats a transcendental subterm as an opaque variable
        // and must not see these goals at all.
        if let Some(trans_result) = self.dispatch_trans_solver(manager) {
            return trans_result;
        }

        #[cfg(feature = "nlsat")]
        if let Some(ff_result) = self.dispatch_ff_solver(manager) {
            match ff_result {
                SolverResult::Sat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    // Ownership belongs to this check only. The persistent
                    // presence flag must survive later mixed-theory assertions.
                    self.ff.ff_dispatch_answered = true;
                    return SolverResult::Sat;
                }
                SolverResult::Unsat => return SolverResult::Unsat,
                SolverResult::Unknown => {}
            }
        }
        #[cfg(feature = "nlsat")]
        if let Some(nl_result) = self.dispatch_nl_solver(manager) {
            match nl_result {
                SolverResult::Sat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    return SolverResult::Sat;
                }
                SolverResult::Unsat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    return SolverResult::Unsat;
                }
                SolverResult::Unknown => {}
            }
        }

        // The NIA-over-LP relaxation engine is `std`-gated, not `nlsat`-gated,
        // so it runs in BOTH builds – with the feature OFF
        // it is the only nonlinear decider left. It declines Real-sorted
        // variables outright, so QF_NRA goals pass through untouched.
        #[cfg(feature = "std")]
        {
            let is_nia = crate::solver::logic_contract::lookup(
                self.asserted.logic.as_deref().unwrap_or("ALL"),
            )
            .ok()
            .flatten()
            .is_some_and(|spec| spec.arith && spec.nonlinear && spec.integer)
                || (self
                    .asserted
                    .assertions
                    .iter()
                    .any(|&a| nla_relax::term_is_nonlinear_pub(a, manager))
                    && self
                        .asserted
                        .assertions
                        .iter()
                        .all(|&a| nla_relax::term_is_integer_sorted_pub(a, manager)));
            if is_nia && let Some(nl_result) = self.dispatch_nla_relaxation(manager) {
                match nl_result {
                    SolverResult::Sat => return SolverResult::Sat,
                    SolverResult::Unsat => return SolverResult::Unsat,
                    SolverResult::Unknown => {}
                }
            }
        }

        // Check nonlinear arithmetic constraints for early conflict detection
        // (static pattern matching, complementary to the dispatch above).
        // The static nonlinear UNSAT pattern detector is part of the `nlsat`
        // feature cluster (it lives in `check_nlsat`); without the feature
        // the honesty gate below owns the verdict. (Upstream v0.3.3 keeps the
        // detector compiled in; this fork's cluster is one module.)
        #[cfg(feature = "nlsat")]
        if self.check_nonlinear_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Positive FP path (completeness without sacrificing soundness): before
        // conceding `Unknown` on FP atoms below, try to construct and *verify* a
        // concrete floating-point model.  `try_fp_model_sat` pins every FP-sorted
        // term to a bit-exact IEEE-754 value and only reports success when every
        // assertion evaluates to `true` under it, so the resulting `Sat` is a
        // genuine model witness rather than a guess.
        if self.fp_goal().fp_atoms_need_theory(manager)
            && self.goal().try_fp_model_sat(manager)
            && !self.downgrade_if_injective_model_dishonest(manager)
        {
            return SolverResult::Sat;
        }

        // Honesty gate (soundness): there is no complete String / FP theory
        // wired into the CDCL(T) core – `encode.rs` maps string and FP atoms to
        // fresh SAT variables, and the checks above only detect a fixed set of
        // definite conflicts.  If any such atom survives without a proven
        // conflict, we must answer `Unknown` instead of letting the SAT core
        // treat it as a free Boolean, which would report a spurious `Sat` for
        // formulas like `(= s "abc") ∧ (str.contains s "xyz")` or
        // `fp.lt x y ∧ fp.lt y x`.
        if self.goal().string_atoms_need_theory(manager) {
            // Before conceding, try to construct and verify a concrete string
            // model. A verified witness is a sound `Sat` certificate; otherwise
            // keep the honest `Unknown`.
            if self.ground_string_model_sat(manager)
                && !self.downgrade_if_injective_model_dishonest(manager)
            {
                return SolverResult::Sat;
            }
            {
                return SolverResult::Unknown;
            }
        }
        if self.fp_goal().fp_atoms_need_theory(manager) {
            // Fold clauses were asserted this check: the formula may be
            // refutable through them (the value-mark conflicts live in the
            // CDCL(T) search's EUF layer, not in this early phase), so the
            // early `Unknown` would abandon a decidable goal.  The same
            // holds for predicates with a SAME-CLASS refutation candidate
            // (`fp.lt (fp.abs a) (fp.abs b)` under `(= a b)` – congruence
            // merges the operands in-search and the strict comparison
            // conflicts).  Fall through to the search; any `Sat` it returns
            // must first survive `try_fp_model_sat` (see the
            // `SatResult::Sat` arm) – the free-Boolean fp atoms mean a raw
            // search `Sat` proves nothing.
            if self.fp.fp_fold_pending
                || self
                    .fp_goal()
                    .fp_predicates_have_congruence_candidates(manager)
            {
                self.fp.fp_fold_verify = true;
            } else {
                return SolverResult::Unknown;
            }
        }

        // Honesty gate (soundness): an arithmetic comparison / equality atom that
        // could not be turned into a linear constraint (it contains Div/Mod, a
        // nonlinear product, or an out-of-range constant) has no theory
        // constraint attached – `encode.rs` left it as a free Boolean.  Trusting
        // the SAT layer to guess a truth value for such an atom yields a
        // spurious Sat/Unsat.  If the nonlinear dispatch above could not decide
        // the problem and such an atom survives, answer `Unknown`.
        if self.arith_atoms_need_theory(manager) {
            {
                return SolverResult::Unknown;
            }
        }

        // Pure QF_BV fast path (Z3's `qfbv` pipeline shape): when every
        // assertion lives in the quantifier-free Bool+BV fragment, blast the
        // whole formula into the BV solver's embedded SAT instance and decide
        // it with a single run, instead of the lazy atom-replay interaction
        // loop below (which re-solves a ~100 k-clause instance per probe and
        // only ever sees the real constraints one atom assignment at a time).
        // `None` = outside the fragment or cannot decide honestly: fall
        // through to the general CDCL(T) loop.
        if let Some(result) = self.dispatch_pure_bv_solve(manager) {
            return result;
        }

        // Stage-4 routing (`bv_dispatch_unified`): the goal above was
        // declined *because of the routing*, so the unified general path
        // owns it – but the dispatch's equivalence-preserving preprocessor
        // (solve-eqs, ring elimination, SOM/poly-identity rewriting) has no
        // unified equivalent, and without it whole families become
        // search-hard (multiplier-verification identities: the wienand
        // distributivity shape timed out).  The rewrite of the assertion
        // set is *implied by* the originals (the dispatch's own `Unsat`
        // verdicts rest on that), so asserting it alongside is sound in
        // both directions: implied units can only strengthen refutation,
        // and every model of the originals satisfies the rewrites.  E.g.
        // the wienand identity folds to `false` and refutes on the spot.
        let defer_active =
            self.bv_defer_blast_enabled() && !self.bv_route.deferred_bv_asserts.is_empty();
        if defer_active && !self.bv_dispatch_unified() {
            // The deferral's asserts were admitted under the unified routing;
            // if that routing is off at check (env flip), fall back to raw.
            self.flush_deferred_bv_asserts_raw(manager);
        }
        if self.bv_dispatch_unified()
            && !self.bv_route.has_bv_wide_mul
            && !self.bv_route.bv_terms.is_empty()
            && self.bv_route.all_assertions_bv_fragment
            && (self.bv_route.bv_preprocess_at_count != self.asserted.assertions.len()
                || defer_active)
            && !self.config.knobs.bv_no_parity
        {
            self.bv_route.bv_preprocess_at_count = self.asserted.assertions.len();
            let pp = self.bv_preprocess_assertions(manager);
            if tracing::enabled!(target: "nixie_solver::bv::preprocess", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::bv::preprocess",
                    "[defer] stage4 runs, rewritten={} deferred={}",
                    pp.rewritten.len(),
                    self.bv_route.deferred_bv_asserts.len()
                );
            }
            // Folded-identity delivery, take two: the rewrites are implied
            // by the originals *jointly*, so a rewrite set that is
            // trivially contradictory – one variable pinned to two distinct
            // constants, or a bare `false` – refutes the goal with a
            // level-0 conflict as soon as those units are emitted,
            // regardless of the literal-only emission gate below.
            // That gate exists for trajectory stability (verbose implied
            // clauses reshaped three boundary goals), but it also drops the
            // two *unit pins* that carry the folded refutation: a
            // `wienand-cav2008/distrib*` goal collapses to `v = 1 ∧ v = 0`
            // at every width, yet its `Fresh__N` plumbing tail hands the
            // ring pass one `const = var` equation, so
            // `used_ring_elimination` disables non-literal emission
            // wholesale and the search drowns in the raw multiplier miter
            // (10 s-cap timeouts vs Z3's 15 ms preprocess-time refutation,
            // `solve-eqs-elim-vars 14`, zero conflicts).  When the whole
            // set is trivially unsat the rewrites cannot reshape any
            // trajectory – the refutation is immediate – so the gate is
            // bypassed and the units emitted (the three protected goals
            // are solvable, so their sets never take this branch, and
            // their path is bit-identical).  Emission (rather than an
            // early return) also keeps the deferral bookkeeping and the
            // `has_false_assertion` tail running, and leaves the level-0
            // conflict in the SAT core for later same-set checks after a
            // pop (`deferred_incremental_sequence_matches`).
            let trivially_unsat =
                bv_preprocess::rewrite_set_trivially_unsat(&pp.rewritten, manager).is_some();
            if trivially_unsat
                && tracing::enabled!(target: "nixie_solver::bv::preprocess", tracing::Level::DEBUG)
            {
                tracing::debug!(target: "nixie_solver::bv::preprocess",
                    "[defer] stage4 rewrite set trivially unsat – emitting the refutation units"
                );
            }
            // Every rewrite the preprocessor emits is implied by the
            // originals, so asserting them alongside is sound in both
            // directions: the plain solve-eqs pass substitutes
            // definitions, and the ring pass isolates a variable only over
            // an ODD coefficient (a unit of Z/2^w) in an equation that is
            // linear in it – the equation then *determines* the variable,
            // so the substituted assertions are consequences of the
            // original set.  (The historical full gate on ring rewrites
            // rested on "ring elimination divides by non-units", which has
            // been false since the pass was introduced – its pivots were
            // always odd-only; the false-sat the gate reacted to was the
            // *linearity* bug, fixed by the no-other-monomial check.
            // What the full un-gating cost: three 25 s-boundary goals on
            // the 509-file re-screen regressed to `unknown` – implied but
            // verbose clauses reshape the search trajectory – so when the
            // ring pass participated, only its *literal* rewrites are
            // asserted (a `false` consequence refutes on the spot, which
            // is exactly the `cohencu` shape; everything else keeps the
            // pre-ring assertion set and therefore the old trajectory).
            let ring_participated = pp.used_ring_elimination;
            for &r in &pp.rewritten {
                if !defer_active && ring_participated && !trivially_unsat {
                    let is_literal = manager
                        .get(r)
                        .is_some_and(|t| matches!(t.kind, TermKind::True | TermKind::False));
                    if !is_literal {
                        continue;
                    }
                }
                self.emit_assertion_clauses(r, manager);
                self.link_or_blast_bv_circuits(r, manager);
            }
            // With the deferral active these rewrites are the *only* circuit
            // set (the raw asserts were never emitted); drop the deferral so
            // later checks do not re-flush.
            if defer_active {
                self.bv_route.deferred_bv_asserts.clear();
                self.bv_route.deferred_flush_pending = false;
                self.bv_route.deferred_eliminations = pp.eliminations.clone();
            }
            // Honesty gate, take two: the deferral's emission happens *after*
            // the gate read at the top of `check_core`, and an encoder that
            // refuses a pathologically deep sub-formula would otherwise
            // leave unconstrained atoms behind a `Sat` verdict.
            if defer_active && self.asserted.encode_depth_exceeded {
                return SolverResult::Unknown;
            }
            if self.asserted.has_false_assertion {
                self.build_unsat_core_trivial_false();
                return SolverResult::Unsat;
            }
        } else if defer_active {
            // The stage-4 gate refused (fragment broke, no-parity set, or the
            // preprocess cache is current): the deferred assertions must not
            // stay unencoded – raw emission restores assert-time semantics.
            self.flush_deferred_bv_asserts_raw(manager);
        }

        // Equality-logic transitivity preprocessing (Sparse method, Bryant &
        // Velev). Self-gates to pure equality logic; for families like
        // `eq_diamond` it makes the search polynomial instead of 2^N. When it
        // applies, the SAT core plus these clauses is a *complete* decision
        // procedure for the formula, so we solve with plain SAT and skip the
        // CDCL(T) loop entirely (the EUF theory would otherwise still emit the
        // chain-conflict clauses that cause the exponential blowup). No-op for
        // any formula with functions, arithmetic, bit-vectors, arrays, strings,
        // or quantifiers.
        if !self.user_state.active() && self.equality_transitivity_preprocess(manager) {
            return self.solve_equality_via_sat(manager);
        }

        // Seam 1 of 2: rebuild all three incremental theory solvers from the
        // live assertion set before this check starts searching.
        //
        // The previous `check` on this solver ended either `Sat` – in which case
        // it never backtracked and left the theory solvers several decision
        // scopes deep, holding that check's branch facts – or `Unsat`, which
        // returns from `solve_with_theory` without unwinding either.  Nothing
        // between two `check` calls pops those scopes: `Solver::pop` is the only
        // other place that clears them, and a script need never call it.  An
        // interposed `(check-sat)` could therefore change the answer of the next
        // one, which is exactly what `tests/scope_leak_hazard.rs` demonstrates.
        //
        // See `rebase_theory_state` for why this is a reset-and-replay rather
        // than a scope unwind, and for the BV solver's own (older) reason to be
        // reset here: its base-level unit facts are not wired into
        // `Solver::push` / `pop` and would leak across a user scope as well.
        self.rebase_theory_state();

        // z3-style axiom-based arithmetic↔EUF equality sharing: add triangle
        // axioms `(t = c) ⟺ (t ≤ c ∧ t ≥ c)` for the fresh `ite`-result terms
        // vs the integer constants in the formula.  This lets CDCL + the arith
        // consistency check drive theory combination soundly (atom-backed merge
        // reasons), complementing the model-based merging in `final_check`.
        // Must run after all assertions are encoded so the arith term set is
        // complete.
        self.axiomatize_arith_constant_equalities(manager);

        // Eager finite-domain splits on equality-ite table indices (0..N with
        // N small).  Gives CDCL concrete `(= idx k)` atoms so flattened table
        // covering clauses unit-propagate – critical for tool-generated QF_LIA
        // lookup problems where the first SAT model otherwise disagrees with
        // arithmetic and trips the model-refutation honesty gate.
        self.eager_table_index_case_split(manager);
        self.eager_binary_result_case_split(manager);
        // Connect `(> idx c)` / `(> r 0)` atoms to domain equalities so nested
        // ite guards fire by unit propagation once CDCL picks a value.
        self.link_table_index_comparisons(manager);

        // Theory-aware decision hint: prioritize finite-domain value atoms.
        // An enumeration leaf is an `Eq` whose one side is a variable, so a
        // goal with no equality anywhere (the graph corpus: pure clauses)
        // cannot produce a single bump – skip the full per-assertion
        // subterm walk. Inert: `num_eqs` counts equalities of every sort.
        if goal_has_eqs {
            self.bump_finite_domain_enumerations(manager);
        }

        // Ensure arith trichotomy for ALL numeric equalities/disequalities,
        // including those inside `let` bindings (array select results).
        self.ensure_numeric_equality_splits(manager);

        // One deadline for every refinement round in this public check.
        #[cfg(feature = "std")]
        let deadline = self.budget.check_deadline;

        // Order-encoding fallback (Option A stage 2, `bv_unified`): any
        // `distinct` spec still pending gets its pairwise encoding here, at
        // base scope, before the search and the theory-manager borrow.
        self.materialise_pending_order_specs(manager);

        // Pre-encode care-graph equality atoms (cvc5-style `ensureLiteral`)
        // so CDCL can branch on shared-term arrangements during the single
        // search, before borrowing the theory solvers out to the TheoryManager.
        self.pre_encode_care_graph_atoms(manager);

        // Eager integer case-split lemmas (the z3 `arith_eq_adapter` /
        // cvc5 `ensureLiteral` half of the architecture; see
        // [`int_case_split`]): every int-sorted UF argument whose finite
        // range the level-0 interval fixpoint derives gets its
        // `(or (= t lo) .. (= t hi))` clause asserted BEFORE the search, so
        // CDCL branches on the arrangement from conflict #1 instead of
        // reaching an unchecked candidate.  Ranges that need the LP fallback
        // (the reactive half) cannot be derived here - the simplex is empty
        // pre-search - and stay with [`Solver::refine_int_case_split`].
        self.assert_eager_int_case_splits(manager);

        // Debug: dump the SAT-var -> term-kind legend before the theory
        // solvers are borrowed out to `theory_manager` (after which `self` is
        // partially borrowed for the whole CDCL search). See
        // `dump_var_legend_if_tracing`.
        self.dump_var_legend_if_tracing(manager);

        // Pure integer difference-logic routing, gated the way Z3 gates it
        // (`setup_QF_IDL`: the declared logic plus the structural
        // `is_in_diff_logic(st)` check): a QF_IDL input whose arith atoms are
        // all difference-shaped, integer-sorted, quantifier- and UF-free with
        // no `ite` results runs the dense DL core as the ONLY arithmetic
        // engine – atoms are not duplicated into the simplex tableau.  The
        // first atom the DL engines reject breaks purity at runtime and
        // replays into the simplex (see `TheoryManager::break_dl_purity`),
        // so this is a routing hint, not a soundness assumption.  Undeclared
        // logics keep the general path (Z3's `CFG_UNKNOWN` falls back to the
        // generic theories too); the structural checks then keep mixed
        // API-level inputs off the route as well.
        let pure_dl = {
            let features = self
                .asserted
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.asserted.assertions));
            // Z3's `setup_QF_IDL` gates the dense difference engine on
            // `st.is_dense()`; measured here, that split LOSES the qlock
            // family (751-constant graphs, well inside the dense node
            // budget): qlock-4-10-11.base runs 1.8s unsat on the pure dense
            // route vs timeout on both the simplex path and a sparse-engine
            // route.  So the pure dense route serves every QF_IDL input
            // whose vocabulary fits; the first atom over the
            // [`DenseDlCore`] node/weight budget degrades purity and
            // replays into the simplex (see `break_dl_purity`), which
            // covers the genuinely-too-large sparse graphs (gryzzles).
            let route = self.asserted.logic.as_deref() == Some("QF_IDL")
                && features.is_diff_logic()
                && features.has_int
                && !features.has_real
                && !features.has_uf()
                && features.num_quantifiers == 0
                && self.ite.ite_result_terms.is_empty();
            if tracing::enabled!(target: "nixie_solver::dl_route", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::dl_route",
                    "nixie-dl-route\troute={} is_diff_logic={} dense={} has_int={} has_real={} has_uf={} quant={} ite_results={} consts={}",
                    route,
                    features.is_diff_logic(),
                    features.is_dense(),
                    features.has_int,
                    features.has_real,
                    features.has_uf(),
                    features.num_quantifiers,
                    self.ite.ite_result_terms.len(),
                    features.num_uninterpreted_constants
                );
            }
            route
        };

        // Sparse difference engine route: the declared DL logics the dense
        // integer core does not cover (QF_RDL's reals, QF_UFIDL's UF
        // combination), plus QF_IDL itself – where it serves as a
        // conflict-lemma layer AFTER the pure dense route degraded (an
        // over-budget vocabulary broke purity and replayed into the
        // simplex; Z3's `theory_diff_logic` role in a combination).
        // Conflict-check-only, no propagation.  The structural
        // `is_diff_logic` gate at routing time still holds for the whole
        // input, so the sparse engine only ever sees difference atoms.
        // Measured neutral on the degraded families (gryzzles TO with or
        // without it); kept because it is Z3's shape for declared DL
        // logics and validated by the full suite + parity.
        let sparse_dl = self
            .asserted
            .logic
            .as_deref()
            .is_some_and(|l| matches!(l, "QF_RDL" | "QF_UFIDL" | "UFIDL" | "QF_IDL"));

        // Pure-DL completeness: an arithmetic disequality the encoder's
        // structural trichotomy walk missed (an `Eq` under `xor`/`=>`-antecedent
        // or otherwise outside `add_arith_diseq_split`'s descent) reaches the
        // difference engine unrepresented – the closure can then only build
        // models that violate it, and the honest answer degrades to Unknown.
        // Ensure every numeric equality in the assertions carries its
        // trichotomy clause so a false `Eq` always forces a strict split the
        // DL engines can consume.  (Idempotent across `check`s: the clause
        // set is a tautology per equality, and `pure_dl` excludes the
        // quantified goals whose MBQI rounds the clause budget pins.)
        if pure_dl {
            self.ensure_numeric_equality_splits(manager);
        }

        // Pure-Boolean fast path: nothing theory-shaped was encoded – no
        // SAT var maps to a theory constraint, no BV/arith/array/datatype/
        // float/string terms exist, no quantifier rounds are pending – so
        // the `TheoryManager` the general path constructs below would be
        // pure per-backtrack glue (measured ~11 % of a certified run on a
        // propositional re-encode: EUF `pop`/congruence bookkeeping on a
        // formula with no theory atoms). Solve the SAT instance directly.
        //
        // Soundness: the predicate is evaluated fresh at every `check_core`
        // from the structural state the encoder just produced, so a later
        // assertion that introduces theory content re-routes to the general
        // path on the next check. With no constrained vars the theory
        // callbacks provably never fire (`on_assignment` early-returns for
        // unconstrained vars; EUF/arith/BV have no atoms to replay), so
        // detaching them cannot change the verdict – only the per-conflict
        // overhead. Model building (`build_model`) and unsat cores read the
        // same SAT model/database the general path would. Blocking clauses
        // (a search restriction, not lemmas) keep `check_sat_only`'s
        // honesty caveat: an Unsat over a restricted database is Unknown.
        if !self.user_state.active() && self.goal_is_pure_boolean(manager) {
            // Statistics parity: `Statistics::propagations` counts search
            // work the caller can observe (the general path's theory
            // callbacks bump it per assignment notification). Feed the
            // SAT core's delta in so `:statistics` and the verdict-cache
            // tests keep the same contract with no manager attached.
            let props_before = self.sat.stats().propagations;
            match self.sat.solve() {
                SatResult::Unsat => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    if self.blocking_clauses_present() && self.outcome.model_blocks_nongenuine > 0 {
                        self.outcome.model = None;
                        self.outcome.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // Blocks whose refutations were all GENUINE exclude
                    // only assignments that provably violate the
                    // assertions (the projection covers every variable
                    // the refutation read – see `model_refutation_kind`),
                    // so an `Unsat` over assertions+blocks is an `Unsat`
                    // of the assertions themselves.  The blanket
                    // downgrade (upstream #40) applied this rule to
                    // width-limit blocks too, discarding genuine
                    // refutations (the LRA gap survey's second residual
                    // class).
                    self.build_unsat_core();
                    return SolverResult::Unsat;
                }
                SatResult::Unknown => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    return SolverResult::Unknown;
                }
                SatResult::Sat => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    self.build_model(manager);
                    return SolverResult::Sat;
                }
            }
        }

        // Interface repair (see `intern_compound_uf_args_into_arith`): run
        // before the constructor takes the theory borrows.  The candidate
        // arguments come from the encoded vocabulary (`term_to_var`), the
        // same terms the constructor's eager EUF intern is about to register
        // as application arguments – so compound linear arguments get their
        // definitional arithmetic rows before the first search misses the
        // congruence they enable.  With no uninterpreted function anywhere
        // in the goal there are no application arguments to repair, so the
        // vocabulary walk is provably empty – skip it (a full
        // var-table walk per check otherwise, on every UF-free goal).
        let goal_has_uf = self
            .asserted
            .last_features
            .get_or_insert_with(|| StaticFeatures::collect(manager, &self.asserted.assertions))
            .has_uf();
        if goal_has_uf {
            self.intern_compound_uf_args_into_arith(manager);
        }

        // Run SAT solver with theory integration
        let zero_term = manager.mk_int(0);
        let mut theory_manager = TheoryManager::new(
            manager,
            &mut self.euf,
            &mut self.arith,
            &mut self.bv,
            &mut self.diff,
            &mut self.registered_theories,
            &mut self.arrays.array_theory,
            &self.bv_route.bv_terms,
            &self.atoms.var_to_constraint,
            &self.atoms.var_to_parsed_arith,
            &self.atoms.aprop_reason_to_var,
            &self.atoms.term_to_var,
            &self.atoms.var_to_term,
            &self.quant.numarg_proxies,
            &self.arith_enc.interface_const_pins,
            zero_term,
            &self.ite.ite_result_terms,
            &mut self.derived_reasons,
            self.config.theory_mode,
            self.config.knobs,
            &mut self.statistics,
            self.budget.check_theory_conflict_ceiling,
            self.config.max_decisions,
            self.config.max_bv_embedded_checks,
            self.bv_route.has_bv_arith_ops,
            self.arrays.has_array_ops,
            Some(&self.atoms.encoded_terms),
            self.budget.check_deadline,
            self.asserted.logic.as_deref(),
            pure_dl,
            sparse_dl,
            self.distinct.has_injective_distinct,
            &self.distinct.injective_distinct_specs,
            self.sets.has_set_or_bag_terms,
        );

        // MBQI loop for quantified formulas
        let max_mbqi_iterations = 100;
        let mut mbqi_iteration = 0;
        // The quantifier-free assertions, registered once per search for
        // the completed-structure assertion gate (see
        // `MBQIIntegration::ground_assertions_hold`): the persistent
        // structure is an interpretation candidate whose quantifier story
        // the nested checker certifies – its *ground* story must be
        // checked just as explicitly before `Satisfied` may print `sat`
        // (the completed-vs-asserted divergence class the sixteenth
        // follow-up decoded).
        self.mbqi.note_goal(&self.asserted.assertions);
        self.mbqi.set_ground_assertions(
            self.asserted
                .assertions
                .iter()
                .copied()
                .filter(|&a| !nixie_core::tactic::contains_quantifier(a, manager))
                .collect(),
        );
        // Consecutive MBQI rounds that produced nothing (no instantiation,
        // no certification).  The bail below fires on a *streak* rather
        // than a total: productive rounds – ones whose nested-check
        // counterexamples became forcing instances – are what close
        // definitional-axiom models (the set-family diagonal pins land
        // around rounds 8-12), while a re-checked goal's unproductive
        // rounds are pure cost.  A streak bound lets convergence run and
        // caps waste.
        let mut unproductive_mbqi_streak = 0;
        let mut insts_before = self.mbqi.stats().total_instantiations;

        // Lazy array-axiom and late membership-congruence refinement rounds.
        // Bounded independently of MBQI; exhausting this cap yields Unknown.
        let max_theory_refinement_rounds = 256;
        let mut theory_refinement_rounds = 0;
        // Unified-BV pending-link rounds (see the `Sat` exit): each round
        // links every late-minted BV atom found by the previous search, so
        // one round is the common case; the cap guards against a
        // pathological minting source.
        let mut bv_pending_rounds: u32 = 0;

        // NOTE: there is deliberately NO wall-clock gate on the non-convex
        // integer case-split refinement below.  The refinement is the only
        // thing standing between a QF_UFLIA/QF_UFIDL candidate `Sat` and the
        // non-convex Nelson-Oppen hole (an integer UF argument pinned to a
        // small finite domain needs its `(or (= t lo) .. (= t hi))` lemma
        // before CDCL can branch on the arrangement); gating it on
        // `Instant::elapsed()` made the *verdict* a function of machine load
        // – measured on QF_UFLIA/wisas/xs_8_13.smt2: identical invocations of
        // the same binary flipped 7×`sat` / 1×`unsat`, and forcing the two
        // arms gave 5×`sat` (budget 0) vs 5×`unsat` (budget ∞).  A skipped
        // closing round is a potentially-wrong `sat`, which
        // `spec/system/verification.md` §2.1 makes a bug at n = 1, never a
        // trade for speed.  The
        // refinement's own cost is bounded deterministically
        // (`MAX_CASE_SPLIT_ROUNDS`, `PER_ROUND_CAP`); an overall unaffordable
        // search is the user's resource limit's business (`timeout_ms` →
        // honest `unknown`), never a silent verdict flip.

        loop {
            // Enforce the wall-clock timeout between MBQI rounds.  Mid-`solve`
            // enforcement lives in the theory callbacks (see TheoryManager).
            #[cfg(feature = "std")]
            if let Some(d) = deadline {
                if nixie_time::Instant::now() >= d {
                    return SolverResult::Unknown;
                }
            }

            // Freeze-set collapse: freeze every theory-mapped variable
            // before the (possibly first) solve – its pre-search passes and
            // the inprocessing schedule then skip these, transforming only
            // Boolean-structure vars.  Idempotent set insertion covers atoms
            // asserted since the previous check.
            if self.config.knobs.freeze_collapse {
                let vars: Vec<_> = self.atoms.var_to_constraint.keys().copied().collect();
                self.sat.freeze_theory_vars(vars);
            }
            let sat_result = if self.user_state.active() {
                let mut callback = user_propagation::UserCallback::new(
                    &mut theory_manager,
                    &mut self.user_state,
                    manager,
                );
                let result = self.sat.solve_with_theory(&mut callback);
                if callback.invalid {
                    SatResult::Unknown
                } else {
                    result
                }
            } else {
                self.sat.solve_with_theory(&mut theory_manager)
            };
            // If a genuine theory conflict was suppressed because the conflict
            // limit was hit, the theory manager reported `Sat` to the SAT solver
            // to force it to stop searching.  That `Sat` is a resource-exhaustion
            // signal, NOT a proof of satisfiability: the model on the table may
            // violate a theory constraint whose conflict we refused to report.
            // We must answer `Unknown` rather than trust such a `Sat`.
            //
            // `unjustified_conflict` is the same shape for a different cause:
            // a theory refuted the assignment but the manager could not build a
            // clause for it (no reason literal could be blamed), so the conflict
            // was aborted instead of being emitted as the empty clause.  A
            // dropped conflict never justifies `Sat` either.
            let resource_exhausted =
                theory_manager.resource_exhausted() || theory_manager.unjustified_conflict();
            // Drain the arrangement-split requests here (before any `&mut
            // self`/`&mut manager` use below) so the manager's borrows end at
            // this point, exactly as they do on the paths that rebuild it.
            let arrangement_pairs = theory_manager.take_arrangement_splits();
            let colocated_split_pairs = theory_manager.take_colocated_split_pairs();
            match sat_result {
                SatResult::Unsat => {
                    // Soundness gate: a model-blocking clause (see
                    // `model_blocking`) is a restriction of the search space,
                    // not a consequence of the assertions – the gate that
                    // triggered it fires on the *evaluator's* width limit as
                    // well as on a genuine violation.  "No model outside the
                    // excluded region" is therefore not `unsat`, and there is
                    // no core to hand over: the resolution proof rests on
                    // clauses no assertion entails, so `unsat_core` is cleared
                    // rather than built.  (Upstream #40.)
                    //
                    // Accepted cost: a *genuine* refutation found after
                    // blocking started also surfaces as `Unknown`.  That is
                    // precision, not soundness, and the verdict lattice stays
                    // `Unknown -> {Sat, Unknown}`.
                    if self.blocking_clauses_present() {
                        self.outcome.model = None;
                        self.outcome.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    self.build_unsat_core();
                    // After a theory/Boolean conflict has been turned into an
                    // unsat core: the core must name assertions that still
                    // exist in this context (see `check_unsat_core`).
                    self.debug_check_invariants("check_core: after unsat-core construction");
                    return SolverResult::Unsat;
                }
                SatResult::Unknown => {
                    return SolverResult::Unknown;
                }
                SatResult::Sat => {
                    #[cfg(debug_assertions)]
                    if tracing::enabled!(target: "nixie_solver::scan", tracing::Level::DEBUG) {
                        theory_manager.debug_scan_theory_model_violations("check_core Sat");
                        theory_manager.debug_scan_congruence_gaps(8);
                    }
                    if resource_exhausted {
                        // Item 96's CDCL-visible branch channel: when the
                        // exhaustion is a PURE arith abstention (the theory's
                        // internal search gave up – the branch-walk ray –
                        // nothing was suppressed), the theory may have
                        // requested branch atoms.  Minting them and
                        // re-solving teaches CDCL the branching dimension
                        // the internal B&B lacks (Z3's architecture);
                        // every OTHER exhaustion cause (dropped conflicts,
                        // errors, the deadline) must keep poisoning `Sat`
                        // for the instance's life – the rebase below would
                        // clear the sticky flags, so those causes skip the
                        // channel and concede `Unknown` as before.
                        let may_branch_round = theory_manager.abstention_exhausted()
                            && !theory_manager.unjustified_conflict()
                            && self.config.max_conflicts == 0;
                        if may_branch_round && self.refine_lia_branch_requests(manager) {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            self.rebase_theory_state();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.arrays.array_theory,
                                &self.bv_route.bv_terms,
                                &self.atoms.var_to_constraint,
                                &self.atoms.var_to_parsed_arith,
                                &self.atoms.aprop_reason_to_var,
                                &self.atoms.term_to_var,
                                &self.atoms.var_to_term,
                                &self.quant.numarg_proxies,
                                &self.arith_enc.interface_const_pins,
                                zero_term,
                                &self.ite.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                self.config.knobs,
                                &mut self.statistics,
                                self.budget.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.bv_route.has_bv_arith_ops,
                                self.arrays.has_array_ops,
                                Some(&self.atoms.encoded_terms),
                                self.budget.check_deadline,
                                self.asserted.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.distinct.has_injective_distinct,
                                &self.distinct.injective_distinct_specs,
                                self.sets.has_set_or_bag_terms,
                            );
                            continue;
                        }
                        // A real theory conflict was dropped at the conflict
                        // limit; never fabricate Sat over a suppressed conflict.
                        self.outcome.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // FP fold fall-through (see the FP honesty gate in
                    // `check_core`): the search ran with fp atoms as free
                    // Booleans, so its `Sat` is only a candidate.  Accept it
                    // exclusively through a verified concrete model – the
                    // same bit-exact witness the early path uses – and keep
                    // the honest `Unknown` otherwise.  Runs before the
                    // refinement loops so every round's `Sat` is gated.
                    if self.fp.fp_fold_verify
                        && (!self.goal().try_fp_model_sat(manager)
                            || self.downgrade_if_injective_model_dishonest(manager))
                    {
                        self.outcome.model = None;
                        self.outcome.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // Complete late set-membership congruence, then perform
                    // lazy array-axiom instantiation: the syntactic array
                    // pre-checks and EUF congruence do not implement a
                    // complete array decision procedure, so a candidate `Sat`
                    // may violate read-over-write / extensionality.  Watch the
                    // array terms in this candidate model and assert every
                    // axiom instance it does not already satisfy as a lemma,
                    // then re-solve.  Only genuine array models survive.
                    let dt_refined = match self.refine_datatype_classes(manager) {
                        Ok(refined) => refined,
                        Err(()) => {
                            self.outcome.model = None;
                            self.outcome.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                    };
                    let set_refined = match if dt_refined {
                        Ok(false)
                    } else {
                        self.refine_set_membership(manager)
                    } {
                        Ok(refined) => refined,
                        Err(()) => {
                            self.outcome.model = None;
                            self.outcome.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                    };
                    // A set lemma may backtrack the candidate. Read array
                    // model facts only on a round where that did not happen.
                    let array_refined = !dt_refined
                        && !set_refined
                        && self.arrays.has_array_ops
                        && self.instantiate_array_axioms(manager);
                    if array_refined {
                        self.statistics.array_refinement_rounds =
                            self.statistics.array_refinement_rounds.saturating_add(1);
                    }
                    // Distinct-semantics guard clauses: for a live
                    // injective-`distinct` spec, every encoded
                    // `(= t_i t_j)` atom between two of its arguments is
                    // falsified by `¬result ∨ ¬(t_i = t_j)` – a VALID
                    // clause (distinct true ⟹ pairwise distinct).  With
                    // the asserted top-level distinct, `result` is a
                    // level-0 unit, so ordinary unit propagation falsifies
                    // every existing guard atom at the START of the next
                    // descent – exactly the atoms the conflict census
                    // found CDCL learning one conflict at a time (the RoW
                    // guard equalities `eq(v,v)`: 23 k of 58 k classified
                    // theory lemmas on memory-alias-s0-large; see
                    // agent/memory/studies/2026-09-07-memory-alias-arrangement-gap.md).
                    // Bounded by the atoms that already exist (created by
                    // the refinement's asserted instances), never C(n,2);
                    // both operand orders probed (hash-consing interns
                    // them distinctly).
                    if self.distinct.has_injective_distinct {
                        for &(result, ref args) in &self.distinct.injective_distinct_specs {
                            let Some(&rv) = self.atoms.term_to_var.get(&result) else {
                                continue;
                            };
                            let not_result = Lit::neg(rv);
                            for wi in 0..args.len() {
                                for wj in (wi + 1)..args.len() {
                                    for (a, b) in [(args[wi], args[wj]), (args[wj], args[wi])] {
                                        let Some(eq) = manager.find_interned(
                                            &TermKind::Eq(a, b),
                                            manager.sorts.bool_sort,
                                        ) else {
                                            continue;
                                        };
                                        let Some(&ev) = self.atoms.term_to_var.get(&eq) else {
                                            continue;
                                        };
                                        if self.distinct.distinct_guard_clauses.insert(eq) {
                                            self.scopes.trail.push(
                                                TrailOp::DistinctGuardClauseAdded { term: eq },
                                            );
                                            let _ = self.sat.add_clause([not_result, Lit::neg(ev)]);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // The refinement loop reported "no instance the
                    // candidate model violates" (or there are no array
                    // operations at all): the element-wise agreement the
                    // Context-level array honesty gate asks for has been
                    // checked axiom by axiom.  Only the budget-exhausted
                    // exit keeps this `false` (see the field's doc).
                    self.arrays.array_axioms_saturated = !dt_refined
                        && !array_refined
                        && !set_refined
                        && !self.arrays.array_witness_budget_exhausted;
                    if !array_refined && self.arrays.array_witness_budget_exhausted {
                        self.outcome.model = None;
                        self.outcome.unsat_core = None;
                        return SolverResult::Unknown;
                    }
                    if dt_refined || array_refined || set_refined {
                        theory_refinement_rounds += 1;
                        if theory_refinement_rounds >= max_theory_refinement_rounds {
                            // Could not saturate set/array axioms within the
                            // round budget: do not fabricate a verdict.
                            //
                            // The model goes with it (upstream #40): since
                            // the refutation gate moved *below* this path,
                            // the candidate on the table here may be one
                            // the gate would have rejected, and a rejected
                            // model must not stay readable behind an
                            // `Unknown`.
                            self.outcome.model = None;
                            self.outcome.unsat_core = None;
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        // A read-over-write lemma is an `ite` over the two
                        // array values; at Int/Real sort that `ite` is a new
                        // opaque arithmetic atom, so define it before the
                        // re-solve or the lemma carries no numeric meaning.
                        self.instantiate_arith_axioms(manager);
                        // Array witnesses can return datatypes. Install their
                        // constructor constraints before accepting another model.
                        self.instantiate_dt_axioms(manager);
                        // Re-solve with the freshly asserted theory lemmas from
                        // a clean state.  `add_clause` backtracked the SAT core
                        // to root for the unit lemmas, but the incremental
                        // theory solvers still hold the facts committed by the
                        // just-refuted candidate model (e.g. a stale
                        // `select = 6`) – including any left in scopes this
                        // round's search never unwound.
                        self.rebase_theory_state();
                        // After backtracking to root and resetting the
                        // theory solvers: the SAT-variable <-> term tables
                        // and the Tseitin memo are *not* reset here, so
                        // they must still describe the same variables the
                        // replayed search will re-derive.
                        self.debug_check_invariants("check_core: after array-lemma backtrack");
                        // Re-solve with the freshly asserted array lemmas.
                        let zero_term = manager.mk_int(0);
                        theory_manager = TheoryManager::new(
                            manager,
                            &mut self.euf,
                            &mut self.arith,
                            &mut self.bv,
                            &mut self.diff,
                            &mut self.registered_theories,
                            &mut self.arrays.array_theory,
                            &self.bv_route.bv_terms,
                            &self.atoms.var_to_constraint,
                            &self.atoms.var_to_parsed_arith,
                            &self.atoms.aprop_reason_to_var,
                            &self.atoms.term_to_var,
                            &self.atoms.var_to_term,
                            &self.quant.numarg_proxies,
                            &self.arith_enc.interface_const_pins,
                            zero_term,
                            &self.ite.ite_result_terms,
                            &mut self.derived_reasons,
                            self.config.theory_mode,
                            self.config.knobs,
                            &mut self.statistics,
                            self.budget.check_theory_conflict_ceiling,
                            self.config.max_decisions,
                            self.config.max_bv_embedded_checks,
                            self.bv_route.has_bv_arith_ops,
                            self.arrays.has_array_ops,
                            Some(&self.atoms.encoded_terms),
                            self.budget.check_deadline,
                            self.asserted.logic.as_deref(),
                            pure_dl,
                            sparse_dl,
                            self.distinct.has_injective_distinct,
                            &self.distinct.injective_distinct_specs,
                            self.sets.has_set_or_bag_terms,
                        );
                        continue;
                    }
                    // Non-convex arrangement refinement: the tentative
                    // arrangement round in the last `model_based_combination`
                    // refuted pair(s) the search never got to decide (no
                    // `(= x y)` atom existed).  Internalize those atoms and
                    // re-solve so CDCL decides the arrangement; a true
                    // polarity merges into EUF (congruence fires or the
                    // context refutes it), a false polarity prunes it.
                    // Ground arrangements are required even when the goal
                    // also contains quantifiers. Exhaustion is Unknown.
                    if !arrangement_pairs.is_empty() {
                        if !self.refine_arrangement_splits(manager, arrangement_pairs) {
                            self.outcome.model = None;
                            self.outcome.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                        self.rebase_theory_state();
                        let zero_term = manager.mk_int(0);
                        theory_manager = TheoryManager::new(
                            manager,
                            &mut self.euf,
                            &mut self.arith,
                            &mut self.bv,
                            &mut self.diff,
                            &mut self.registered_theories,
                            &mut self.arrays.array_theory,
                            &self.bv_route.bv_terms,
                            &self.atoms.var_to_constraint,
                            &self.atoms.var_to_parsed_arith,
                            &self.atoms.aprop_reason_to_var,
                            &self.atoms.term_to_var,
                            &self.atoms.var_to_term,
                            &self.quant.numarg_proxies,
                            &self.arith_enc.interface_const_pins,
                            zero_term,
                            &self.ite.ite_result_terms,
                            &mut self.derived_reasons,
                            self.config.theory_mode,
                            self.config.knobs,
                            &mut self.statistics,
                            self.budget.check_theory_conflict_ceiling,
                            self.config.max_decisions,
                            self.config.max_bv_embedded_checks,
                            self.bv_route.has_bv_arith_ops,
                            self.arrays.has_array_ops,
                            Some(&self.atoms.encoded_terms),
                            self.budget.check_deadline,
                            self.asserted.logic.as_deref(),
                            pure_dl,
                            sparse_dl,
                            self.distinct.has_injective_distinct,
                            &self.distinct.injective_distinct_specs,
                            self.sets.has_set_or_bag_terms,
                        );
                        continue;
                    }

                    // If no quantifiers, we're done
                    if !self.quant.has_quantifiers {
                        // Unified BV generation (Option A stage 1, `bv_unified`):
                        // adopt the main core's model for BV value reads, then
                        // refuse a `Sat` while late-minted BV atoms still lack
                        // their circuits – their semantics are enforced by
                        // *nothing* in this round.  Building the missing links
                        // adds base-scope clauses, so the next search round
                        // enforces them; a bounded round budget keeps a
                        // pathological minting source from looping forever
                        // (budget out ⇒ honest `Unknown`).
                        if self.bv_route.bv_unified {
                            self.bv.adopt_model_snapshot(self.sat.model());
                            if self.bv.has_pending_unlinked() {
                                if bv_pending_rounds >= 8 {
                                    self.outcome.model = None;
                                    self.outcome.unsat_core = None;
                                    {
                                        return SolverResult::Unknown;
                                    }
                                }
                                bv_pending_rounds += 1;
                                let linked = self.link_pending_bv_atoms(manager);
                                if linked > 0 {
                                    self.sat.backtrack_to_root();
                                    self.euf.reset();
                                    self.arith.reset();
                                    self.reset_bv_theory_for_round();
                                    self.diff.reset();
                                    let zero_term = manager.mk_int(0);
                                    theory_manager = TheoryManager::new(
                                        manager,
                                        &mut self.euf,
                                        &mut self.arith,
                                        &mut self.bv,
                                        &mut self.diff,
                                        &mut self.registered_theories,
                                        &mut self.arrays.array_theory,
                                        &self.bv_route.bv_terms,
                                        &self.atoms.var_to_constraint,
                                        &self.atoms.var_to_parsed_arith,
                                        &self.atoms.aprop_reason_to_var,
                                        &self.atoms.term_to_var,
                                        &self.atoms.var_to_term,
                                        &self.quant.numarg_proxies,
                                        &self.arith_enc.interface_const_pins,
                                        zero_term,
                                        &self.ite.ite_result_terms,
                                        &mut self.derived_reasons,
                                        self.config.theory_mode,
                                        self.config.knobs,
                                        &mut self.statistics,
                                        self.budget.check_theory_conflict_ceiling,
                                        self.config.max_decisions,
                                        self.config.max_bv_embedded_checks,
                                        self.bv_route.has_bv_arith_ops,
                                        self.arrays.has_array_ops,
                                        Some(&self.atoms.encoded_terms),
                                        self.budget.check_deadline,
                                        self.asserted.logic.as_deref(),
                                        pure_dl,
                                        sparse_dl,
                                        self.distinct.has_injective_distinct,
                                        &self.distinct.injective_distinct_specs,
                                        self.sets.has_set_or_bag_terms,
                                    );
                                    continue;
                                }
                                // Nothing was linkable: every pending atom is a
                                // shape `encode_bool_node` cannot define – the
                                // same shapes the lazy path's bit-blasters
                                // refuse, so today's architecture enforced
                                // them no more than we do.  Fall through.
                            }
                            #[cfg(debug_assertions)]
                            self.debug_verify_unified_circuits(manager);
                        }
                        self.build_model(manager);
                        if !self.bv_route.deferred_eliminations.is_empty()
                            && let Some(model) = self.outcome.model.as_mut()
                        {
                            // Rewritten-only search: eliminated variables
                            // hold defaults until replayed from their
                            // definitions (without this, the refutes gate
                            // below compares an unreconstructed model
                            // against the original assertions and blocks
                            // into `Unknown` – the first deferred `sat`).
                            let elims = core::mem::take(&mut self.bv_route.deferred_eliminations);
                            // `build_model` completed the eliminated
                            // variables with sort defaults (they carry no
                            // circuits in the rewritten-only core); clear
                            // those before the replay, whose
                            // skip-if-assigned would otherwise keep them.
                            for (var, _) in &elims {
                                model.remove(*var);
                            }
                            Self::bv_reconstruct_eliminations(
                                model,
                                &elims,
                                manager,
                                self.config.knobs,
                            );
                            self.bv_route.deferred_eliminations = elims;
                        }
                        #[cfg(test)]
                        self.outcome
                            .repair_paths_saw_model
                            .push(self.outcome.model.is_some());
                        // ORDER (upstream #40): the repair paths below run
                        // *before* the `model_refutes_assertions` gate, which
                        // used to sit right here and bail out.
                        //
                        // Both repairs exist precisely to fix a candidate
                        // model that does not hold up – the case-split lemmas
                        // force the search to branch on a value the LP was
                        // free to collide, the array lemmas retract a
                        // `select` the candidate got wrong – so bailing out
                        // first made them unreachable for the very models
                        // they were written for.  Every gate they sit behind
                        // is unchanged; only the order is.
                        //
                        // `self.outcome.model` therefore stays *set* through both:
                        // `instantiate_array_axioms` reads it to decide which
                        // axiom instances the candidate already satisfies, and
                        // a `None` there is read as "nothing is satisfied",
                        // degenerating the round into eager instantiation of
                        // every candidate instance.  Clearing moved to the
                        // final `Unknown` exit below.
                        // Non-convex LIA refinement: an integer UF argument
                        // pinned to a small finite domain by arithmetic bounds is
                        // invisible to Nelson–Oppen equality sharing (the
                        // disjunction is never entailed case-by-case), so the
                        // CDCL core has no atom to branch on its value and a
                        // genuine `unsat` is wrongly reported `sat`.  Emit an
                        // explicit `(or (= t lo) … (= t hi))` lemma for each
                        // such term and re-solve.  See
                        // [`Solver::refine_int_case_split`].  Gated on the
                        // first solve being fast: the refinement re-solves the
                        // whole problem from scratch, so on a slow (hard)
                        // instance we skip it rather than blow the time budget.
                        // Co-located split refinement – the separation
                        // mechanism for the injective-map `distinct`
                        // encoding.  The last search round's final checks
                        // found interface pairs the e-graph holds apart that
                        // the arithmetic tableau co-locates: the candidate
                        // model is not yet honest, so before anything is
                        // declared `Sat`, give CDCL the arrangement lemmas it
                        // lacks.  One *valid trichotomy clause* per pair
                        // (`(= x y) ∨ x < y ∨ x > y`) is emitted – crucially
                        // including the strict disjuncts, which is what the
                        // bare `(= x y)` internalization of the DL-family
                        // channel below never added for these pairs: without
                        // it, a decided-false equality left arithmetic
                        // unaware of the disequality, the tableau re-co-located
                        // the pair in every later candidate, and the loop
                        // stalled into a sound `Unknown` (measured at n = 40
                        // free variables; the root cause is recorded in
                        // agent/memory/studies/2026-09-distinct-theory-owned-sorts.md).
                        // With the clause, CDCL commits each arrangement
                        // monotonically: `=` true merges into EUF (congruence
                        // refutes or accepts), `=` false forces a strict
                        // disjunct and the tableau separates – permanently,
                        // because the clause persists across rounds.
                        if !colocated_split_pairs.is_empty()
                            && self.refine_colocated_splits(manager, colocated_split_pairs)
                        {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.arrays.array_theory,
                                &self.bv_route.bv_terms,
                                &self.atoms.var_to_constraint,
                                &self.atoms.var_to_parsed_arith,
                                &self.atoms.aprop_reason_to_var,
                                &self.atoms.term_to_var,
                                &self.atoms.var_to_term,
                                &self.quant.numarg_proxies,
                                &self.arith_enc.interface_const_pins,
                                zero_term,
                                &self.ite.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                self.config.knobs,
                                &mut self.statistics,
                                self.budget.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.bv_route.has_bv_arith_ops,
                                self.arrays.has_array_ops,
                                Some(&self.atoms.encoded_terms),
                                self.budget.check_deadline,
                                self.asserted.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.distinct.has_injective_distinct,
                                &self.distinct.injective_distinct_specs,
                                self.sets.has_set_or_bag_terms,
                            );
                            continue;
                        }

                        if self.refine_int_case_split(manager) {
                            // Re-solve with the freshly asserted case-split
                            // lemmas from a clean state.  `add_clause` left the
                            // SAT core at the candidate model's trail; the
                            // incremental theory solvers still hold that
                            // model's facts, which cannot be surgically undone
                            // (only level-scoped pops), so we drop the trail to
                            // root and reset the three theory solvers.  The fresh
                            // `TheoryManager` then re-drives them from scratch.
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.arrays.array_theory,
                                &self.bv_route.bv_terms,
                                &self.atoms.var_to_constraint,
                                &self.atoms.var_to_parsed_arith,
                                &self.atoms.aprop_reason_to_var,
                                &self.atoms.term_to_var,
                                &self.atoms.var_to_term,
                                &self.quant.numarg_proxies,
                                &self.arith_enc.interface_const_pins,
                                zero_term,
                                &self.ite.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                self.config.knobs,
                                &mut self.statistics,
                                self.budget.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.bv_route.has_bv_arith_ops,
                                self.arrays.has_array_ops,
                                Some(&self.atoms.encoded_terms),
                                self.budget.check_deadline,
                                self.asserted.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.distinct.has_injective_distinct,
                                &self.distinct.injective_distinct_specs,
                                self.sets.has_set_or_bag_terms,
                            );
                            continue;
                        }
                        // Care-graph equality atoms are now pre-encoded up front
                        // (see `pre_encode_care_graph_atoms`) so CDCL branches on
                        // the shared-term arrangement during the single search;
                        // no post-Sat restart is needed here.
                        // Final congruence honesty gate – the
                        // trajectory-independent closure of the non-convex
                        // Nelson-Oppen gap.  The arrangement round's coverage
                        // (caps, pair enumeration, model grouping) is a
                        // property of the trajectory that reached this
                        // candidate: a clause-DB perturbation can steer the
                        // search onto a candidate the round's coverage misses
                        // and reopen a false-SAT the round had closed (pete
                        // cxs-bp under trie-vivify).  This check fires on the
                        // gap itself: a model where one function's arguments
                        // map to equal values but results differ cannot be
                        // extended to a real interpretation, so the honest
                        // verdict is `Unknown` – placed AFTER the refinement
                        // chain (int case split, arrangement splits, array
                        // axioms) so the productive lemma paths get every
                        // candidate first; a pre-placement starved them and
                        // exploded wisas (256 blocking rounds without
                        // learning).
                        // Soundness gate: never return `Sat` for a model
                        // that provably violates an assertion (see
                        // `model_refutes_assertions`).  This backstops the SAT
                        // core: if it commits an inconsistent trail and
                        // reports a full assignment that falsifies a Boolean
                        // clause the theory layer cannot observe, we answer
                        // `Unknown` instead of a wrong `Sat`.
                        //
                        // Recomputed here, at the point of use, rather than
                        // hoisted above the repairs: neither repair mutates
                        // `self.outcome.model`, but computing it where it is consumed
                        // is what makes "recompute after every re-solve" fall
                        // out of the loop structure instead of being a rule
                        // to remember.
                        let refutation = self.model_refutation_kind(manager);
                        if refutation != model_eval::ModelRefutation::No {
                            // Bounded blocking (upstream #40): this one
                            // assignment did not hold up, which says nothing
                            // about the *next* one.  Exclude it and re-solve
                            // rather than concede on the first unlucky
                            // candidate.  See `model_blocking` for why the
                            // resulting clause is a search restriction rather
                            // than a lemma, and for the `Unsat` downgrade that
                            // pays for it.  (This fork removed the wall-clock
                            // refinement ceiling on principle, so the round
                            // budget is the only bound.)
                            if refutation == model_eval::ModelRefutation::Unrepresentable {
                                self.outcome.model_blocks_nongenuine =
                                    self.outcome.model_blocks_nongenuine.saturating_add(1);
                            }
                            if self.block_refuted_model_and_rebase() {
                                let zero_term = manager.mk_int(0);
                                theory_manager = TheoryManager::new(
                                    manager,
                                    &mut self.euf,
                                    &mut self.arith,
                                    &mut self.bv,
                                    &mut self.diff,
                                    &mut self.registered_theories,
                                    &mut self.arrays.array_theory,
                                    &self.bv_route.bv_terms,
                                    &self.atoms.var_to_constraint,
                                    &self.atoms.var_to_parsed_arith,
                                    &self.atoms.aprop_reason_to_var,
                                    &self.atoms.term_to_var,
                                    &self.atoms.var_to_term,
                                    &self.quant.numarg_proxies,
                                    &self.arith_enc.interface_const_pins,
                                    zero_term,
                                    &self.ite.ite_result_terms,
                                    &mut self.derived_reasons,
                                    self.config.theory_mode,
                                    self.config.knobs,
                                    &mut self.statistics,
                                    self.budget.check_theory_conflict_ceiling,
                                    self.config.max_decisions,
                                    self.config.max_bv_embedded_checks,
                                    self.bv_route.has_bv_arith_ops,
                                    self.arrays.has_array_ops,
                                    Some(&self.atoms.encoded_terms),
                                    self.budget.check_deadline,
                                    self.asserted.logic.as_deref(),
                                    pure_dl,
                                    sparse_dl,
                                    self.distinct.has_injective_distinct,
                                    &self.distinct.injective_distinct_specs,
                                    self.sets.has_set_or_bag_terms,
                                );
                                continue;
                            }
                            // Nothing left to try: the budget is spent, the
                            // feature is off, or the assignment projects onto
                            // no mapped variable.  This is the exit that owns
                            // clearing the model (see the ORDER note above).
                            self.outcome.model = None;
                            self.outcome.unsat_core = None;
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        // Lazy congruence-gap repair – runs ONLY on a
                        // candidate the refutation gate already ACCEPTED
                        // (model_refutes passed): on goals the blocking path
                        // decides productively (`wisas/xs_8_13`), firing
                        // earlier hijacked that trajectory into a timeout;
                        // on goals where nothing committed is violated but
                        // two same-function applications carry equal-valued
                        // arguments and divergent results
                        // (`wisas/xs_22_42`), the gap is the only witness
                        // and the argument-pair care-split plus its
                        // trichotomy force the decision.
                        if self.repair_congruence_gap(manager) {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            self.rebase_theory_state();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.arrays.array_theory,
                                &self.bv_route.bv_terms,
                                &self.atoms.var_to_constraint,
                                &self.atoms.var_to_parsed_arith,
                                &self.atoms.aprop_reason_to_var,
                                &self.atoms.term_to_var,
                                &self.atoms.var_to_term,
                                &self.quant.numarg_proxies,
                                &self.arith_enc.interface_const_pins,
                                zero_term,
                                &self.ite.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                self.config.knobs,
                                &mut self.statistics,
                                self.budget.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.bv_route.has_bv_arith_ops,
                                self.arrays.has_array_ops,
                                Some(&self.atoms.encoded_terms),
                                self.budget.check_deadline,
                                self.asserted.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.distinct.has_injective_distinct,
                                &self.distinct.injective_distinct_specs,
                                self.sets.has_set_or_bag_terms,
                            );
                            continue;
                        }

                        // Injective-distinct honesty driver (QF exit): the
                        // candidate model's own collisions are proposal
                        // material too – the final-check path can miss pairs
                        // whose final checks never re-ran after the last
                        // clauses landed.  With budget left, split them and
                        // re-solve; without it, answer `Unknown` – never
                        // print a colliding model as `Sat`.
                        // model's own collisions are proposal material too –
                        // the final-check path can miss pairs whose final checks
                        // never re-ran after the last clauses landed.  With
                        // budget left, split them and re-solve; without it, the
                        // honesty gate below answers `Unknown`.
                        {
                            let collisions = self.injective_distinct_collisions(manager);
                            if !collisions.is_empty() {
                                self.outcome.model = None;
                                if self.refine_colocated_splits(manager, collisions) {
                                    self.sat.backtrack_to_root();
                                    self.euf.reset();
                                    self.arith.reset();
                                    self.reset_bv_theory_for_round();
                                    self.diff.reset();
                                    let zero_term = manager.mk_int(0);
                                    theory_manager = TheoryManager::new(
                                        manager,
                                        &mut self.euf,
                                        &mut self.arith,
                                        &mut self.bv,
                                        &mut self.diff,
                                        &mut self.registered_theories,
                                        &mut self.arrays.array_theory,
                                        &self.bv_route.bv_terms,
                                        &self.atoms.var_to_constraint,
                                        &self.atoms.var_to_parsed_arith,
                                        &self.atoms.aprop_reason_to_var,
                                        &self.atoms.term_to_var,
                                        &self.atoms.var_to_term,
                                        &self.quant.numarg_proxies,
                                        &self.arith_enc.interface_const_pins,
                                        zero_term,
                                        &self.ite.ite_result_terms,
                                        &mut self.derived_reasons,
                                        self.config.theory_mode,
                                        self.config.knobs,
                                        &mut self.statistics,
                                        self.budget.check_theory_conflict_ceiling,
                                        self.config.max_decisions,
                                        self.config.max_bv_embedded_checks,
                                        self.bv_route.has_bv_arith_ops,
                                        self.arrays.has_array_ops,
                                        Some(&self.atoms.encoded_terms),
                                        self.budget.check_deadline,
                                        self.asserted.logic.as_deref(),
                                        pure_dl,
                                        sparse_dl,
                                        self.distinct.has_injective_distinct,
                                        &self.distinct.injective_distinct_specs,
                                        self.sets.has_set_or_bag_terms,
                                    );
                                    continue;
                                }
                                self.outcome.certification_failure = Some(
                                "injective-distinct model collision: separation rounds exhausted"
                                    .into(),
                            );
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                        }
                        self.outcome.unsat_core = None;
                        self.debug_check_invariants("check_core: before returning sat");
                        return SolverResult::Sat;
                    }

                    // Build partial model for MBQI
                    self.build_model(manager);
                    // Lazy ite-congruence repair: the final model may
                    // collide two ite abstractions' triples while keeping
                    // their result values apart (the UCLID-pred wrong-model
                    // shape).  The repair asserts the tautological
                    // congruence lemma for exactly those pairs; when it
                    // fires the candidate is not final - re-solve.

                    // Certified `sat`: for the fragments `mbqi::model_certify`
                    // covers, a *total* interpretation of every symbol can be
                    // constructed from this candidate model and checked
                    // against every assertion – quantified ones included, over
                    // their whole infinite domain.  When that check passes we
                    // hold a model in the ordinary semantic sense, so `sat`
                    // follows outright and MBQI has nothing left to add.  When
                    // it does not, nothing changes: the certifier declines and
                    // the instantiation loop below runs exactly as before.
                    if self.certify_quantified_sat(manager)
                        && !self.downgrade_if_injective_model_dishonest(manager)
                    {
                        self.outcome.unsat_core = None;
                        self.debug_check_invariants(
                            "check_core: before returning sat (certified model)",
                        );
                        return SolverResult::Sat;
                    }

                    // Run MBQI to check quantified formulas
                    let model_assignments = self
                        .outcome
                        .model
                        .as_ref()
                        .map(|m| m.assignments().clone())
                        .unwrap_or_default();

                    // Refresh boundary-quantifier activity: a guard the SAT
                    // core committed FALSE makes the quantifier vacuously
                    // satisfied in this candidate model, so the round skips
                    // its counterexample search (its guarded instances are
                    // inert under `!q` anyway).
                    {
                        let mut inactive: FxHashSet<TermId> = FxHashSet::default();
                        for idx in 0..self.mbqi.num_quantifiers() {
                            if let Some(q) = self.mbqi.quantifier_at(idx)
                                && let Some(g) = q.guard
                            {
                                // The guard literal is committed FALSE when
                                // the variable's value contradicts the
                                // literal's sign.
                                let var_value = self.sat.model_value(g.var());
                                let lit_true = if g.is_pos() {
                                    var_value == nixie_sat::LBool::True
                                } else {
                                    var_value == nixie_sat::LBool::False
                                };
                                if !lit_true {
                                    inactive.insert(q.term);
                                }
                            }
                        }
                        self.mbqi.sync_guard_commitments(&inactive);
                    }

                    let mbqi_result = self.mbqi.check_with_model(&model_assignments, manager);
                    // A/B work unit (the rbt-class MBQI phase is otherwise
                    // unreachable at fixed conflict/decision budgets –
                    // scan #2's measurement dead-end): an explicitly armed
                    // round limit ends the solve with an honest Unknown the
                    // moment MBQI reports it exhausted.  The default
                    // `max_rounds` cap (unset flag) keeps the historical
                    // soft semantics – MBQI goes inert, search continues.
                    if matches!(mbqi_result, MBQIResult::Unknown)
                        && self.mbqi.hard_stop_when_exhausted()
                        && self.mbqi.round_limit_reached()
                    {
                        if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                            tracing::debug!(target: "nixie_solver::mbqi",
                                "[mbqi-limit] stop: rounds={} max_hard={}",
                                self.mbqi.rounds_consumed(),
                                self.mbqi.hard_stop_when_exhausted()
                            );
                        }
                        return SolverResult::Unknown;
                    }
                    // Constructor/hint tables own these quantifiers'
                    // defining role this round: suspend their E-matching
                    // (a trigger match at a compound term mints the next
                    // compound level – the chase the tables exist to
                    // kill – while the table plus its semantic-domain
                    // pins already cover every relevant tuple).
                    for &q in self.mbqi.active_table_quantifiers() {
                        self.ematch_engine.suspend_quantifier(q);
                    }
                    // Model-repair blocking clauses (Z3's
                    // `add_blocking_clause` analogue): each clause excludes
                    // one value arrangement that demonstrably fails a
                    // quantifier – the duplicate falsifier's supporting
                    // commitments, which the evaluation consumed through
                    // ground-model pins only (see
                    // `MinedFalsifier::fully_pinned`).  Emitting the clause
                    // here forces the next candidate model to differ in at
                    // least one commitment: either produce the witness a
                    // committed-false dodge claims, or flip the commitment.
                    //
                    // Soundness: the falsification is a function of the
                    // recorded commitments alone, so any model agreeing
                    // with all of them also fails the (asserted) quantifier
                    // – the clause excludes only non-solutions.  A
                    // commitment whose atom the ground solver never
                    // internalized drops the *whole* clause (skipping it
                    // instead would strengthen the clause into a claim the
                    // commitments never made).
                    for commitments in self.mbqi.take_model_repair_clauses() {
                        let mut lits: Vec<Lit> = Vec::with_capacity(commitments.len());
                        let mut complete = true;
                        for (atom, value) in commitments {
                            let Some(&var) = self.atoms.term_to_var.get(&atom) else {
                                complete = false;
                                break;
                            };
                            // Block `atom = value`: contribute the literal
                            // that disagrees with the committed value.
                            let value_true = manager
                                .get(value)
                                .is_some_and(|t| matches!(t.kind, TermKind::True));
                            let lit = if value_true {
                                Lit::neg(var)
                            } else {
                                Lit::pos(var)
                            };
                            lits.push(lit);
                        }
                        if complete && !lits.is_empty() {
                            self.sat.add_clause(lits);
                        }
                    }
                    if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                        let tag = self.debug_tag.unwrap_or("");
                        let desc = match &mbqi_result {
                            MBQIResult::NoQuantifiers => "NoQuantifiers".to_string(),
                            MBQIResult::Satisfied => "Satisfied".to_string(),
                            MBQIResult::NewInstantiations(v) => {
                                let mut reasons = String::new();
                                if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG)
                                {
                                    let mut counts: FxHashMap<&str, usize> = FxHashMap::default();
                                    for inst in v {
                                        *counts
                                            .entry(match inst.reason {
                                                InstantiationReason::ModelBased => "model",
                                                InstantiationReason::EMatching => "ematch",
                                                InstantiationReason::Conflict => "conflict",
                                                InstantiationReason::Enumerative => "enum",
                                                InstantiationReason::User => "user",
                                                InstantiationReason::Theory => "theory",
                                            })
                                            .or_default() += 1;
                                    }
                                    for (k, c) in &counts {
                                        reasons.push_str(&format!(" {k}x{c}"));
                                    }
                                }
                                format!("NewInstantiations({}){reasons}", v.len())
                            }
                            MBQIResult::Conflict { .. } => "Conflict".to_string(),
                            MBQIResult::InstantiationLimit => "InstantiationLimit".to_string(),
                            MBQIResult::Unknown => "Unknown".to_string(),
                        };
                        tracing::debug!(target: "nixie_solver::mbqi",
                            "[qround{tag}] iter={mbqi_iteration} result={desc} mc_declined={:?}",
                            self.mbqi.model_checker_last_decline()
                        );
                    }
                    match mbqi_result {
                        MBQIResult::NoQuantifiers => {
                            if self.downgrade_if_injective_model_dishonest(manager) {
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            self.outcome.unsat_core = None;
                            self.debug_check_invariants(
                                "check_core: before returning sat (no quantifiers)",
                            );
                            // Honesty gate (soundness): "no quantifiers
                            // registered" is only "no quantifiers in the
                            // goal" when nothing was left unowned.  A
                            // quantifier behind a polarity boundary is a free
                            // Boolean to the ground layer (the `not exists`
                            // false-`sat` shape), so an unowned quantifier
                            // with an empty registry must be independently
                            // certified before `sat` may be printed.
                            if self.quant.unowned_quantifier_seen
                                && !self.certify_quantified_sat(manager)
                            {
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            return SolverResult::Sat;
                        }
                        MBQIResult::Satisfied => {
                            // All quantifiers satisfied by the current model.
                            if self.downgrade_if_injective_model_dishonest(manager) {
                                if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG)
                                {
                                    tracing::debug!(target: "nixie_solver::mbqi",
                                        "[qround] Satisfied downgraded: injective-dishonest"
                                    );
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            self.outcome.unsat_core = None;
                            self.debug_check_invariants(
                                "check_core: before returning sat (mbqi fixpoint)",
                            );
                            // Honesty gate (soundness): `Satisfied` certifies
                            // the *registered* quantifiers only.  A quantifier
                            // behind a polarity boundary is a free Boolean and
                            // was never checked, so the whole assertion set
                            // must be certified against the candidate model
                            // before `sat` may be printed (funcprobs/U48
                            // false-`sat`: `f(x)=0` satisfied, `not (forall
                            // ...)` forgotten).
                            if self.quant.unowned_quantifier_seen
                                && !self.certify_quantified_sat(manager)
                            {
                                if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG)
                                {
                                    tracing::debug!(target: "nixie_solver::mbqi",
                                        "[qround] Satisfied downgraded: unowned quantifier uncertified"
                                    );
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            return SolverResult::Sat;
                        }
                        MBQIResult::InstantiationLimit => {
                            // Too many instantiations - return unknown
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        MBQIResult::Conflict {
                            quantifier: _,
                            reason,
                        } => {
                            // Turn the reason into a blocking clause – but only
                            // if *every* reason term names a literal.  Skipping
                            // the ones that do not would not weaken the clause,
                            // it would strengthen it into a claim the reason
                            // never made: that the surviving literals alone are
                            // contradictory.  When the reason cannot be
                            // expressed we add nothing and let the bounded MBQI
                            // loop run out, which costs a round rather than
                            // correctness.
                            let lits: Option<Vec<Lit>> = reason
                                .iter()
                                .map(|&t| self.atoms.term_to_var.get(&t).map(|&v| Lit::neg(v)))
                                .collect();
                            if let Some(lits) = lits
                                && !lits.is_empty()
                            {
                                self.sat.add_clause(lits);
                            }
                            // Continue loop
                        }
                        MBQIResult::NewInstantiations(instantiations) => {
                            // Collect ground sub-terms (especially Skolem
                            // applications) from instantiation results so they
                            // become MBQI candidates in subsequent rounds.
                            for inst in &instantiations {
                                self.collect_ground_candidates_from_term(inst.result, manager);
                            }

                            // Collect domain/disequality info for pigeonhole
                            let mut ph_domains: FxHashMap<TermId, (i64, i64)> =
                                FxHashMap::default();
                            let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();

                            // Add instantiation lemmas
                            for mut inst in instantiations {
                                inst.result = self.prepare_ground_instance(
                                    inst.result,
                                    self.mbqi.guard_of(inst.quantifier).is_some(),
                                    manager,
                                );
                                // Scan for pigeonhole patterns (recurses into Implies)
                                if self.mbqi.guard_of(inst.quantifier).is_none() {
                                    self.scan_for_pigeonhole(
                                        inst.result,
                                        manager,
                                        &mut ph_domains,
                                        &mut ph_diseqs,
                                    );
                                }
                                self.register_ground_instance_root(inst.result, manager);
                                let lit = self.encode(inst.result, manager);
                                // A *boundary* quantifier's instance is only
                                // valid under its own meaning: `q -> body[t]`
                                // for `q = forall x. body`.  Emit the guarded
                                // clause; spine-registered quantifiers have
                                // no guard and keep the unit clause.
                                let clause: Vec<Lit> = match self.mbqi.guard_of(inst.quantifier) {
                                    Some(g) => vec![g.negate(), lit],
                                    None => vec![lit],
                                };
                                let ok = self.sat.add_clause(clause);
                                let _ = ok;
                                self.add_arith_diseq_split(inst.result, manager);
                                self.add_arith_eq_trichotomy(inst.result, manager);
                                if self.mbqi.guard_of(inst.quantifier).is_none() {
                                    self.add_int_domain_clauses(inst.result, manager);
                                }
                            }
                            // Instantiation results can introduce fresh
                            // div/mod terms (the symbolic linear-witness
                            // lemmas build `(R - L) div a`).  Encoding them
                            // interns the terms, but the defining axioms
                            // only land when the outer refinement loop
                            // re-runs `instantiate_arith_axioms` -- which
                            // may be after the rounds that needed them.
                            // Axiomatize now: the pass is idempotent
                            // (already-defined terms are skipped), and the
                            // div identity rows are what let the equality
                            // machinery discharge the witness lemma instead
                            // of churning branch-and-bound on it.
                            self.instantiate_arith_axioms(manager);
                            // Add pigeonhole exclusion clauses
                            if !ph_diseqs.is_empty() && !ph_domains.is_empty() {
                                self.add_pigeonhole_exclusions_from(
                                    &ph_domains,
                                    &ph_diseqs,
                                    manager,
                                );
                            }

                            // E-matching phase: find additional instantiations via trigger patterns
                            let ematch_lemmas =
                                self.ematch_engine.match_round(manager).unwrap_or_default();
                            let mut new_clauses_added = 0usize;
                            let mut ematch_unsat = false;
                            for lemma in ematch_lemmas {
                                let lemma = self.prepare_ground_instance(lemma, false, manager);
                                let lit = self.encode(lemma, manager);
                                if self.sat.add_clause([lit]) {
                                    new_clauses_added += 1;
                                } else {
                                    ematch_unsat = true;
                                    break;
                                }
                            }
                            if ematch_unsat || new_clauses_added > 0 {
                                // SAT solver will process newly added clauses on next iteration
                            }
                            // Continue loop
                        }
                        MBQIResult::Unknown => {
                            // Some evaluations produced symbolic residuals.
                            // Generate blind instantiations (simplified) once
                            // to seed the solver with ground lemmas for array
                            // theory reasoning (pigeonhole, bounds, etc.).
                            if !self.mbqi.blind_tried() {
                                self.mbqi.mark_blind_tried();
                                // Clear dedup cache so that blind instantiations with
                                // corrected substitution results are not filtered out
                                // as duplicates of earlier (broken) engine results.
                                self.mbqi.clear_dedup_cache();
                                let blind = self.mbqi.generate_blind_instantiations(manager);
                                let mut ph_domains: FxHashMap<TermId, (i64, i64)> =
                                    FxHashMap::default();
                                let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();
                                for mut inst in blind {
                                    inst.result = self.prepare_ground_instance(
                                        inst.result,
                                        self.mbqi.guard_of(inst.quantifier).is_some(),
                                        manager,
                                    );
                                    // Track domains and disequalities for pigeonhole
                                    let _ = manager.get(inst.result);
                                    if self.mbqi.guard_of(inst.quantifier).is_none() {
                                        self.scan_for_pigeonhole(
                                            inst.result,
                                            manager,
                                            &mut ph_domains,
                                            &mut ph_diseqs,
                                        );
                                    }
                                    self.register_ground_instance_root(inst.result, manager);
                                    let lit = self.encode(inst.result, manager);
                                    let clause: Vec<Lit> = match self.mbqi.guard_of(inst.quantifier)
                                    {
                                        Some(g) => vec![g.negate(), lit],
                                        None => vec![lit],
                                    };
                                    let _ = self.sat.add_clause(clause);
                                    self.add_arith_diseq_split(inst.result, manager);
                                    self.add_arith_eq_trichotomy(inst.result, manager);
                                    if self.mbqi.guard_of(inst.quantifier).is_none() {
                                        self.add_int_domain_clauses(inst.result, manager);
                                    }
                                }
                                // Add pigeonhole exclusion clauses directly
                                // from the collected domains and disequalities.
                                self.add_pigeonhole_exclusions_from(
                                    &ph_domains,
                                    &ph_diseqs,
                                    manager,
                                );
                            }
                            // After 2 Unknown rounds, try finite instantiation:
                            // for quantifiers with bounded integer guards like
                            // (i >= 0 && i <= 3), enumerate all values and add
                            // ground instances directly.
                            if mbqi_iteration == 2 {
                                let finite_insts =
                                    self.mbqi.generate_finite_domain_instantiations(manager);
                                if !finite_insts.is_empty() {
                                    let mut ph_d: FxHashMap<TermId, (i64, i64)> =
                                        FxHashMap::default();
                                    let mut ph_q: Vec<(TermId, TermId)> = Vec::new();
                                    for inst in &finite_insts {
                                        let simplified =
                                            self.mbqi.deep_simplify(inst.result, manager);
                                        let simplified = self.prepare_ground_instance(
                                            simplified,
                                            self.mbqi.guard_of(inst.quantifier).is_some(),
                                            manager,
                                        );
                                        // Skip tautologies
                                        if manager
                                            .get(simplified)
                                            .is_some_and(|t| matches!(t.kind, TermKind::True))
                                        {
                                            continue;
                                        }
                                        if self.mbqi.guard_of(inst.quantifier).is_none() {
                                            self.scan_for_pigeonhole(
                                                simplified, manager, &mut ph_d, &mut ph_q,
                                            );
                                        }
                                        self.register_ground_instance_root(simplified, manager);
                                        let lit = self.encode(simplified, manager);
                                        let clause = match self.mbqi.guard_of(inst.quantifier) {
                                            Some(g) => vec![g.negate(), lit],
                                            None => vec![lit],
                                        };
                                        let _ = self.sat.add_clause(clause);
                                        self.add_arith_diseq_split(simplified, manager);
                                        if self.mbqi.guard_of(inst.quantifier).is_none() {
                                            self.add_int_domain_clauses(simplified, manager);
                                        }
                                    }
                                    if !ph_q.is_empty() && !ph_d.is_empty() {
                                        self.add_pigeonhole_exclusions_from(&ph_d, &ph_q, manager);
                                    }
                                }
                            }
                            if unproductive_mbqi_streak >= 10 {
                                // After exhausting blind and finite domain
                                // instantiation attempts, MBQI still could not
                                // *verify* that the candidate model satisfies
                                // every quantifier (each round returned
                                // `Unknown`, i.e. symbolic residuals remained).
                                //
                                // Blindly returning Sat here would be unsound:
                                // any UNSAT quantified formula whose refutation
                                // needs an instantiation outside the enumerated
                                // candidates would be wrongly declared
                                // satisfiable.  Z3 returns `unknown` in exactly
                                // this situation.
                                //
                                // (A streak of 10 unproductive rounds, not a
                                // total: a flat total either abandoned
                                // converging goals mid-run or taxed every
                                // re-check with the full budget.)
                                //
                                // We may still soundly answer Sat in one case:
                                // when every quantifier is *trivially valid* –
                                // its body simplifies to `True` in every model
                                // (e.g. `forall x. f(x) = f(x)`).  Such
                                // quantifiers add no constraint, so the model the
                                // SAT/theory layer already found satisfies the
                                // whole formula.  Otherwise the honest answer is
                                // Unknown – never fabricate Sat for an unverified
                                // quantifier.
                                self.outcome.unsat_core = None;
                                if self.quantifiers_trivially_valid(manager) {
                                    self.build_model(manager);
                                    self.debug_check_invariants(
                                        "check_core: before returning sat (trivially valid)",
                                    );
                                    return SolverResult::Sat;
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            // Continue MBQI loop
                        }
                    }

                    // A productive round resets the bail streak.
                    // (`total_instantiations` is the monotone counter the
                    // MBQI engine maintains – using it instead of matching
                    // the moved `mbqi_result` avoids the partial-move.)
                    let produced_any = self.mbqi.stats().total_instantiations > insts_before;
                    if produced_any {
                        unproductive_mbqi_streak = 0;
                    } else {
                        unproductive_mbqi_streak += 1;
                    }
                    insts_before = self.mbqi.stats().total_instantiations;
                    mbqi_iteration += 1;
                    #[cfg(test)]
                    {
                        self.outcome.mbqi_round_clauses.push(self.sat.num_clauses());
                    }
                    if mbqi_iteration >= max_mbqi_iterations {
                        {
                            return SolverResult::Unknown;
                        }
                    }

                    // MBQI round boundary: this round encoded fresh
                    // instantiation / e-matching lemmas through `encode`, each
                    // of which may allocate SAT variables and extend the
                    // Tseitin memo.  Check before the next round consumes them.
                    // Fresh ground instances need datatype semantics before
                    // the next candidate can be accepted.
                    self.instantiate_dt_axioms(manager);
                    self.debug_check_invariants("check_core: mbqi round boundary");

                    // Seam 2 of 2: rebuild the theory solvers before the next
                    // round searches.
                    //
                    // The round that just finished ended `Sat`, so it never
                    // backtracked and left one theory scope open per decision it
                    // took, holding that branch's facts.  The lemmas encoded
                    // just above exist to *retract* that very branch, and the
                    // fresh manager below would assert their consequences on top
                    // of the facts they contradict – in scopes it cannot reach,
                    // because it numbers its own `level_stack` from zero.  That
                    // is the task-#26 false `unsat`.
                    //
                    // What the next round is entitled to survives untouched: the
                    // ground assertions and every kept instantiation / e-matching
                    // lemma live in the SAT clause database with their unit
                    // consequences committed at the root, and the replay below
                    // re-derives the theory state from exactly those.  Nothing is
                    // re-encoded, so no clause is duplicated.
                    self.rebase_theory_state();
                    // Interface repair for instantiation lemmas: a compound
                    // *linear* arithmetic term that appears only as a UF
                    // argument (the `(f3 f4 (+ f6 (- f5 f6)))` shape the
                    // e-matching/MBQI lemmas mint freely) is invisible to the
                    // arithmetic solver unless something purifies it – and
                    // `purify_numeric_uf_args` deliberately skips functions
                    // under quantifiers.  Without an arith variable, the
                    // Nelson-Oppen model-equal probe can never pair it with
                    // the equal-valued argument it collapses onto, congruence
                    // `f(.. x ..) = f(.. y ..)` never fires, and a refutable
                    // ground combination is accepted round after round (the
                    // UFLRA FFT false-loop class).  Internalize each such
                    // argument with its *definitional* row – a tautology that
                    // only names the fresh variable, constraining nothing.
                    // (Same no-UF skip as the base-scope site: with no
                    // uninterpreted functions the repair walk is provably
                    // empty.  Quantified goals mint UF-shaped lemmas only
                    // when the goal itself carries uninterpreted functions.)
                    let round_goal_has_uf = self
                        .asserted
                        .last_features
                        .get_or_insert_with(|| {
                            StaticFeatures::collect(manager, &self.asserted.assertions)
                        })
                        .has_uf();
                    if round_goal_has_uf {
                        self.intern_compound_uf_args_into_arith(manager);
                    }
                    let zero_term = manager.mk_int(0);
                    theory_manager = TheoryManager::new(
                        manager,
                        &mut self.euf,
                        &mut self.arith,
                        &mut self.bv,
                        &mut self.diff,
                        &mut self.registered_theories,
                        &mut self.arrays.array_theory,
                        &self.bv_route.bv_terms,
                        &self.atoms.var_to_constraint,
                        &self.atoms.var_to_parsed_arith,
                        &self.atoms.aprop_reason_to_var,
                        &self.atoms.term_to_var,
                        &self.atoms.var_to_term,
                        &self.quant.numarg_proxies,
                        &self.arith_enc.interface_const_pins,
                        zero_term,
                        &self.ite.ite_result_terms,
                        &mut self.derived_reasons,
                        self.config.theory_mode,
                        self.config.knobs,
                        &mut self.statistics,
                        self.budget.check_theory_conflict_ceiling,
                        self.config.max_decisions,
                        self.config.max_bv_embedded_checks,
                        self.bv_route.has_bv_arith_ops,
                        self.arrays.has_array_ops,
                        Some(&self.atoms.encoded_terms),
                        self.budget.check_deadline,
                        self.asserted.logic.as_deref(),
                        pure_dl,
                        sparse_dl,
                        self.distinct.has_injective_distinct,
                        &self.distinct.injective_distinct_specs,
                        self.sets.has_set_or_bag_terms,
                    );
                }
            }
        }
    }

    /// Check satisfiability under assumptions
    /// Assumptions are temporary constraints that don't modify the assertion stack
    ///
    /// # Why the verdict survives the internal `pop`
    ///
    /// The assumption scope is realised as `push` / `assert` / `check` / `pop`,
    /// and [`Self::pop`] discards the results of the last check (see the private
    /// `Solver::invalidate_results`).  That rule is right for a *user* `pop`,
    /// which replaces the assertion stack, and wrong here: SMT-LIB 2.6 leaves
    /// `check-sat-assuming` in `sat` / `unsat` mode, so a following
    /// `(get-value ...)` / `(get-model)` must still read this check's model.
    ///
    /// Carrying the model across is sound because the assumption scope is a
    /// strict *extension* of the assertion stack: a model of
    /// `assertions ∧ assumptions` satisfies `assertions`, which is exactly the
    /// stack that survives the `pop`.
    ///
    /// The unsat core is carried under one condition, which is a soundness
    /// condition and not merely a bounds check.  With `:produce-unsat-cores` on
    /// every assumption is itself a tracked assertion, and `build_unsat_core`
    /// lists *every* tracked assertion – so a core computed here names an
    /// assumption index whenever any assumption was in play.  Such an index is
    /// past the end of the post-`pop` `assertions` vector: it dangles, exactly
    /// the failure the rule exists to prevent, and `invariants::check_unsat_core`
    /// rejects it.  Conversely a core that survives the range check is one that
    /// named no assumption at all, which makes it a core of the surviving stack.
    /// So: keep it when every index still resolves, drop it otherwise – and
    /// `(get-unsat-core)` then answers the standard "not available" error rather
    /// than a set that is not unsatisfiable on its own.
    ///
    /// The proof is deliberately *not* carried.  A refutation of
    /// `assertions ∧ assumptions` is not a refutation of `assertions`, so
    /// letting `(get-proof)` report it would be the same error the unsat-core
    /// condition above rules out, minus the index that makes it detectable.
    pub fn check_with_assumptions(
        &mut self,
        assumptions: &[TermId],
        manager: &mut TermManager,
    ) -> SolverResult {
        // Save current state
        self.push();

        // Assert all assumptions
        for &assumption in assumptions {
            self.assert(assumption, manager);
        }

        // Check satisfiability
        let result = self.check(manager);

        // Take the verdict out before the `pop` drops it, then restore it (see
        // the doc comment for why each half is or is not allowed to survive).
        let model = self.outcome.model.take();
        let unsat_core = self.outcome.unsat_core.take();
        let certification_failure = self.outcome.certification_failure.take();

        // Restore state
        self.pop();

        self.outcome.model = model;
        self.outcome.certification_failure = certification_failure;
        let num_assertions = self.asserted.assertions.len() as u32;
        self.outcome.unsat_core =
            unsat_core.filter(|core| core.indices.iter().all(|&i| i < num_assertions));
        self.debug_check_invariants("after check_with_assumptions");

        result
    }

    /// Whether a complete interpretation satisfying *every* assertion can be
    /// built from the current candidate model and verified.
    ///
    /// This is the honest route from "the ground search is satisfied" to `sat`
    /// on a quantified goal: [`crate::mbqi::model_certify::certify`] answers
    /// `true` only with a total interpretation in hand that it has checked
    /// against every assertion, quantifiers included, over the whole of their
    /// domain.  A `false` answer claims nothing and leaves the caller's
    /// existing behaviour – ultimately `unknown` – in place.
    pub(crate) fn completed_publication_candidate(
        &self,
    ) -> Option<&crate::mbqi::model_completion::CompletedModel> {
        self.mbqi.publication_candidate.as_ref()
    }

    pub(crate) fn certify_quantified_sat(&mut self, manager: &TermManager) -> bool {
        let Some(model) = self.outcome.model.as_ref() else {
            return false;
        };
        let assignments = model.assignments().clone();
        crate::mbqi::model_certify::certify(&self.asserted.assertions, &assignments, manager)
    }

    /// Sound sufficient check used only at the MBQI incompleteness fallback.
    ///
    /// Returns `true` iff every assertion that carries a quantifier is
    /// *trivially valid* – i.e. it simplifies to `True` in every model.  In
    /// that case the quantifiers add no constraint and the model already found
    /// by the SAT/theory layer satisfies the whole formula, so answering `Sat`
    /// is sound.  Any quantified assertion we cannot prove trivially valid
    /// makes this return `false`, so the solver conservatively answers
    /// `Unknown` instead of fabricating an unverified `Sat`.
    pub(crate) fn quantifiers_trivially_valid(&mut self, manager: &mut TermManager) -> bool {
        let assertions = self.asserted.assertions.clone();
        for assertion in assertions {
            // Quantifier-free assertions are already satisfied by the model the
            // SAT/theory search produced (that is why we reached the Sat
            // branch); only quantified assertions need a validity proof.
            if nixie_core::tactic::contains_quantifier(assertion, manager)
                && !self.term_is_valid(assertion, manager)
            {
                return false;
            }
        }
        true
    }

    /// Returns `true` only when `term` is *valid* (True in every model).
    ///
    /// This is a sound (never over-claiming) syntactic check: a term is valid
    /// when it simplifies to `True`, when it is `forall x. body` with a valid
    /// body, or when it is a conjunction of valid terms.  Every other shape –
    /// including a universal whose body is merely satisfiable – yields `false`.
    pub(crate) fn term_is_valid(&mut self, term: TermId, manager: &mut TermManager) -> bool {
        let simplified = self.mbqi.deep_simplify(term, manager);
        match manager.get(simplified).map(|t| t.kind.clone()) {
            Some(TermKind::True) => true,
            Some(TermKind::Forall { body, .. }) => self.term_is_valid(body, manager),
            Some(TermKind::And(args)) => args.iter().all(|&conj| self.term_is_valid(conj, manager)),
            _ => false,
        }
    }

    /// Check satisfiability (pure SAT, no theory integration)
    /// Useful for benchmarking or when theories are not needed
    pub fn check_sat_only(&mut self, manager: &mut TermManager) -> SolverResult {
        if sequence::contains(&self.asserted.certificate_assertions, manager) {
            return self.check(manager);
        }
        if self.user_state.active() {
            return self.check(manager);
        }
        self.user_state.closed = true;
        self.begin_check_budget();
        // Trivial verdicts first, mirroring `check_core`: an asserted `False`
        // never reaches the SAT core as a clause (`assert` records the flag
        // and returns), so solving the clause set alone would miss it and
        // report a wrong `Sat` for e.g. `{false}`.
        if self.asserted.has_false_assertion {
            return self.certify_result(SolverResult::Unsat, manager);
        }
        if self.asserted.assertions.is_empty() && !self.user_state.active() {
            self.outcome.model = Some(Model::new());
            return self.certify_result(SolverResult::Sat, manager);
        }
        // Honesty gate (soundness): an assertion the encoder refused because
        // it nests deeper than `ENCODE_DEPTH_LIMIT` contributed *no clauses at
        // all*, so even the pure-SAT view of the problem is incomplete – a
        // verdict over the remaining clauses would be a guess about a formula
        // this solver never saw.  Same rule as `check_core`'s top gate.
        if self.asserted.encode_depth_exceeded {
            {
                return SolverResult::Unknown;
            }
        }

        let raw_result = match self.sat.solve() {
            SatResult::Sat => {
                self.build_model(manager);
                SolverResult::Sat
            }
            SatResult::Unsat => {
                // Model-blocking clauses are a search restriction, not
                // lemmas: an Unsat over a restricted database is not `unsat`
                // (see `model_blocking`; upstream #40).
                if self.blocking_clauses_present() {
                    self.outcome.model = None;
                    self.outcome.unsat_core = None;
                    return SolverResult::Unknown;
                }
                SolverResult::Unsat
            }
            SatResult::Unknown => SolverResult::Unknown,
        };
        self.certify_result(raw_result, manager)
    }

    /// Build the model after SAT solving, which can be used to efficiently extract minimal unsat cores
    pub fn enable_assumption_based_cores(&mut self) {
        self.outcome.produce_unsat_cores = true;
        // Assumption variables would be created during assertion
        // to enable fine-grained core extraction
    }

    /// From this many candidates on, core minimization tries removing blocks
    /// of assertions before single ones ([`Self::minimize_unsat_core`]).
    pub(super) const CORE_REMOVAL_BLOCK_MIN: usize = 32;

    /// Minimize an unsat core by greedy deletion: an assertion whose removal
    /// leaves the candidate set unsatisfiable is dropped, a block of
    /// candidates at a time before one at a time.  This creates a minimal
    /// (but not necessarily minimum) unsatisfiable subset.
    pub fn minimize_unsat_core(&mut self, manager: &mut TermManager) -> Option<UnsatCore> {
        if !self.outcome.produce_unsat_cores {
            return None;
        }

        // Get the current unsat core
        let core = self.outcome.unsat_core.clone()?;
        if core.is_empty() {
            return Some(core);
        }

        // Extract the assertions in the core
        let core_assertions: Option<Vec<_>> = core
            .indices
            .iter()
            .map(|&idx| {
                let assertion = *self.asserted.assertions.get(idx as usize)?;
                let name = self
                    .asserted
                    .named_assertions
                    .iter()
                    .find(|na| na.index == idx)
                    .and_then(|na| na.name.clone());
                Some((idx, assertion, name))
            })
            .collect();

        let Some(mut core_assertions) = core_assertions else {
            // Refuse a stale or malformed artifact; never index past the
            // current scope or expose it via the caller's raw-core fallback.
            self.outcome.unsat_core = None;
            return None;
        };

        // Try to remove assertions, a block at a time before one at a time.
        // The candidate pass is every named assertion (the conservative core
        // above), and one-at-a-time removal asked the solver n questions
        // over n assertions: Θ(n²) assertions for a core of any size, 34 G
        // instructions at n = 2,000 for the core `(a0 neg)` (issue #76).  A
        // block of half the candidates is tried first, then a quarter, and
        // so on to single assertions: when the core is a small part of the
        // candidates the blocks shrink the set geometrically and the single
        // assertions finish the job on what is left.  The last pass is the
        // historical one, so the result is still a minimal unsatisfiable
        // subset; a small candidate set takes that pass alone, as before.
        let mut chunk = if core_assertions.len() > Self::CORE_REMOVAL_BLOCK_MIN {
            core_assertions.len() / 2
        } else {
            1
        };
        while chunk >= 1 {
            let mut i = 0;
            while i < core_assertions.len() {
                let end = (i + chunk).min(core_assertions.len());
                // Create a temporary solver with all assertions except the block
                let mut temp_solver = Solver::new();
                temp_solver.set_logic(self.asserted.logic.as_deref().unwrap_or("ALL"));

                // Add all assertions except the block
                for (j, &(_, assertion, _)) in core_assertions.iter().enumerate() {
                    if j < i || j >= end {
                        temp_solver.assert(assertion, manager);
                    }
                }

                // Check if still unsat
                if temp_solver.check(manager) == SolverResult::Unsat {
                    // Still unsat without this block - remove it
                    core_assertions.drain(i..end);
                    // Don't advance i, check the next block which now starts at i
                } else {
                    // Something in this block is needed
                    i = end;
                }
            }
            if chunk == 1 {
                break;
            }
            chunk /= 2;
        }

        // Build the minimized core
        let mut minimized = UnsatCore::new();
        for (idx, _, name) in core_assertions {
            minimized.indices.push(idx);
            if let Some(n) = name {
                minimized.names.push(n);
            }
        }

        Some(minimized)
    }

    /// The algebraic side-channel (see the field doc). Consulted by the
    /// model renderer before the ordinary `Model`; empty = not in play.
    #[must_use]
    pub fn nl_algebraic_values(
        &self,
    ) -> &FxHashMap<TermId, nixie_theories::nl_witness::NlWitnessValue> {
        &self.outcome.nl_algebraic_values
    }

    /// One constant's exact algebraic value, if the side-channel pins it.
    #[must_use]
    pub fn nl_algebraic_value(
        &self,
        term: TermId,
    ) -> Option<&nixie_theories::nl_witness::NlWitnessValue> {
        self.outcome.nl_algebraic_values.get(&term)
    }

    /// Check satisfiability with resource limits.
    pub fn check_with_limits(
        &mut self,
        manager: &mut TermManager,
        limits: &crate::resource_limits::ResourceLimits,
    ) -> core::result::Result<SolverResult, crate::resource_limits::ResourceExhausted> {
        use crate::resource_limits::ResourceMonitor;
        let mut monitor = ResourceMonitor::new(limits.clone());
        if let Some(reason) = monitor.check() {
            return Err(reason);
        }
        let orig_max_conflicts = self.config.max_conflicts;
        let orig_max_decisions = self.config.max_decisions;
        if let Some(max_c) = limits.max_conflicts {
            if self.config.max_conflicts == 0 || max_c < self.config.max_conflicts {
                self.config.max_conflicts = max_c;
            }
        }
        if let Some(max_d) = limits.max_decisions {
            if self.config.max_decisions == 0 || max_d < self.config.max_decisions {
                self.config.max_decisions = max_d;
            }
        }
        let result = self.check(manager);
        self.config.max_conflicts = orig_max_conflicts;
        self.config.max_decisions = orig_max_decisions;
        monitor.conflicts = self.statistics.conflicts;
        monitor.decisions = self.statistics.decisions;
        monitor.restarts = self.statistics.restarts;
        monitor.theory_checks =
            self.statistics.theory_propagations + self.statistics.theory_conflicts;
        if result == SolverResult::Unknown {
            if let Some(reason) = monitor.check() {
                return Err(reason);
            }
        }
        Ok(result)
    }
}
