//! `Solver`: the check half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::theory_manager::{Accounting, AtomTables, Limits, Round, TheoryHandles};
use super::*;
use nixie_core::stack::StackBudget;

/// Per-check mutable loop counters carried across CDCL(T) / refinement / MBQI
/// rounds of [`Solver::check_core_solving`].
struct CoreSolvingState {
    mbqi_iteration: usize,
    unproductive_mbqi_streak: usize,
    insts_before: usize,
    theory_refinement_rounds: usize,
    bv_pending_rounds: u32,
}

/// Control-flow decision returned by a phase helper of
/// [`Solver::check_core_solving`].
enum RoundAction {
    /// Re-run the CDCL(T) search loop with the newly added clauses/lemmas.
    Continue,
    /// Terminate `check_core_solving` with this final verdict.
    Done(SolverResult),
}

/// Outcome drained from one [`TheoryManager`]-backed CDCL(T) search round.
struct CdclRoundOutcome {
    sat_result: SatResult,
    core_lits: Option<Vec<Lit>>,
    resource_exhausted: bool,
    may_branch_round: bool,
    arrangement_pairs: Vec<(TermId, TermId)>,
    colocated_split_pairs: Vec<(TermId, TermId)>,
}

impl Solver {
    /// How many times a `sat` candidate the function-collision gate rejects
    /// is re-solved with the collision lemmas before the gate's `unknown`
    /// stands ([`Self::check`]).
    pub(super) const FUNCTION_COLLISION_REPAIR_ROUNDS: usize = 4;

    /// Check satisfiability of the asserted goal set.
    ///
    /// The one place a verdict leaves the solver, so the one place the
    /// thread's stack budget is settled (`nixie_core::stack`).  A walker
    /// below that was refused a level returned a stand-in and marked the
    /// budget exhausted; no verdict computed over stand-ins is published:
    /// the answer is `unknown` – `(get-info :reason-unknown)` says
    /// `stack budget exhausted` – and it stays so until [`Self::reset`],
    /// since a stand-in may sit in a cache no later check can tell from
    /// the real thing.  A refusal that was left untaken on the thread
    /// before the check counts the same: it is not known what it touched.
    pub fn check(&mut self, manager: &mut TermManager) -> SolverResult {
        if self.asserted.stack_budget_exhausted || StackBudget::exhausted() {
            self.asserted.stack_budget_exhausted = true;
            let _ = StackBudget::take_exhausted();
            return SolverResult::Unknown;
        }
        nixie_core::stack_guard!(SolverResult::Unknown);
        let result = self.check_goal_set(manager);
        if self.asserted.stack_budget_exhausted || StackBudget::take_exhausted() {
            self.asserted.stack_budget_exhausted = true;
            return SolverResult::Unknown;
        }
        result
    }

    /// Whether the stack budget was spent below [`Self::check`] and this
    /// solver answers `unknown` until [`Self::reset`].
    #[must_use]
    pub fn stack_budget_exhausted(&self) -> bool {
        self.asserted.stack_budget_exhausted
    }

    /// [`Self::check`]: the check itself, under the budget its caller keeps.
    fn check_goal_set(&mut self, manager: &mut TermManager) -> SolverResult {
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
            let printer = nixie_core::smtlib::Printer::new(manager);
            for (term, var) in self.atoms.term_to_var.iter() {
                // The atom's SMT-LIB text follows the mapping so a decision
                // trace's variable numbers can be read without the term table.
                let _ = writeln!(
                    out,
                    "t2v {term:?} var={} # {}",
                    var.index(),
                    printer.print_term(*term)
                );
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
            if self
                .check_model_with(certification::CertStrategy::ArrayCompletion, manager)
                .is_certified()
            {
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
            && let certification::CertOutcome::Refuted(reason)
            | certification::CertOutcome::Declined(reason) =
                self.check_model_with(certification::CertStrategy::UfConsistency, manager)
        {
            raw_result = SolverResult::Unknown;
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            self.outcome.certification_failure = Some(reason);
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
        nixie_core::stack_guard!(SolverResult::Unknown);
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
            let defined_before = self.arith_enc.axioms.arith_defined_terms.len();
            self.instantiate_arith_axioms(manager);
            if self.arith_enc.axioms.arith_defined_terms.len() == defined_before {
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
            && !self
                .check_model_with(certification::CertStrategy::QuantifiedSymbolic, manager)
                .is_certified()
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
            && !self
                .check_model_with(certification::CertStrategy::QuantifiedSymbolic, manager)
                .is_certified()
            && !self
                .check_model_with(certification::CertStrategy::ExactValue, manager)
                .is_certified()
        {
            const MAX_J5_BLOCK_ROUNDS: u32 = 8;
            let mut certified = false;
            for _ in 0..MAX_J5_BLOCK_ROUNDS {
                match self.check_model_with(certification::CertStrategy::ExactValue, manager) {
                    certification::CertOutcome::Certified => {
                        certified = true;
                        break;
                    }
                    certification::CertOutcome::Refuted(_) => {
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
                    certification::CertOutcome::Declined(_) => break,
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
        if result == SolverResult::Sat && self.dt.axioms.dt_axioms_incomplete {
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
        let mut deferred: Vec<(TermId, TermId)> = Vec::new();
        for (a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            // A pair whose split the solver deferred takes its clause through
            // the split memo (`split_deferred_equalities`), not this path.
            if self.distinct.deferred_numeric_eq_splits.contains(&pair) {
                deferred.push(pair);
                continue;
            }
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
            self.demand_trichotomy(pair, manager);
            added = true;
        }
        if self.split_deferred_equalities(manager, &deferred) {
            added = true;
        }
        if added {
            self.distinct.colocated_rounds += 1;
        }
        let _ = pairs_len;
        added
    }

    /// A fresh trichotomy is a demand: the search is to order the pair (the
    /// arithmetic solver's model collided them).  Under relevancy a
    /// trichotomy with an unassigned equality is left alone, so the equality
    /// is decided as a clause's variable would be; and the strict literals
    /// are oriented along the pair's canonical order, so that a chain of
    /// demands is born acyclic instead of a random tournament the arithmetic
    /// solver pays one conflict per cycle to sort out.  Phase hints only –
    /// both literals stay in the valid clause, every branch reachable.
    fn demand_trichotomy(&mut self, pair: (TermId, TermId), manager: &mut TermManager) {
        if let Some(&eq_var) = self.atoms.term_to_var.get(&manager.mk_eq(pair.0, pair.1)) {
            self.sat.keep_relevant(eq_var);
        }
        let lt_term = manager.mk_lt(pair.0, pair.1);
        let gt_term = manager.mk_gt(pair.0, pair.1);
        if let Some(&lt_var) = self.atoms.term_to_var.get(&lt_term)
            && let Some(&gt_var) = self.atoms.term_to_var.get(&gt_term)
        {
            self.sat.set_deterministic_phase(lt_var, true);
            self.sat.set_deterministic_phase(gt_var, false);
        }
    }

    /// Emit the deferred strict splits of `pairs` (`(a, b)` in either
    /// order): the trichotomy through the split memo, then demanded as
    /// above.  A pair that is not deferred – never was, or the search
    /// already split it – is left alone.  Returns whether any clause was
    /// added; the caller then resumes the search from the live trail.
    pub(crate) fn split_deferred_equalities(
        &mut self,
        manager: &mut TermManager,
        pairs: &[(TermId, TermId)],
    ) -> bool {
        let mut added = 0usize;
        for &(a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.distinct.deferred_numeric_eq_splits.contains(&pair) {
                continue;
            }
            if self.emit_collision_trichotomy(pair.0, pair.1, manager) {
                self.demand_trichotomy(pair, manager);
                added += 1;
            }
        }
        if added > 0 {
            self.distinct.deferred_splits_emitted += added as u64;
            tracing::debug!(
                target: "nixie_solver::eq_defer",
                "eq_defer: {added} deferred splits emitted ({} emitted so far, {} still deferred)",
                self.distinct.deferred_splits_emitted,
                self.distinct.deferred_numeric_eq_splits.len()
            );
        }
        added > 0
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
            // An atom minted for the search to decide, as
            // `refine_colocated_splits` keeps its demanded trichotomy's
            // equality: under relevancy the trichotomy clause lends it no
            // relevance until it is assigned, so it was left alone, the
            // candidate co-located the pair again, and the next round found
            // the same pairs already internalized and answered `unknown`
            // (the token ring's deadlock query).
            self.sat.keep_relevant(eq_lit.var());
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
    ///
    /// The reset itself is [`Solver::reset_theories_for_round`]; this adds
    /// the clear of the derived reasons, which the refinement rounds that
    /// keep theirs call the reset alone for.
    pub(crate) fn rebase_theory_state(&mut self, reason: RebaseReason) {
        match reason {
            RebaseReason::Entry => self.statistics.incremental.rebase_entry += 1,
            RebaseReason::Pop => self.statistics.incremental.rebase_pop += 1,
            RebaseReason::Round => self.statistics.incremental.rebase_round += 1,
            RebaseReason::Block => self.statistics.incremental.rebase_block += 1,
            RebaseReason::Dispatch => self.statistics.incremental.rebase_dispatch += 1,
        }
        self.reset_theories_for_round();
        // The tableau these explanations were read out of is gone, and so are
        // the equalities they justified; keeping them would let a later conflict
        // cite literals belonging to a retracted scope.  This also returns the
        // absolute scope-depth counter to zero, matching the solvers.
        self.derived_reasons.clear();
    }

    /// Take the search back to the root and reset every theory solver for a
    /// new round: the rebase above, and the refinement rounds of
    /// `check_core_solving` that re-drive the theories from the root-level
    /// trail without clearing the derived reasons.
    ///
    /// Root-level facts stay on the trail; only the decisions go.  The
    /// bit-vector solver additionally accumulates unit facts at its own base
    /// level (`assert_const` pinning `x = 5`), which are not wired into
    /// `Solver::push` / `pop` at all and would otherwise outlive both the
    /// check and a user `pop` – a stale `x = 5` refuting a later `(= x 6)`.
    ///
    /// A *unified* BV generation is the exception (Option A stage 1 of the
    /// BV-circuit unification campaign, `bv_unified`): its tables name vars
    /// of this SAT core, whose base-scope circuit clauses are permanent, so
    /// the memo stays truthful across rounds and only the embedded path's
    /// per-probe state is dropped.  Wiping here would orphan every linked
    /// atom into the pending-unlinked honesty gate and re-duplicate their
    /// circuits on the next link pass.
    pub(crate) fn reset_theories_for_round(&mut self) {
        self.sat.backtrack_to_root();
        self.euf.reset();
        self.arith.reset();
        self.reset_bv_theory_for_round();
        self.diff.reset();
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
        // `NIXIE_TRACE_DECISIONS_FULL=1`: the printed term after its kind,
        // for attributing a search's decisions to the input's own atoms.
        let full = self.config.knobs.trace_decisions_full;
        let printer = full.then(|| nixie_core::smtlib::Printer::new(manager));
        for (var_idx, &term) in self.atoms.var_to_term.iter().enumerate() {
            let tag = manager
                .get(term)
                .map(|t| Self::term_kind_tag(&t.kind))
                .unwrap_or("none");
            if let Some(printer) = &printer {
                let text = printer.print_term(term);
                tracing::debug!(target: "nixie_sat::decide", "nixie-varlegend\t{var_idx}\t{tag}\t{text}");
            } else {
                tracing::debug!(target: "nixie_sat::decide", "nixie-varlegend\t{var_idx}\t{tag}");
            }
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
        nixie_core::stack_guard!(SolverResult::Unknown);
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

    /// The front ends before any search: the trivial cases, the floating-point
    /// hybrid, the feature routing, the encode-depth guard, the lemma
    /// instantiation (FP folds, arithmetic axioms, parity lemmas, datatype
    /// axioms), the constraint scans that refute at the root, and the
    /// specialised solvers (transcendental, finite field, nonlinear).  `Some`
    /// is the check's answer; `None` continues to the preprocessing.
    fn check_front_ends(&mut self, manager: &mut TermManager) -> Option<SolverResult> {
        if self.asserted.has_false_assertion {
            self.build_unsat_core_trivial_false();
            return Some(SolverResult::Unsat);
        }

        if self.asserted.assertions.is_empty() && !self.user_state.active() {
            self.outcome.model = Some(Model::new());
            return Some(SolverResult::Sat);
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
        let has_fp = self.asserted.features(manager).has_fp_terms();
        if has_fp && let Some(result) = self.dispatch_fp_hybrid(manager) {
            return Some(result);
        }

        let ufidl_shape = {
            let features = self.asserted.features(manager);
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
            return Some(SolverResult::Unknown);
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
            let features = self.asserted.features(manager);
            (
                features.has_string_terms(),
                features.has_fp_terms(),
                features.has_dt_terms(),
                features.has_array_terms(),
                features.num_eqs > 0,
            )
        };
        let (goal_has_string, goal_has_fp, goal_has_dt, goal_has_array, _) = early_scan_features;

        // Check string constraints for early conflict detection
        if goal_has_string && self.goal().check_string_constraints(manager) {
            return Some(SolverResult::Unsat);
        }

        // Check floating-point constraints for early conflict detection
        if goal_has_fp && self.fp_goal().check_fp_constraints(manager) {
            return Some(SolverResult::Unsat);
        }

        // Check datatype constraints for early conflict detection
        if goal_has_dt && self.goal().check_dt_constraints(manager) {
            return Some(SolverResult::Unsat);
        }

        // Check array constraints for early conflict detection
        if goal_has_array && self.goal().check_array_constraints(manager) {
            return Some(SolverResult::Unsat);
        }

        // Check bitvector constraints for early conflict detection
        if self.goal().check_bv_constraints(manager) {
            return Some(SolverResult::Unsat);
        }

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
            return Some(trans_result);
        }

        #[cfg(feature = "nlsat")]
        if let Some(ff_result) = self.dispatch_ff_solver(manager) {
            match ff_result {
                SolverResult::Sat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    // Ownership belongs to this check only. The persistent
                    // presence flag must survive later mixed-theory assertions.
                    self.ff.ff_dispatch_answered = true;
                    return Some(SolverResult::Sat);
                }
                SolverResult::Unsat => return Some(SolverResult::Unsat),
                SolverResult::Unknown => {}
            }
        }
        #[cfg(feature = "nlsat")]
        if let Some(nl_result) = self.dispatch_nl_solver(manager) {
            match nl_result {
                SolverResult::Sat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    return Some(SolverResult::Sat);
                }
                SolverResult::Unsat => {
                    self.arith_enc.nl_dispatch_answered = true;
                    return Some(SolverResult::Unsat);
                }
                SolverResult::Unknown => {}
            }
        }
        None
    }

    /// Theory routing and the axioms before the search: the NIA relaxation,
    /// the string / FP / arithmetic atom routing, the pure bit-vector solve,
    /// the unified bit-vector dispatch and the deferred eliminations, the
    /// equality-transitivity preprocessing, the rebase, the constant
    /// equalities, the eager case splits, the table-index comparisons, the
    /// numeric equality splits, the pending order specs, the care graph, the
    /// eager integer splits and the variable legend.  `Some` is the check's
    /// answer; `None` continues to the routing.
    fn preprocess_and_axiomatize(&mut self, manager: &mut TermManager) -> Option<SolverResult> {
        // The NIA-over-LP relaxation engine is `std`-gated, not `nlsat`-gated,
        // so it runs in BOTH builds – with the feature OFF
        // it is the only nonlinear decider left. It declines Real-sorted
        // variables outright, so QF_NRA goals pass through untouched.
        #[cfg(feature = "std")]
        if self.asserted.features(manager).num_non_linear > 0 {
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
                    SolverResult::Sat => return Some(SolverResult::Sat),
                    SolverResult::Unsat => return Some(SolverResult::Unsat),
                    SolverResult::Unknown => {}
                }
            }

            // Static polynomial contradictions can still refute the goal
            // when both full engines decline it.
            #[cfg(feature = "nlsat")]
            if self.check_nonlinear_constraints(manager) {
                return Some(SolverResult::Unsat);
            }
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
            return Some(SolverResult::Sat);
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
                return Some(SolverResult::Sat);
            }
            {
                return Some(SolverResult::Unknown);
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
                return Some(SolverResult::Unknown);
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
                return Some(SolverResult::Unknown);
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
        // The `=`/extract/concat fragment as pure equality logic (issue
        // #176): a goal refuted that way is refuted; any other is left to
        // the routes below, untouched.
        if let Some(result) = self.bv_eqfrag_solve(manager) {
            return Some(result);
        }
        if let Some(result) = self.dispatch_pure_bv_solve(manager) {
            return Some(result);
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
                return Some(SolverResult::Unknown);
            }
            if self.asserted.has_false_assertion {
                self.build_unsat_core_trivial_false();
                return Some(SolverResult::Unsat);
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
            return Some(self.solve_equality_via_sat(manager));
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
        {
            // The replay that follows covers the whole root trail; count how
            // much of it the check before had already seen (issue #102).
            let root = self.sat.trail_size();
            let incr = &mut self.statistics.incremental;
            let old = (self.scopes.last_entry_root_literals).min(root);
            incr.checks += 1;
            incr.entry_root_literals += root as u64;
            incr.entry_old_literals += old as u64;
            incr.entry_new_literals += (root - old) as u64;
            self.scopes.last_entry_root_literals = root;
        }
        self.rebase_theory_state(RebaseReason::Entry);

        // z3-style axiom-based arithmetic↔EUF equality sharing: add triangle
        // axioms `(t = c) ⟺ (t ≤ c ∧ t ≥ c)` for the fresh `ite`-result terms
        // vs the integer constants in the formula.  This lets CDCL + the arith
        // consistency check drive theory combination soundly (atom-backed merge
        // reasons), complementing the model-based merging in `final_check`.
        // Must run after all assertions are encoded so the arith term set is
        // complete.
        self.axiomatize_arith_constant_equalities(manager);
        // The implicit set pairs' equality atoms: try them equal first (see
        // `set_theory::Reduction::prefer_equal`). A phase, nothing more.
        if !self.sets.prefer_equal_set_eq_atoms.is_empty() {
            let atoms = self.sets.prefer_equal_set_eq_atoms.clone();
            for atom in atoms {
                if let Some(&var) = self.atoms.term_to_var.get(&atom) {
                    self.sat.set_preferred_phase(var, true);
                }
            }
        }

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
        // The goal's equality count, off the feature scan the front ends
        // memoised (`last_features`).
        let goal_has_eqs = self.asserted.features(manager).num_eqs > 0;
        if goal_has_eqs {
            self.bump_finite_domain_enumerations(manager);
        }
        // The lookup tables' row guards, hinted before the comparisons
        // between table results (issue #139).
        if goal_has_eqs {
            self.bump_table_index_guards(manager);
        }

        // Ensure arith trichotomy for ALL numeric equalities/disequalities,
        // including those inside `let` bindings (array select results).
        self.ensure_numeric_equality_splits(manager);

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

        None
    }

    /// The difference-logic routing of this check: `(pure_dl, sparse_dl)` – the
    /// dense integer core as the only arithmetic engine, and the sparse
    /// difference engine as a conflict-lemma layer.
    fn difference_logic_routing(&mut self, manager: &mut TermManager) -> (bool, bool) {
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
            // The declared logic is a promise; **no** logic declared is what
            // an API-level caller leaves – a model checker asserting its own
            // encoding, never an SMT-LIB script. There the structure is the
            // only information, and it is the same information: the first
            // atom the engine rejects still breaks purity and replays into
            // the simplex, and a degraded core is no model provider (issue
            // #201). Measured on such a caller (`nixie-tla`, issue #157):
            // sixteen counters unrolled forty steps – all difference
            // equalities – took 44 s and 5 153 conflicts to find one path
            // on the general path, 1.1 s declared `QF_IDL`; a plain
            // conjunction of the same equalities 3.0 s and 889 conflicts
            // against 44 ms and none; forty incremental steps of it 186 s
            // against 0.44 s.
            let declared = self.asserted.logic.as_deref();
            let structure = features.is_diff_logic()
                && features.has_int
                && !features.has_real
                && !features.has_uf()
                && features.num_quantifiers == 0
                && self.ite.ite_result_terms.is_empty();
            // And, with no logic to promise it, the arithmetic must be the
            // whole of the input: Booleans and integers alone
            // (`StaticFeatures::only_booleans_and_integers`) – the dense
            // closure is not combined with another theory.
            let route = structure
                && match declared {
                    Some("QF_IDL") => true,
                    None => StaticFeatures::only_booleans_and_integers(
                        manager,
                        &self.asserted.assertions,
                    ),
                    Some(_) => false,
                };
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
        // An undeclared logic takes the layer on the route's own terms:
        // difference atoms throughout and no uninterpreted function (the
        // shape a declared `QF_IDL` has), which is where the layer is
        // defined – it only ever sees difference atoms.
        let sparse_dl = self
            .asserted
            .logic
            .as_deref()
            .is_some_and(|l| matches!(l, "QF_RDL" | "QF_UFIDL" | "UFIDL" | "QF_IDL"))
            || pure_dl;
        // `NIXIE_DL_ANY_ENDPOINT` under a declared `QF_AUFLIA`: the sparse
        // engine beside the simplex, and (below) any `Int` term as an endpoint.
        let dl_any_endpoint = self.config.knobs.dl_any_endpoint
            && self.asserted.logic.as_deref() == Some("QF_AUFLIA");
        let sparse_dl = sparse_dl || dl_any_endpoint;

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
        (pure_dl, sparse_dl)
    }

    /// The fast paths that need no theory manager: the pure difference-logic
    /// route's numeric equality splits, and the pure-Boolean goal solved by
    /// the SAT core alone.  `Some` is the check's answer.
    fn solve_fast_paths(
        &mut self,
        manager: &mut TermManager,
        pure_dl: bool,
    ) -> Option<SolverResult> {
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
                            return Some(SolverResult::Unknown);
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
                    return Some(SolverResult::Unsat);
                }
                SatResult::Unknown => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    return Some(SolverResult::Unknown);
                }
                SatResult::Sat => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    self.build_model(manager);
                    return Some(SolverResult::Sat);
                }
            }
        }
        None
    }

    pub(crate) fn check_core_solving(&mut self, manager: &mut TermManager) -> SolverResult {
        nixie_core::stack_guard!(SolverResult::Unknown);
        // Relevancy (`NIXIE_SAT_RELEVANCY`) reads a partial assignment; the
        // quantifier loops – instantiation, the model check of a printed
        // model – are not written for one: a quantified goal runs as before.
        let relevancy = if self.quant.has_quantifiers {
            0
        } else {
            self.config.knobs.sat_relevancy
        };
        self.sat.set_relevancy(relevancy);
        // Per-check: the flag describes THIS check's verdict only.
        self.arith_enc.nl_dispatch_answered = false;
        self.ff.ff_dispatch_answered = false;
        self.arrays.array_axioms_saturated = false;
        self.arrays.axioms.array_witness_mints = 0;
        self.arrays.axioms.array_witness_budget_exhausted = false;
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
        if let Some(result) = self.check_front_ends(manager) {
            return result;
        }
        if let Some(result) = self.preprocess_and_axiomatize(manager) {
            return result;
        }
        let (pure_dl, sparse_dl) = self.difference_logic_routing(manager);
        if let Some(result) = self.solve_fast_paths(manager, pure_dl) {
            return result;
        }

        // Hall's condition before any search: the integer `distinct`s whose
        // stated bounds confine more arguments than their window has values
        // get their clause here, so a refuted root propagates at the root
        // on every route (see `distinct_hall`).
        self.add_distinct_hall_lemmas(manager);
        // One deadline for every refinement round in this public check.
        #[cfg(feature = "std")]
        let deadline = self.budget.check_deadline;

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
        let goal_has_uf = self.asserted.features(manager).has_uf();
        if goal_has_uf {
            self.intern_compound_uf_args_into_arith(manager);
        }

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

        let mut state = CoreSolvingState {
            mbqi_iteration: 0,
            unproductive_mbqi_streak: 0,
            insts_before: self.mbqi.stats().total_instantiations,
            theory_refinement_rounds: 0,
            bv_pending_rounds: 0,
        };

        // NOTE: there is deliberately NO wall-clock gate on the non-convex
        // integer case-split refinement below.  The refinement is the only
        // thing standing between a QF_UFLIA/QF_UFIDL candidate `Sat` and the
        // non-convex Nelson-Oppen hole (an integer UF argument pinned to a
        // small finite domain needs its `(or (= t lo) .. (= t hi))` lemma
        // before CDCL can branch on the arrangement); gating it on
        // `Instant::elapsed()` made the *verdict* a function of machine load.
        // A skipped closing round is a potentially-wrong `sat`, which
        // `spec/system/verification.md` §2.1 makes a bug at n = 1, never a
        // trade for speed.  The refinement's own cost is bounded
        // deterministically (`MAX_CASE_SPLIT_ROUNDS`, `PER_ROUND_CAP`); an
        // overall unaffordable search is the user's resource limit's business
        // (`timeout_ms` → honest `unknown`), never a silent verdict flip.
        loop {
            // Enforce the wall-clock timeout between refinement/MBQI rounds.
            // Mid-`solve` enforcement lives in the theory callbacks.
            #[cfg(feature = "std")]
            if let Some(d) = deadline {
                if nixie_time::Instant::now() >= d {
                    return SolverResult::Unknown;
                }
            }

            let round = self.run_cdcl_t_round(manager, pure_dl, sparse_dl, None);
            match round.sat_result {
                SatResult::Unsat => {
                    return self.finalize_unsat_outcome();
                }
                SatResult::Unknown => {
                    return SolverResult::Unknown;
                }
                SatResult::Sat => {
                    if let Some(action) = self.handle_lia_branch_refinement(
                        manager,
                        round.resource_exhausted,
                        round.may_branch_round,
                    ) {
                        match action {
                            RoundAction::Continue => continue,
                            RoundAction::Done(res) => return res,
                        }
                    }

                    if let Some(action) =
                        self.handle_theory_refinements(manager, &mut state, round.arrangement_pairs)
                    {
                        match action {
                            RoundAction::Continue => continue,
                            RoundAction::Done(res) => return res,
                        }
                    }

                    let action = if !self.quant.has_quantifiers {
                        self.finalize_qf_sat(manager, &mut state, round.colocated_split_pairs)
                    } else {
                        self.handle_mbqi_round(manager, &mut state)
                    };
                    match action {
                        RoundAction::Continue => continue,
                        RoundAction::Done(res) => return res,
                    }
                }
            }
        }
    }

    /// Execute one CDCL(T) search round with a freshly constructed
    /// [`TheoryManager`] (the single `TheoryManager::new` call site in
    /// `Solver`), draining its post-search exhaustion/split signals before
    /// releasing its borrows on `self`.
    fn run_cdcl_t_round(
        &mut self,
        manager: &mut TermManager,
        pure_dl: bool,
        sparse_dl: bool,
        assumptions: Option<&[Lit]>,
    ) -> CdclRoundOutcome {
        // Freeze-set collapse: freeze every theory-mapped variable before the
        // (possibly first) solve – its pre-search passes and the inprocessing
        // schedule then skip these, transforming only Boolean-structure vars.
        // Idempotent set insertion covers atoms asserted since the previous check.
        if self.config.knobs.freeze_collapse {
            let vars: Vec<_> = self.atoms.var_to_constraint.keys().copied().collect();
            self.sat.freeze_theory_vars(vars);
        }

        let zero_term: TermId = manager.mk_int(0);
        let mut theory_manager = TheoryManager::new(
            manager,
            TheoryHandles {
                euf: &mut self.euf,
                arith: &mut self.arith,
                bv: &mut self.bv,
                diff: &mut self.diff,
                registered_theories: &mut self.registered_theories,
                array_theory: &mut self.arrays.array_theory,
            },
            AtomTables {
                bv_terms: &self.bv_route.bv_terms,
                var_to_constraint: &self.atoms.var_to_constraint,
                var_to_parsed_arith: &self.atoms.var_to_parsed_arith,
                aprop_reason_to_var: &self.atoms.aprop_reason_to_var,
                term_to_var: &self.atoms.term_to_var,
                var_to_term: &self.atoms.var_to_term,
                numarg_proxies: &self.quant.numarg_proxies,
                interface_const_pins: &self.arith_enc.interface_const_pins,
                zero_term,
                ite_result_terms: &self.ite.ite_result_terms,
                boolean_encodings: Some(&self.atoms.encoded_terms),
                has_injective_distinct: self.distinct.has_injective_distinct,
                injective_specs: &self.distinct.injective_distinct_specs,
            },
            Round {
                theory_mode: self.config.theory_mode,
                knobs: self.config.knobs,
                max_conflicts: self.budget.check_theory_conflict_ceiling,
                max_bv_embedded_checks: self.config.max_bv_embedded_checks,
                has_array_ops: self.arrays.has_array_ops,
                limits: (self.budget.check_deadline.is_some() || self.budget.interrupt.is_some())
                    .then(|| Limits {
                        deadline: self.budget.check_deadline,
                        interrupt: self.budget.interrupt.clone(),
                    }),
                logic: self.asserted.logic.as_deref(),
                pure_dl,
                sparse_dl,
                has_set_or_bag_terms: self.sets.has_set_or_bag_terms,
                record_lemmas: self.config.proof
                    || self.config.certification_mode == CertificationMode::Certified,
            },
            Accounting {
                statistics: &mut self.statistics,
                derived_reasons: &mut self.derived_reasons,
            },
        );
        theory_manager.note_deferred_eq_splits(&self.distinct.deferred_numeric_eq_splits);

        let (sat_result, core_lits) = if let Some(assumps) = assumptions {
            self.sat
                .solve_with_theory_assumptions(&mut theory_manager, assumps)
        } else if self.user_state.active() {
            let mut callback = user_propagation::UserCallback::new(
                &mut theory_manager,
                &mut self.user_state,
                manager,
            );
            let result = self.sat.solve_with_theory(&mut callback);
            let result = if callback.invalid {
                SatResult::Unknown
            } else {
                result
            };
            (result, None)
        } else {
            (self.sat.solve_with_theory(&mut theory_manager), None)
        };

        #[cfg(debug_assertions)]
        if sat_result == SatResult::Sat
            && tracing::enabled!(target: "nixie_solver::scan", tracing::Level::DEBUG)
        {
            theory_manager.debug_scan_theory_model_violations("check_core Sat");
            theory_manager.debug_scan_congruence_gaps(8);
        }

        // If a genuine theory conflict was suppressed because the conflict
        // limit was hit, the theory manager reported `Sat` to the SAT solver
        // to force it to stop searching. That `Sat` is a resource-exhaustion
        // signal, NOT a proof of satisfiability. `unjustified_conflict` is the
        // same shape for a dropped conflict with no blameable reason literal.
        let resource_exhausted =
            theory_manager.resource_exhausted() || theory_manager.unjustified_conflict();
        let may_branch_round = theory_manager.abstention_exhausted()
            && !theory_manager.unjustified_conflict()
            && self.config.max_conflicts == 0;
        let arrangement_pairs = theory_manager.take_arrangement_splits();
        let colocated_split_pairs = theory_manager.take_colocated_split_pairs();

        CdclRoundOutcome {
            sat_result,
            core_lits,
            resource_exhausted,
            may_branch_round,
            arrangement_pairs,
            colocated_split_pairs,
        }
    }

    /// Finalize an `Unsat` outcome from CDCL(T), downgrading to `Unknown` when
    /// search-restricting model-blocking clauses were added.
    fn finalize_unsat_outcome(&mut self) -> SolverResult {
        // Soundness gate: a model-blocking clause (see `model_blocking`) is a
        // restriction of the search space, not a consequence of the assertions
        // – "No model outside the excluded region" is therefore not `unsat`,
        // and no unsat core may be built from it (Upstream #40).
        if self.blocking_clauses_present() {
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return SolverResult::Unknown;
        }
        self.build_unsat_core();
        self.debug_check_invariants("check_core: after unsat-core construction");
        SolverResult::Unsat
    }

    /// Handle a theory-exhausted `Sat` signal: either promote a pure LIA
    /// branch-walk abstention into CDCL-visible branch atoms and re-solve, or
    /// concede `Unknown` so a suppressed/unjustified conflict never yields `Sat`.
    fn handle_lia_branch_refinement(
        &mut self,
        manager: &mut TermManager,
        resource_exhausted: bool,
        may_branch_round: bool,
    ) -> Option<RoundAction> {
        if !resource_exhausted {
            return None;
        }
        if may_branch_round && self.refine_lia_branch_requests(manager) {
            self.rebase_theory_state(RebaseReason::Round);
            return Some(RoundAction::Continue);
        }
        // A real theory conflict was dropped at the conflict limit; never
        // fabricate Sat over a suppressed conflict.
        self.outcome.unsat_core = None;
        Some(RoundAction::Done(SolverResult::Unknown))
    }

    /// Run post-`Sat` ground theory refinements: FP fold verification,
    /// datatype class / set membership / lazy array axiom instantiation,
    /// injective-`distinct` guard clauses, and non-convex arrangement splits.
    ///
    /// Returns `None` when all ground refinements are saturated and the
    /// candidate may proceed to QF finalization or MBQI.
    fn handle_theory_refinements(
        &mut self,
        manager: &mut TermManager,
        state: &mut CoreSolvingState,
        arrangement_pairs: Vec<(TermId, TermId)>,
    ) -> Option<RoundAction> {
        const MAX_THEORY_REFINEMENT_ROUNDS: usize = 256;

        // FP fold fall-through (see the FP honesty gate in `check_core`):
        // accept a candidate `Sat` exclusively through a verified concrete
        // model, and keep the honest `Unknown` otherwise.
        if self.fp.fp_fold_verify
            && (!self.goal().try_fp_model_sat(manager)
                || self.downgrade_if_injective_model_dishonest(manager))
        {
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return Some(RoundAction::Done(SolverResult::Unknown));
        }

        // Complete datatype classes, late set-membership congruence, then lazy
        // array-axiom instantiation.
        let dt_refined = match self.refine_datatype_classes(manager) {
            Ok(refined) => refined,
            Err(()) => {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                return Some(RoundAction::Done(SolverResult::Unknown));
            }
        };
        let set_refined = match if dt_refined {
            Ok(false)
        } else {
            match self.refine_set_disequalities(manager) {
                Ok(true) => Ok(true),
                Ok(false) => self.refine_set_membership(manager),
                Err(()) => Err(()),
            }
        } {
            Ok(refined) => refined,
            Err(()) => {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                return Some(RoundAction::Done(SolverResult::Unknown));
            }
        };
        let array_refined = !dt_refined
            && !set_refined
            && self.arrays.has_array_ops
            && self.instantiate_array_axioms(manager);
        if array_refined {
            self.statistics.array_refinement_rounds =
                self.statistics.array_refinement_rounds.saturating_add(1);
        }

        // Distinct-semantics guard clauses: for each live injective-`distinct`
        // spec, every encoded `(= t_i t_j)` atom between two of its arguments
        // is falsified by `¬result ∨ ¬(t_i = t_j)`.
        if self.distinct.has_injective_distinct {
            for &(result, ref args) in &self.distinct.injective_distinct_specs {
                let Some(&rv) = self.atoms.term_to_var.get(&result) else {
                    continue;
                };
                let not_result = Lit::neg(rv);
                for wi in 0..args.len() {
                    for wj in (wi + 1)..args.len() {
                        for (a, b) in [(args[wi], args[wj]), (args[wj], args[wi])] {
                            let Some(eq) =
                                manager.find_interned(&TermKind::Eq(a, b), manager.sorts.bool_sort)
                            else {
                                continue;
                            };
                            let Some(&ev) = self.atoms.term_to_var.get(&eq) else {
                                continue;
                            };
                            if self.distinct.distinct_guard_clauses.insert(eq) {
                                self.scopes
                                    .trail
                                    .push(TrailOp::DistinctGuardClauseAdded { term: eq });
                                let _ = self.sat.add_clause([not_result, Lit::neg(ev)]);
                            }
                        }
                    }
                }
            }
        }

        self.arrays.array_axioms_saturated = !dt_refined
            && !array_refined
            && !set_refined
            && !self.arrays.axioms.array_witness_budget_exhausted;
        if !array_refined && self.arrays.axioms.array_witness_budget_exhausted {
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return Some(RoundAction::Done(SolverResult::Unknown));
        }
        if dt_refined || array_refined || set_refined {
            state.theory_refinement_rounds += 1;
            if state.theory_refinement_rounds >= MAX_THEORY_REFINEMENT_ROUNDS {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                return Some(RoundAction::Done(SolverResult::Unknown));
            }
            self.instantiate_arith_axioms(manager);
            self.instantiate_dt_axioms(manager);
            self.rebase_theory_state(RebaseReason::Round);
            self.debug_check_invariants("check_core: after array-lemma backtrack");
            return Some(RoundAction::Continue);
        }

        // Non-convex arrangement refinement: internalize pair atoms that the
        // last `model_based_combination` refuted so CDCL decides the
        // arrangement. Ground arrangements are required even with quantifiers.
        if !arrangement_pairs.is_empty() {
            if !self.refine_arrangement_splits(manager, arrangement_pairs) {
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                return Some(RoundAction::Done(SolverResult::Unknown));
            }
            self.rebase_theory_state(RebaseReason::Round);
            return Some(RoundAction::Continue);
        }

        None
    }

    /// Finalize a quantifier-free `Sat` candidate: link late-minted unified-BV
    /// atoms, build and reconstruct the model, run co-located / LIA case-split
    /// / refutation-gate / congruence-gap / injective-distinct checks, and
    /// either request another CDCL(T) round or publish `Sat` / `Unknown`.
    fn finalize_qf_sat(
        &mut self,
        manager: &mut TermManager,
        state: &mut CoreSolvingState,
        colocated_split_pairs: Vec<(TermId, TermId)>,
    ) -> RoundAction {
        if self.bv_route.bv_unified {
            self.bv.adopt_model_snapshot(self.sat.model());
            if self.bv.has_pending_unlinked() {
                if state.bv_pending_rounds >= 8 {
                    self.outcome.model = None;
                    self.outcome.unsat_core = None;
                    return RoundAction::Done(SolverResult::Unknown);
                }
                state.bv_pending_rounds += 1;
                let linked = self.link_pending_bv_atoms(manager);
                if linked > 0 {
                    self.reset_theories_for_round();
                    return RoundAction::Continue;
                }
            }
            #[cfg(debug_assertions)]
            self.debug_verify_unified_circuits(manager);
        }

        self.build_model(manager);
        if !self.bv_route.deferred_eliminations.is_empty()
            && let Some(model) = self.outcome.model.as_mut()
        {
            let elims = core::mem::take(&mut self.bv_route.deferred_eliminations);
            for (var, _) in &elims {
                model.remove(*var);
            }
            Self::bv_reconstruct_eliminations(model, &elims, manager, self.config.knobs);
            self.bv_route.deferred_eliminations = elims;
        }
        #[cfg(test)]
        self.outcome
            .repair_paths_saw_model
            .push(self.outcome.model.is_some());

        // ORDER (upstream #40): repair paths run before the
        // `model_refutes_assertions` gate, keeping `self.outcome.model` set
        // through both; clearing happens on the final `Unknown` exit below.
        if !colocated_split_pairs.is_empty()
            && self.refine_colocated_splits(manager, colocated_split_pairs)
        {
            self.reset_theories_for_round();
            return RoundAction::Continue;
        }

        if self.refine_int_case_split(manager) {
            self.reset_theories_for_round();
            return RoundAction::Continue;
        }

        let refutation = self.model_refutation_kind(manager);
        if refutation == model_eval::ModelRefutation::Genuine {
            // A deferred equality the candidate violates gets its split
            // here, as the final check would have given it had the model
            // agreed with the tableau's values.
            let collisions = self.negated_equality_collisions(manager);
            if self.split_deferred_equalities(manager, &collisions) {
                self.reset_theories_for_round();
                return RoundAction::Continue;
            }
            if self.config.knobs.sat_relevancy != 0
                && self.keep_collided_disequalities_strict_atoms(manager) > 0
            {
                self.reset_theories_for_round();
                return RoundAction::Continue;
            }
        }
        if refutation != model_eval::ModelRefutation::No {
            if refutation == model_eval::ModelRefutation::Unrepresentable {
                self.outcome.model_blocks_nongenuine =
                    self.outcome.model_blocks_nongenuine.saturating_add(1);
            }
            if self.block_refuted_model_and_rebase() {
                return RoundAction::Continue;
            }
            self.outcome.model = None;
            self.outcome.unsat_core = None;
            return RoundAction::Done(SolverResult::Unknown);
        }

        if self.repair_congruence_gap(manager) {
            self.rebase_theory_state(RebaseReason::Round);
            return RoundAction::Continue;
        }

        let collisions = self.injective_distinct_collisions(manager);
        if !collisions.is_empty() {
            self.outcome.model = None;
            if self.refine_colocated_splits(manager, collisions) {
                self.reset_theories_for_round();
                return RoundAction::Continue;
            }
            self.outcome.certification_failure =
                Some("injective-distinct model collision: separation rounds exhausted".into());
            return RoundAction::Done(SolverResult::Unknown);
        }

        self.outcome.unsat_core = None;
        self.debug_check_invariants("check_core: before returning sat");
        RoundAction::Done(SolverResult::Sat)
    }

    /// Encode one ground quantifier instance into the SAT core, updating
    /// pigeonhole domain/disequality accumulators and arithmetic splits.
    fn emit_mbqi_instance(
        &mut self,
        raw_result: TermId,
        quantifier: TermId,
        add_trichotomy: bool,
        ph_domains: &mut FxHashMap<TermId, (i64, i64)>,
        ph_diseqs: &mut Vec<(TermId, TermId)>,
        manager: &mut TermManager,
    ) {
        let guarded = self.mbqi.guard_of(quantifier).is_some();
        let result = self.prepare_ground_instance(raw_result, guarded, manager);
        if !guarded {
            self.scan_for_pigeonhole(result, manager, ph_domains, ph_diseqs);
        }
        self.register_ground_instance_root(result, manager);
        let lit = self.encode(result, manager);
        let clause: Vec<Lit> = match self.mbqi.guard_of(quantifier) {
            Some(g) => vec![g.negate(), lit],
            None => vec![lit],
        };
        let _ = self.sat.add_clause(clause);
        self.add_arith_diseq_split(result, manager);
        if add_trichotomy {
            self.add_arith_eq_trichotomy(result, manager);
        }
        if !guarded {
            self.add_int_domain_clauses(result, manager);
        }
    }

    /// Handle one MBQI round on a quantified candidate `Sat`: try total
    /// model certification, query MBQI, emit repair clauses / instantiations /
    /// E-matching lemmas or blind/finite-domain fallbacks, and rebase for the
    /// next CDCL(T) round.
    fn handle_mbqi_round(
        &mut self,
        manager: &mut TermManager,
        state: &mut CoreSolvingState,
    ) -> RoundAction {
        nixie_core::stack_guard!(RoundAction::Done(SolverResult::Unknown));
        const MAX_MBQI_ITERATIONS: usize = 100;

        self.build_model(manager);

        if self
            .check_model_with(certification::CertStrategy::QuantifiedSymbolic, manager)
            .is_certified()
            && !self.downgrade_if_injective_model_dishonest(manager)
        {
            self.outcome.unsat_core = None;
            self.debug_check_invariants("check_core: before returning sat (certified model)");
            return RoundAction::Done(SolverResult::Sat);
        }

        let model_assignments = self
            .outcome
            .model
            .as_ref()
            .map(|m| m.assignments().clone())
            .unwrap_or_default();

        // Refresh boundary-quantifier activity: a guard committed FALSE makes
        // the quantifier vacuously satisfied in this candidate model.
        {
            let mut inactive: FxHashSet<TermId> = FxHashSet::default();
            for idx in 0..self.mbqi.num_quantifiers() {
                if let Some(q) = self.mbqi.quantifier_at(idx)
                    && let Some(g) = q.guard
                {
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
        if matches!(mbqi_result, MBQIResult::Unknown)
            && self.mbqi.hard_stop_when_exhausted()
            && self.mbqi.round_limit_reached()
        {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(
                    target: "nixie_solver::mbqi",
                    "[mbqi-limit] stop: rounds={} max_hard={}",
                    self.mbqi.rounds_consumed(),
                    self.mbqi.hard_stop_when_exhausted()
                );
            }
            return RoundAction::Done(SolverResult::Unknown);
        }

        for &q in self.mbqi.active_table_quantifiers() {
            self.ematch_engine.suspend_quantifier(q);
        }

        // Model-repair blocking clauses excluding value arrangements that
        // demonstrably fail a quantifier through ground-model pins alone.
        for commitments in self.mbqi.take_model_repair_clauses() {
            let mut lits: Vec<Lit> = Vec::with_capacity(commitments.len());
            let mut complete = true;
            for (atom, value) in commitments {
                let Some(&var) = self.atoms.term_to_var.get(&atom) else {
                    complete = false;
                    break;
                };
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
                    format!("NewInstantiations({}){reasons}", v.len())
                }
                MBQIResult::Conflict { .. } => "Conflict".to_string(),
                MBQIResult::InstantiationLimit => "InstantiationLimit".to_string(),
                MBQIResult::Unknown => "Unknown".to_string(),
            };
            tracing::debug!(
                target: "nixie_solver::mbqi",
                "[qround{tag}] iter={} result={desc} mc_declined={:?}",
                state.mbqi_iteration,
                self.mbqi.model_checker_last_decline()
            );
        }

        match mbqi_result {
            MBQIResult::NoQuantifiers => {
                if self.downgrade_if_injective_model_dishonest(manager) {
                    return RoundAction::Done(SolverResult::Unknown);
                }
                self.outcome.unsat_core = None;
                self.debug_check_invariants("check_core: before returning sat (no quantifiers)");
                if self.quant.unowned_quantifier_seen
                    && !self
                        .check_model_with(certification::CertStrategy::QuantifiedSymbolic, manager)
                        .is_certified()
                {
                    return RoundAction::Done(SolverResult::Unknown);
                }
                return RoundAction::Done(SolverResult::Sat);
            }
            MBQIResult::Satisfied => {
                if self.downgrade_if_injective_model_dishonest(manager) {
                    if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                        tracing::debug!(
                            target: "nixie_solver::mbqi",
                            "[qround] Satisfied downgraded: injective-dishonest"
                        );
                    }
                    return RoundAction::Done(SolverResult::Unknown);
                }
                self.outcome.unsat_core = None;
                self.debug_check_invariants("check_core: before returning sat (mbqi fixpoint)");
                if self.quant.unowned_quantifier_seen
                    && !self
                        .check_model_with(certification::CertStrategy::QuantifiedSymbolic, manager)
                        .is_certified()
                {
                    if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                        tracing::debug!(
                            target: "nixie_solver::mbqi",
                            "[qround] Satisfied downgraded: unowned quantifier uncertified"
                        );
                    }
                    return RoundAction::Done(SolverResult::Unknown);
                }
                return RoundAction::Done(SolverResult::Sat);
            }
            MBQIResult::InstantiationLimit => {
                return RoundAction::Done(SolverResult::Unknown);
            }
            MBQIResult::Conflict {
                quantifier: _,
                reason,
            } => {
                let lits: Option<Vec<Lit>> = reason
                    .iter()
                    .map(|&t| self.atoms.term_to_var.get(&t).map(|&v| Lit::neg(v)))
                    .collect();
                if let Some(lits) = lits
                    && !lits.is_empty()
                {
                    self.sat.add_clause(lits);
                }
            }
            MBQIResult::NewInstantiations(instantiations) => {
                self.apply_mbqi_instantiations(instantiations, manager);
            }
            MBQIResult::Unknown => {
                if let Some(done) = self.handle_mbqi_unknown(manager, state) {
                    return done;
                }
            }
        }

        // A productive round resets the bail streak.
        let produced_any = self.mbqi.stats().total_instantiations > state.insts_before;
        if produced_any {
            state.unproductive_mbqi_streak = 0;
        } else {
            state.unproductive_mbqi_streak += 1;
        }
        state.insts_before = self.mbqi.stats().total_instantiations;
        state.mbqi_iteration += 1;
        #[cfg(test)]
        {
            self.outcome.mbqi_round_clauses.push(self.sat.num_clauses());
        }
        if state.mbqi_iteration >= MAX_MBQI_ITERATIONS {
            return RoundAction::Done(SolverResult::Unknown);
        }

        self.instantiate_dt_axioms(manager);
        self.debug_check_invariants("check_core: mbqi round boundary");
        self.rebase_theory_state(RebaseReason::Round);

        let round_goal_has_uf = self.asserted.features(manager).has_uf();
        if round_goal_has_uf {
            self.intern_compound_uf_args_into_arith(manager);
        }

        RoundAction::Continue
    }

    /// Encode new MBQI instantiations, their arithmetic/pigeonhole axioms, and
    /// one round of trigger-based E-matching lemmas into the SAT core.
    fn apply_mbqi_instantiations(
        &mut self,
        instantiations: Vec<crate::mbqi::Instantiation>,
        manager: &mut TermManager,
    ) {
        for inst in &instantiations {
            self.collect_ground_candidates_from_term(inst.result, manager);
        }

        let mut ph_domains: FxHashMap<TermId, (i64, i64)> = FxHashMap::default();
        let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();
        for inst in instantiations {
            self.emit_mbqi_instance(
                inst.result,
                inst.quantifier,
                true,
                &mut ph_domains,
                &mut ph_diseqs,
                manager,
            );
        }

        self.instantiate_arith_axioms(manager);
        if !ph_diseqs.is_empty() && !ph_domains.is_empty() {
            self.add_pigeonhole_exclusions_from(&ph_domains, &ph_diseqs, manager);
        }

        let ematch_lemmas = self.ematch_engine.match_round(manager).unwrap_or_default();
        for lemma in ematch_lemmas {
            let lemma = self.prepare_ground_instance(lemma, false, manager);
            let lit = self.encode(lemma, manager);
            if !self.sat.add_clause([lit]) {
                break;
            }
        }
    }

    /// Handle an `MBQIResult::Unknown` round: try blind and finite-domain
    /// fallback instantiations, and terminate once the unproductive-round
    /// streak reaches its cap.
    fn handle_mbqi_unknown(
        &mut self,
        manager: &mut TermManager,
        state: &CoreSolvingState,
    ) -> Option<RoundAction> {
        if !self.mbqi.blind_tried() {
            self.mbqi.mark_blind_tried();
            self.mbqi.clear_dedup_cache();
            let blind = self.mbqi.generate_blind_instantiations(manager);
            let mut ph_domains: FxHashMap<TermId, (i64, i64)> = FxHashMap::default();
            let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();
            for inst in blind {
                self.emit_mbqi_instance(
                    inst.result,
                    inst.quantifier,
                    true,
                    &mut ph_domains,
                    &mut ph_diseqs,
                    manager,
                );
            }
            self.add_pigeonhole_exclusions_from(&ph_domains, &ph_diseqs, manager);
        }

        if state.mbqi_iteration == 2 {
            let finite_insts = self.mbqi.generate_finite_domain_instantiations(manager);
            if !finite_insts.is_empty() {
                let mut ph_d: FxHashMap<TermId, (i64, i64)> = FxHashMap::default();
                let mut ph_q: Vec<(TermId, TermId)> = Vec::new();
                for inst in &finite_insts {
                    let simplified = self.mbqi.deep_simplify(inst.result, manager);
                    let guarded = self.mbqi.guard_of(inst.quantifier).is_some();
                    let prepared = self.prepare_ground_instance(simplified, guarded, manager);
                    if manager
                        .get(prepared)
                        .is_some_and(|t| matches!(t.kind, TermKind::True))
                    {
                        continue;
                    }
                    if !guarded {
                        self.scan_for_pigeonhole(prepared, manager, &mut ph_d, &mut ph_q);
                    }
                    self.register_ground_instance_root(prepared, manager);
                    let lit = self.encode(prepared, manager);
                    let clause = match self.mbqi.guard_of(inst.quantifier) {
                        Some(g) => vec![g.negate(), lit],
                        None => vec![lit],
                    };
                    let _ = self.sat.add_clause(clause);
                    self.add_arith_diseq_split(prepared, manager);
                    if !guarded {
                        self.add_int_domain_clauses(prepared, manager);
                    }
                }
                if !ph_q.is_empty() && !ph_d.is_empty() {
                    self.add_pigeonhole_exclusions_from(&ph_d, &ph_q, manager);
                }
            }
        }

        if state.unproductive_mbqi_streak >= 10 {
            self.outcome.unsat_core = None;
            if self.quantifiers_trivially_valid(manager) {
                self.build_model(manager);
                self.debug_check_invariants("check_core: before returning sat (trivially valid)");
                return Some(RoundAction::Done(SolverResult::Sat));
            }
            return Some(RoundAction::Done(SolverResult::Unknown));
        }

        None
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

    /// Check satisfiability of the permanently asserted quantifier-free formula
    /// conjoined with temporary `assumptions`, without `push`/`pop`, returning
    /// `(result, unsat_core_indices)`.
    ///
    /// Uses SAT-level assumption solving with theory integration so learned
    /// clauses and Tseitin encodings persist across calls and an `Unsat`
    /// verdict returns the subset of indices in `0..assumptions.len()` that
    /// participated in the refutation.
    ///
    /// Callers reusing a solver across queries with varying assumption
    /// polarities should call [`Self::set_polarity_aware`]`(false)` before the
    /// first assertion so every subterm receives biconditional Tseitin clauses.
    pub fn check_assuming_with_core(
        &mut self,
        assumptions: &[TermId],
        manager: &mut TermManager,
    ) -> (SolverResult, Vec<usize>) {
        let saved_model_blocking = self.config.enable_model_blocking;
        self.config.enable_model_blocking = false;
        self.solving = true;
        let out = self.check_assuming_with_core_inner(assumptions, manager);
        self.solving = false;
        self.config.enable_model_blocking = saved_model_blocking;
        debug_assert!(self.distinct.pending_numeric_eq_splits.is_empty());
        out
    }

    fn check_assuming_with_core_inner(
        &mut self,
        assumptions: &[TermId],
        manager: &mut TermManager,
    ) -> (SolverResult, Vec<usize>) {
        self.model_euf_snapshot = None;
        self.mbqi.publication_candidate = None;
        self.arrays.completion_work = Arc::default();
        self.arrays.certified_array_model = None;
        self.arrays.replaced_candidate = None;
        self.arrays.candidate_certified_as_printed = false;
        self.begin_check_budget();
        self.outcome.certification_failure = None;
        self.outcome.model = None;
        self.outcome.unsat_core = None;
        self.sat.set_relevancy(0);
        self.arith_enc.nl_dispatch_answered = false;
        self.ff.ff_dispatch_answered = false;
        self.arrays.array_axioms_saturated = false;
        self.arrays.axioms.array_witness_mints = 0;
        self.arrays.axioms.array_witness_budget_exhausted = false;
        self.fp.fp_fold_pending = false;
        self.fp.fp_fold_verify = false;
        self.derived_reasons.clear_theory_lemmas();
        self.arith_enc.case_split_terms.clear();
        self.arith_enc.case_split_rounds = 0;
        self.rebase_theory_state(RebaseReason::Entry);

        if self.asserted.has_false_assertion {
            return (SolverResult::Unsat, Vec::new());
        }
        if self.asserted.encode_depth_exceeded || self.quant.has_quantifiers {
            return (SolverResult::Unknown, Vec::new());
        }

        // Emit trichotomy `(a = b) ∨ (a < b) ∨ (a > b)` for every newly
        // encoded numeric equality in `var_to_constraint` so negated numeric
        // equalities inside gated lemmas (`act => ¬cube`) and disjunctions
        // are enforced by `ArithSolver` instead of triggering model refutation.
        {
            let int_sort = manager.sorts.int_sort;
            let real_sort = manager.sorts.real_sort;
            let literal_ite = |t: TermId| {
                self.ite.ite_defs.get(&t).is_some_and(|&(_c, x, y)| {
                    [x, y].iter().all(|&b| {
                        matches!(manager.get(b).map(|d| &d.kind), Some(TermKind::IntConst(_)))
                    })
                })
            };
            let mut pending_eqs: Vec<(TermId, TermId)> = self
                .atoms
                .var_to_constraint
                .values()
                .filter_map(|c| match *c {
                    Constraint::Eq(a, b) => {
                        let is_num = manager
                            .get(a)
                            .is_some_and(|t| t.sort == int_sort || t.sort == real_sort)
                            && manager
                                .get(b)
                                .is_some_and(|t| t.sort == int_sort || t.sort == real_sort);
                        if !is_num || literal_ite(a) || literal_ite(b) {
                            return None;
                        }
                        let pair = if a < b { (a, b) } else { (b, a) };
                        (!self.distinct.numeric_eq_split_pairs.contains(&pair)).then_some(pair)
                    }
                    _ => None,
                })
                .collect();
            pending_eqs.sort_unstable();
            pending_eqs.dedup();
            for pair @ (a, b) in pending_eqs {
                if self.memo_numeric_eq_split(pair) {
                    self.add_arith_trichotomy_clause(a, b, manager, false);
                }
            }
        }

        let mut encoded_assumps: Vec<(usize, Lit)> = Vec::with_capacity(assumptions.len());
        let mut sat_lits: Vec<Lit> = Vec::with_capacity(assumptions.len());
        let mut freeze_vars: Vec<Var> = Vec::with_capacity(assumptions.len());
        for (idx, &a) in assumptions.iter().enumerate() {
            let expanded = self.expand_lets(a, manager);
            if self.term_exceeds_encode_depth(expanded, manager) {
                return (SolverResult::Unknown, Vec::new());
            }
            match manager.get(expanded).map(|t| &t.kind) {
                Some(TermKind::True) => continue,
                Some(TermKind::False) => return (SolverResult::Unsat, vec![idx]),
                _ => {}
            }
            let lit = self.encode(expanded, manager);
            self.add_arith_diseq_split(expanded, manager);
            encoded_assumps.push((idx, lit));
            sat_lits.push(lit);
            freeze_vars.push(lit.var());
        }
        if !freeze_vars.is_empty() {
            self.sat.freeze_theory_vars(freeze_vars);
        }

        if self.arith_defs_incomplete(manager) {
            self.instantiate_arith_axioms(manager);
        }
        if self.arith_atoms_need_theory(manager) {
            return (SolverResult::Unknown, Vec::new());
        }

        #[cfg(feature = "std")]
        let deadline = self.budget.check_deadline;
        let mut state = CoreSolvingState {
            mbqi_iteration: 0,
            unproductive_mbqi_streak: 0,
            insts_before: self.mbqi.stats().total_instantiations,
            theory_refinement_rounds: 0,
            bv_pending_rounds: 0,
        };
        let mut arith_def_rounds = 0usize;

        loop {
            #[cfg(feature = "std")]
            if let Some(d) = deadline
                && nixie_time::Instant::now() >= d
            {
                return (SolverResult::Unknown, Vec::new());
            }

            let round = self.run_cdcl_t_round(manager, false, false, Some(&sat_lits));
            match round.sat_result {
                SatResult::Unsat => {
                    let verdict = self.finalize_unsat_outcome();
                    if verdict != SolverResult::Unsat {
                        return (verdict, Vec::new());
                    }
                    let core_indices: Vec<usize> = match round.core_lits {
                        Some(core_lits) => {
                            let mut indices: Vec<usize> = Vec::with_capacity(core_lits.len());
                            for cl in core_lits {
                                if let Some(&(idx, _)) =
                                    encoded_assumps.iter().find(|&&(_, l)| l == cl)
                                {
                                    indices.push(idx);
                                }
                            }
                            indices.sort_unstable();
                            indices.dedup();
                            indices
                        }
                        None => (0..assumptions.len()).collect(),
                    };
                    return (SolverResult::Unsat, core_indices);
                }
                SatResult::Unknown => {
                    return (SolverResult::Unknown, Vec::new());
                }
                SatResult::Sat => {
                    if let Some(action) = self.handle_lia_branch_refinement(
                        manager,
                        round.resource_exhausted,
                        round.may_branch_round,
                    ) {
                        match action {
                            RoundAction::Continue => continue,
                            RoundAction::Done(res) => return (res, Vec::new()),
                        }
                    }

                    if let Some(action) =
                        self.handle_theory_refinements(manager, &mut state, round.arrangement_pairs)
                    {
                        match action {
                            RoundAction::Continue => continue,
                            RoundAction::Done(res) => return (res, Vec::new()),
                        }
                    }

                    match self.finalize_qf_sat(manager, &mut state, round.colocated_split_pairs) {
                        RoundAction::Continue => continue,
                        RoundAction::Done(SolverResult::Sat) => {
                            if self.arith_defs_incomplete(manager) && arith_def_rounds < 4 {
                                let before = self.arith_enc.axioms.arith_defined_terms.len();
                                self.instantiate_arith_axioms(manager);
                                if self.arith_enc.axioms.arith_defined_terms.len() > before {
                                    arith_def_rounds += 1;
                                    self.rebase_theory_state(RebaseReason::Round);
                                    continue;
                                }
                            }
                            self.recover_ground_model_definitions(manager);
                            let refutes = self.model_refutes_terms(assumptions, manager);
                            if self.asserted.encode_depth_exceeded
                                || self.arith_defs_incomplete(manager)
                                || refutes != model_eval::ModelRefutation::No
                            {
                                self.outcome.model = None;
                                return (SolverResult::Unknown, Vec::new());
                            }
                            return (SolverResult::Sat, Vec::new());
                        }
                        RoundAction::Done(res) => return (res, Vec::new()),
                    }
                }
            }
        }
    }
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
        nixie_core::stack_guard!(false);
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
    pub(crate) fn nl_algebraic_values(
        &self,
    ) -> &FxHashMap<TermId, nixie_theories::nl_witness::NlWitnessValue> {
        &self.outcome.nl_algebraic_values
    }

    /// One constant's exact algebraic value, if the side-channel pins it.
    #[must_use]
    pub(crate) fn nl_algebraic_value(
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
        nixie_core::stack_guard!(Ok(SolverResult::Unknown));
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
