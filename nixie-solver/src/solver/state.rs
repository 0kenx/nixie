//! The orchestrator's state, by concern (ADR 0029, ADR 0030).
//!
//! `Solver` is the CDCL(T) loop's state; what a pass, a routing decision or
//! a theory's bookkeeping keeps between calls is a component here, stored
//! once in `Solver` under the name of its concern. A field joins the
//! component that owns it, never the parent; a component that grows past
//! forty fields is two components.

use super::*;

/// The asserted goal: the logic, the assertion stack and what was derived from it for certification.
#[derive(Debug)]
pub(crate) struct Asserted {
    /// Current logic
    pub(crate) logic: Option<String>,
    /// Assertions
    pub(crate) assertions: Vec<TermId>,
    /// Nullary `define-fun` equations `(= name body)` (script order).  They
    /// are *not* real assertions – the parser inlines every use of `name`,
    /// so the equation is definitionally satisfiable and asserting it ran
    /// the full per-assert encode/blast pipeline over every chained body
    /// (quadratic on macro-heavy inputs).  [`Self::bv_preprocess_assertions`]
    /// seeds them into its working set so `solve_equations` substitutes the
    /// definitions exactly as the historical asserted form did – keeping
    /// bodies short for the cascade (the `challenge/integerOverflow` class:
    /// an inlined `sign_extend` is a concat tree the cascade cannot fold,
    /// the named definition substitutes in one step) – while nothing
    /// downstream ever encodes or blasts them.
    pub(super) define_fun_equations: Vec<TermId>,
    /// Untouched caller assertions used only by the independent certificate gate.
    pub(super) certificate_assertions: Vec<TermId>,
    /// Named assertions for unsat core tracking
    pub(crate) named_assertions: Vec<NamedAssertion>,
    /// Track if we've asserted False (for immediate unsat)
    pub(super) has_false_assertion: bool,
    /// Set to `true` when `encode` aborted a branch because the term nesting
    /// depth exceeded [`ENCODE_DEPTH_LIMIT`].  A truncated encoding leaves the
    /// affected sub-formula under-constrained, so the solver must answer
    /// `Unknown` rather than trust a model built over an incomplete encoding.
    pub(super) encode_depth_exceeded: bool,
    /// Static formula features collected from `self.assertions` at the start of
    /// the most recent [`Solver::check_core`] – the nixie port of Z3's
    /// `ast/static_features`.  `None` before the first check (or after the goal
    /// changed via [`Solver::invalidate_results`]); feature-driven knob
    /// decisions (VSIDS, the difference-logic bound-propagation family) re-read
    /// it on every check.  See [`self::static_features`].
    pub(super) last_features: Option<StaticFeatures>,
}

impl Asserted {
    /// Reuse the goal walk until the assertion stack changes.
    pub(super) fn features(&mut self, manager: &TermManager) -> &StaticFeatures {
        self.last_features
            .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions))
    }

    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.assertions.clear();
        self.define_fun_equations.clear();
        self.certificate_assertions.clear();
        self.named_assertions.clear();
        self.logic = None;
        self.has_false_assertion = false;
        self.encode_depth_exceeded = false;
    }
}

/// The scope stack and its undo journal.
#[derive(Debug)]
pub(crate) struct Scopes {
    /// Context stack for push/pop
    pub(crate) context_stack: Vec<ContextState>,
    /// Trail of operations for efficient undo
    pub(crate) trail: Vec<TrailOp>,
    /// Tracking which literals have been processed by theories
    pub(super) theory_processed_up_to: usize,
    /// The root trail's length at the previous check's entry (issue #102's
    /// old/new split of the replayed literals).
    pub(super) last_entry_root_literals: usize,
}

impl Scopes {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.context_stack.clear();
        self.trail.clear();
        self.theory_processed_up_to = 0;
        self.last_entry_root_literals = 0;
    }
}

/// The Boolean abstraction: which SAT variable stands for which term and constraint.
#[derive(Debug)]
pub(crate) struct Atoms {
    /// Shared "decide these first" queue for opt-in domain-first branching
    /// (`SolverConfig::enable_domain_first_branching`). Populated by
    /// `push_branch_priority`; read by the SAT engine's external branching
    /// heuristic when installed.
    pub(super) branch_priority: branch_priority::PriorityQueue,
    /// Term to SAT variable mapping
    pub(crate) term_to_var: FxHashMap<TermId, Var>,
    /// SAT variable to term mapping
    pub(crate) var_to_term: Vec<TermId>,
    /// SAT variable to theory constraint mapping
    pub(crate) var_to_constraint: FxHashMap<Var, Constraint>,
    /// Append-only journal of first-time constraint registrations, in
    /// registration order, driving the unified link pass's incremental
    /// constraint sweep (see `collect_unified_constraint_atoms`): the sweep
    /// keeps a cursor and only examines entries it has not seen in the
    /// current generation, so per-assertion and per-check-round cost is
    /// O(new constraints) instead of O(all encoded constraints).  Sound
    /// because a generation admits no user scopes (`var_to_constraint` is
    /// append-only within one), and `is_bv`/`var_to_term` verdicts never
    /// change retroactively; the cursor resets when a generation ends.
    pub(super) constraint_sweep_pending: Vec<(Var, Constraint)>,
    /// How far into `constraint_sweep_pending` the current generation's
    /// sweeps have progressed.
    pub(super) constraint_sweep_cursor: usize,
    /// SAT variable to parsed arithmetic constraint mapping
    pub(crate) var_to_parsed_arith: FxHashMap<Var, ParsedArithConstraint>,
    /// `reason term → atom var` over `var_to_parsed_arith`, the cache behind
    /// the arithmetic row-propagation arm and its census (`TheoryManager::
    /// reason_to_var`). The solver owns it, so two solvers on one thread
    /// never share it; its key is the table's length, and every retraction
    /// of the table (`scope.rs`) marks it dirty, because a pop that re-asserts
    /// to the same length leaves a different table.
    pub(super) aprop_reason_to_var: core::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
    /// Polarity tracking for optimization
    pub(super) polarities: FxHashMap<TermId, Polarity>,
    /// Whether polarity-aware encoding is enabled
    pub(super) polarity_aware: bool,
    /// Whether theory-aware branching is enabled
    pub(super) theory_aware_branching: bool,
    /// Set of compound term ids whose theory-variable sub-graph has been fully
    /// traversed by `track_theory_vars`.  Avoids redundant O(depth) re-walks
    /// when the same sub-expression appears in multiple parent constraints.
    pub(super) tracked_compound_terms: FxHashSet<TermId>,
    /// Tseitin-encoding memo: term id -> (literal returned by `encode_depth`,
    /// polarity the term's clauses were emitted under).
    ///
    /// `get_or_create_var` caches only the SAT *variable*; without this map the
    /// encoder re-descends into every occurrence of a shared sub-term, which is
    /// exponential on a hash-consed DAG (each level referencing the previous
    /// twice gives `2^n` re-encodes and `2^n` duplicate clauses).
    ///
    /// The polarity component exists because `And`/`Or` are the only arms whose
    /// emitted clauses depend on more than the term itself: under
    /// `polarity_aware` they emit just one implication direction.  A hit is
    /// therefore only valid when the cached polarity covers the one the arm
    /// would use now (`Both` covers everything).  `collect_polarities` only
    /// ever *widens* a term's polarity, so on a widening miss the term is
    /// re-encoded – emitting the missing direction (plus harmless duplicates
    /// of the old one) – and the entry settles at `Both`.  Every other arm's
    /// clause set is polarity-independent, so those entries are stored as
    /// `Both` directly.
    ///
    /// Lifetime: every write is journalled as
    /// [`TrailOp::EncodedTermAdded`](super::solver::trail::TrailOp), so `pop`
    /// retracts exactly the entries whose clauses the matching `sat.pop()`
    /// retracts and keeps the ones written at an outer level (whose clauses
    /// survive).  Cleared wholesale only by `reset`.
    pub(crate) encoded_terms: FxHashMap<TermId, (Lit, Polarity)>,
}

impl Atoms {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.term_to_var.clear();
        self.var_to_term.clear();
        self.var_to_constraint.clear();
        self.var_to_parsed_arith.clear();
        self.polarities.clear();
        self.tracked_compound_terms.clear();
        self.encoded_terms.clear();
    }
}

/// What the last check produced, and the verdict cache over it.
#[derive(Debug)]
pub(crate) struct Outcome {
    /// Model (if sat)
    pub(crate) model: Option<Model>,
    /// Unsat core (if unsat)
    pub(crate) unsat_core: Option<UnsatCore>,
    /// Why certified mode declined the most recent candidate verdict.
    pub(super) certification_failure: Option<String>,
    /// Whether to produce unsat cores
    pub(super) produce_unsat_cores: bool,
    /// The last `Sat` verdict was a δ-satisfiability witness of the
    /// transcendental theory (the CLI prints `delta-sat` for it).
    pub(super) trans_delta_sat: bool,
    /// Test-only: the SAT clause count sampled at each MBQI **round boundary**
    /// this solver has crossed since it was created, cumulative over every
    /// `check`.
    ///
    /// A round boundary is the one place the quantifier loop re-enters the
    /// search: it encodes the round's instantiation / e-matching lemmas, calls
    /// [`Self::rebase_theory_state`] and builds a fresh `TheoryManager`.  Both
    /// facts a "repeated `check-sat` costs no clauses" claim needs are in this
    /// one vector – `len()` says how many boundaries were crossed (a plateau
    /// measured over calls that cross none measures nothing), and the values say
    /// what each crossing cost.  See `solver::scope_rebase_tests`.
    #[cfg(test)]
    pub(super) mbqi_round_clauses: Vec<usize>,
    /// Clauses the function-collision repair of [`Self::check`] asserted,
    /// cumulative over `check`s like the log above: a test that reads the
    /// cost of MBQI rounds alone subtracts them (`solver::scope_rebase_tests`).
    #[cfg(test)]
    pub(super) collision_repair_clauses: usize,
    /// The SAT clause count at the end of every search [`Self::check`] ran,
    /// cumulative over `check`s like the log above: a check that re-solved a
    /// non-functional candidate ran two, and a test that reads what the MBQI
    /// rounds of *a* search cost reads the first (`solver::scope_rebase_tests`).
    #[cfg(test)]
    pub(super) search_end_clauses: Vec<usize>,
    /// The most recent [`Self::check`]'s verdict, with the goal fingerprint it
    /// was computed from; see [`verdict_cache`].  Dropped by
    /// [`Self::invalidate_results`], the same hook that drops `model`.
    pub(super) last_check: Option<(GoalFingerprint, SolverResult)>,
    /// Monotone counter of *settings* changes – see [`Self::settings_changed`].
    ///
    /// Bumped by every mutator of something a [`Self::check`] reads that is not
    /// the assertion stack (the logic, the SAT engine's random seed, the
    /// configuration, the unsat-core and branching switches), and carried in the
    /// goal fingerprint so a cached verdict cannot survive one of them.
    pub(super) settings_epoch: u64,
    /// How many refuted candidate models have been excluded by
    /// [`model_blocking::Solver::block_refuted_model`] at the *current*
    /// context scope, and equivalently how many model-blocking clauses are
    /// live in the SAT database.
    ///
    /// Deliberately **not** per-search (unlike `case_split_rounds`): the
    /// clauses are permanent in `self.sat` until `Solver::pop` retracts them
    /// with `self.sat.pop()`, so a counter reset at `check_core` entry would
    /// let a second `check` report `Unsat` off a database still restricted by
    /// the first one's blocking clauses – a wrong `unsat`, strictly worse than
    /// the spurious `Unknown` the whole mechanism exists to remove.  It is
    /// snapshotted in [`trail::ContextState`] (restored by `pop` in lockstep
    /// with `sat.pop()`), zeroed only by `Solver::reset`, and never touched by
    /// `invalidate_results`.
    ///
    /// Nonzero means "the search space is restricted": see
    /// [`Solver::blocking_clauses_present`].
    pub(super) model_blocking_active: usize,
    /// Blocking clauses added for `Unrepresentable` refutations (the
    /// evaluator's width limit – not a certified-bad exclusion).
    /// Snapshot in `ContextState` in lockstep with
    /// `model_blocking_active`, so a `pop` retracting the clauses
    /// retracts the count.  While nonzero, the `Unsat`-after-blocking
    /// downgrade stays in force (upstream #40); at zero, every live
    /// block excludes only provable assertion-violators and an `Unsat`
    /// over them is a genuine `Unsat`.
    pub(super) model_blocks_nongenuine: usize,
    /// Exact model values for the nonlinear-real variables that [`Model`]
    /// cannot hold – the `(get-model)` side-channel for algebraic witnesses
    /// (`√2`-style values with no rational form). Populated ONLY all-or-nothing
    /// and only by a real cell decomposition's `Sat` (see `check_nlsat`);
    /// cleared on entry to every nonlinear dispatch and invalidated by
    /// `invalidate_results` with the rest of the last check's state.
    pub(super) nl_algebraic_values: FxHashMap<TermId, nixie_theories::nl_witness::NlWitnessValue>,
    /// Test-only event log: one entry per ground candidate model, recording
    /// whether `self.model` was still populated when `check_core` reached the
    /// case-split / array-axiom repair paths.
    ///
    /// The repairs read the candidate model to decide what needs repairing
    /// (`instantiate_array_axioms` reads it to skip axiom instances the
    /// candidate already satisfies), and the refutation gate used to run
    /// *before* them and clear it. Nothing observable from outside
    /// distinguishes "the repairs ran on a live model" from "the repairs ran
    /// on `None` and degenerated into eager instantiation", so the ordering
    /// is pinned here instead. (Upstream #40.)
    #[cfg(test)]
    pub(super) repair_paths_saw_model: Vec<bool>,
}

impl Outcome {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        // The database (and every blocking clause in it) is gone with the
        // `sat.reset()` above.
        self.model_blocking_active = 0;
    }
}

/// The running check's deadline and conflict ceiling, and the caller's
/// handle on the check – an interrupt flag and a poll hook.
#[derive(Debug)]
pub(crate) struct CheckBudget {
    pub(super) check_deadline: Option<nixie_time::Instant>,
    pub(super) check_theory_conflict_ceiling: u64,
    /// The caller's interrupt flag ([`crate::Context::set_interrupt`]). A
    /// raised flag ends the check with `Unknown` wherever the deadline is
    /// read: the main search, the theory callbacks and the embedded
    /// bit-vector solves.
    pub(super) interrupt: Option<Arc<core::sync::atomic::AtomicBool>>,
    /// The caller's poll hook ([`crate::Context::set_search_poll`]), armed on
    /// the main search with the flag.
    pub(super) poll: Option<SearchPoll>,
}

/// Quantifier bookkeeping beside the instantiation engines.
#[derive(Debug)]
pub(crate) struct QuantState {
    /// Whether the formula contains quantifiers
    pub(super) has_quantifiers: bool,
    /// Whether some quantifier in the assertion set has **no owning engine**.
    ///
    /// A quantifier behind a polarity boundary (an `or` branch, an `ite`
    /// arm, a Bool `=` operand, or a negation this solver did not rewrite
    /// away) is neither registered with MBQI/E-matching nor eliminated by
    /// Skolemization, and the Tseitin encoder binds it to a *free* Boolean.
    /// Any `sat` verdict that reasons only about the *registered* quantifiers
    /// would silently drop that assertion's semantics – the funcprobs/U48 and
    /// `¬∃z. z ≥ 0` false-`sat`s.  The `Satisfied`/`NoQuantifiers` exits must
    /// consult this flag (and independently certify the candidate model)
    /// before answering `sat`.
    ///
    /// Scope-consistent like `has_quantifiers`: snapshotted by `push`,
    /// restored by `pop` (see [`ContextState`](super::trail::ContextState)),
    /// cleared by `reset`.
    pub(super) unowned_quantifier_seen: bool,
    /// Next unused Skolem symbol id.
    ///
    /// Skolem symbols are named positionally (`sk!N` / `skf!N`) and names are
    /// interned, so two [`SkolemizationContext`](crate::skolemization::SkolemizationContext)s
    /// that both start at zero mint the *same* symbols.  Reusing one witness
    /// symbol for two unrelated existentials strengthens the assertion set and
    /// can turn a satisfiable problem unsatisfiable, so every Skolemization the
    /// solver performs threads this monotone counter (never reset by `pop`: a
    /// popped symbol's name must not come back attached to a different
    /// existential).
    pub(super) next_skolem_id: u64,
    /// Function symbols that appear inside an asserted quantifier (the body or
    /// a trigger of a `forall`/`exists`). `purify_numeric_uf_args` skips
    /// abstracting the numeric arguments of any function in this set, so a
    /// quantified goal's ground pins (`(= (g 0) 10)`) reach MBQI / model-
    /// certification as clean `Eq` nodes rather than the mangled
    /// `And(g v 10, v 0)` the certifier cannot certify. Per-function (not
    /// global) so an *unrelated* quantifier over `g` does not suppress `f`'s
    /// purification. Also marks interfaces owned by quantifier completion.
    /// Snapshotted on push and restored on pop: a stale owner would suppress
    /// ground finite-domain checking after its quantifier has been retracted.
    pub(super) quantifier_uf_funcs: FxHashSet<nixie_core::interner::Spur>,
    /// Numeric-argument purification proxies: maps each abstracted numeric
    /// argument term to its fresh proxy variable (`(f 3)` -> `(f v)` records
    /// `3 -> v`). Used by `eval_in_model` so `(get-value ((f 3)))` resolves the
    /// original application to its purified twin's model value instead of
    /// echoing it (pr30: purification_preserves_get_value_on_original_application).
    /// Accumulates across `assert`s; a stale entry only makes eval try a proxy
    /// that is no longer asserted (harmless – eval falls back to the original).
    pub(crate) numarg_proxies: FxHashMap<TermId, TermId>,
    /// Ground array/datatype roots introduced by assertion encoding and quantifier
    /// instances. Rolled back with the clauses that reference them.
    pub(super) ground_instance_roots: FxHashSet<TermId>,
    /// Scope-local rewrites of quantified ground instances and their definitions.
    pub(super) prepared_ground_instances: FxHashMap<(TermId, bool), TermId>,
}

impl QuantState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.has_quantifiers = false;
        self.quantifier_uf_funcs.clear();
        self.numarg_proxies.clear();
        self.unowned_quantifier_seen = false;
        self.ground_instance_roots.clear();
        self.prepared_ground_instances.clear();
    }
}

/// `distinct` constraints and the equality splits the encoder owes.
#[derive(Debug)]
pub(crate) struct DistinctState {
    /// Next unused id pair for the large-`distinct` injective-map encoding
    /// (`encode_distinct_injective`): the low half feeds fresh symbol names
    /// (`!nixie!dist-*!N`), the high half feeds e-graph distinctness ids for the
    /// encoding's `distinct-elems` constants (`EufSolver::declare_value_const`).
    ///
    /// Monotone and never reset by `pop`, for the same reason as
    /// `next_skolem_id`: a popped encoding's constants must not come back
    /// attached to a different distinctness class, and re-encoding the *same*
    /// `Distinct` term after a pop must not mint a second, incompatible family
    /// (the fresh names derive from this counter, so each encoding pass gets
    /// its own).
    pub(super) next_distinct_id: u64,
    /// A large-`distinct` injective-map encoding is live in the clause set.
    /// Enables the theory layer's co-located care-split proposals (see
    /// `TheoryManager::nelson_oppen_combine`) – gated so no other input
    /// family's search trajectory changes.
    pub(super) has_injective_distinct: bool,
    /// `(result term, arguments)` of every successful injective-map
    /// `distinct` encoding, for the post-model honesty gate
    /// ([`Self::injective_distinct_collisions`]): a candidate `Sat` model in
    /// which a `distinct` term is **true** must give its Int/Real-sorted
    /// arguments pairwise-distinct values, or the verdict is downgraded to
    /// `Unknown` rather than risk a false `Sat` (the certificate gate cannot
    /// do this – it deliberately treats `Distinct` as undetermined).  The
    /// result term is carried precisely so a model that makes the
    /// `distinct` *false* – a perfectly legitimate collision – is not
    /// gated (found by the negated-`distinct` regression tests).
    pub(super) injective_distinct_specs: Vec<(TermId, Vec<TermId>)>,
    /// Pairs whose co-located trichotomy clause was emitted by
    /// [`Self::refine_colocated_splits`] (dedup across rounds; retracted by
    /// `pop` together with its clause via `TrailOp::ColocatedSplitPairAdded`).
    pub(super) colocated_split_done: FxHashSet<(TermId, TermId)>,
    /// `(= t_i t_j)` atoms already carrying a `¬distinct ∨ ¬atom` guard
    /// clause (the distinct-semantics companion pass of the array
    /// refinement), trail-journalled
    /// (`TrailOp::DistinctGuardClauseAdded`).
    pub(super) distinct_guard_clauses: FxHashSet<TermId>,
    /// Soft co-located split rounds used over this solver's lifetime
    /// (capped; see `refine_colocated_splits`).  Monotone, mirroring
    /// `arrangement_rounds`: the clauses persist across checks, so the
    /// *dedup set* is what prevents re-emission, and the cap bounds the
    /// lifetime total.
    pub(super) colocated_rounds: u32,
    /// Suppress the numeric-eq trichotomy for equality atoms being encoded
    /// right now (set only around the injective map's A-family units, whose
    /// equalities are level-0 true and whose trichotomy `lt`/`gt` atoms would
    /// be unconstrained decision fodder).
    pub(super) suppress_numeric_eq_trichotomy: bool,
    /// Numeric equality atoms minted *during solving* whose trichotomy clause
    /// is not yet emitted; drained by [`Solver::encode`].
    ///
    /// The assertion spine is covered by
    /// [`Solver::ensure_numeric_equality_splits`], which walks it at the top of
    /// every `check`.  That walk structurally cannot see an atom a *lemma*
    /// creates – a read-over-write index guard, a store-congruence premise, an
    /// MBQI instantiation – because no assertion contains it.  Such an atom
    /// then reached the SAT core with no trichotomy clause, and
    /// `process_constraint`'s negative-`Eq` branch tells EUF and BV but not
    /// arithmetic, so a `false` assignment never became a strict bound: the
    /// tableau stayed free to give the two sides equal values.  That is the
    /// wrong `sat` in
    /// `agent/memory/studies/2026-09-14-array-index-equality-from-arithmetic.md`.
    pub(super) pending_numeric_eq_splits: Vec<(TermId, TermId)>,
    /// Re-entrancy guard for the pending-split drain: `add_arith_trichotomy_clause`
    /// itself calls `encode`, and the outer `while` loop owns the queue.
    pub(super) draining_numeric_eq_splits: bool,
    /// Care-graph split pairs for trailed dedup.
    pub(super) care_split_pairs: FxHashSet<(TermId, TermId)>,
    /// Numeric-equality trichotomy pairs already emitted by
    /// `ensure_numeric_equality_splits`. The trichotomy clauses persist in the
    /// SAT core across `check`s (the core only backtracks to root, it does not
    /// remove base clauses), so re-emitting them every `check` accumulated
    /// duplicates forever (scope_rebase: counts climbed [28,36,44,…]). Dedup
    /// across `check`s here. Accumulates like `care_split_pairs`-style sets;
    /// a stale entry after `pop` only suppresses re-emitting a clause that is
    /// still present (SAT base clauses survive `pop`), so it is sound to leave.
    pub(super) numeric_eq_split_pairs: FxHashSet<(TermId, TermId)>,
    /// Arrangement-split refinement rounds used (see
    /// `refine_arrangement_splits`); capped by `MAX_ARRANGEMENT_ROUNDS`.
    pub(super) arrangement_rounds: u32,
}

impl DistinctState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.distinct_guard_clauses.clear();
        self.care_split_pairs.clear();
    }
}

/// Bit-vector routing: what the goal's bit-vector fragment is and which path owns it.
#[derive(Debug)]
pub(crate) struct BvRouting {
    /// Cross-call memo of terms *proven* blastable for the pure-BV
    /// dispatch fragment (see `dispatch_pure_bv::term_in_blastable_fragment`).
    /// Solver-owned rather than thread-local so two solvers on one thread
    /// (two `Context`s in one Python process, say) never read each other's
    /// TermIds – see the memo's doc there.
    pub(super) blastable_memo: core::cell::RefCell<FxHashSet<TermId>>,
    /// Bitvector terms (for model extraction)
    pub(super) bv_terms: FxHashSet<TermId>,
    /// Whether the formula contains BV ring operations (`bvadd`/`bvsub`/
    /// `bvmul`).  One input to the unified-blasting eligibility gate
    /// ([`bv_unified`]): ring-dominated formulas whose comparisons the
    /// encoder also relaxed into the arithmetic solver keep the lazy path,
    /// mirroring the eager dispatch's routing (see `dispatch_pure_bv`).
    pub(super) has_bv_ring_ops: bool,
    /// Whether the formula contains a `bvmul` at or above the CEGAR
    /// abstraction width (32) – those goals keep the eager dispatch under
    /// stage-4 routing (`bv_dispatch_unified`), because its
    /// abstraction/refinement machinery has no unified-path equivalent.
    pub(super) has_bv_wide_mul: bool,
    /// Free-variable occurrence counts for the elim-uncnstr *deferral*
    /// pre-scan (see `bv_elim_defer_eager_blast`): routing hint only, never
    /// trailed (stale high counts can only disable the deferral, i.e. keep
    /// the default eager blast – the conservative direction, same stance
    /// as `has_bv_wide_mul`).
    pub(super) bv_elim_var_occurrences: FxHashMap<TermId, u32>,
    /// Assertions whose eager circuit linking was deferred by the
    /// elim-uncnstr deferral bet (see `bv_elim_defer_eager_blast`): paid
    /// back by `bv_restore_deferred_circuits` when the dispatch declines.
    /// Routing bookkeeping only, not trailed (a stale entry after `pop` is
    /// re-linked at the next decline – always sound, merely eager).
    pub(super) bv_elim_deferred: Vec<TermId>,
    /// Assertion count at which the stage-4 preprocessing-parity pass last
    /// ran (`usize::MAX` = never); re-runs only when new assertions arrive.
    pub(super) bv_preprocess_at_count: usize,
    /// Unified-path deferred assertions (`NIXIE_BV_DEFER_BLAST=1`): pure-BV
    /// fragment asserts whose clause emission and circuit linking wait for
    /// the next `check`, so the search sees the preprocessor's rewritten
    /// (folded, shareable) forms *instead of* the raw parse-inlined ones.
    /// Flushed raw on any window breaker; flushed rewritten at `check`.
    pub(super) deferred_bv_asserts: Vec<TermId>,
    /// Whether a raw flush of [`Self::deferred_bv_asserts`] is pending (set
    /// by `push`/`pop`, honored by the next assert or check).
    pub(super) deferred_flush_pending: bool,
    /// Eliminations of the deferral-flushed preprocessing (plain + ring):
    /// with the rewritten set as the *only* circuit source, the search's
    /// model leaves eliminated variables at their defaults, and the
    /// `model_refutes_assertions` gate would refute the ORIGINAL assertions
    /// with them – reconstruct from these definitions before validation
    /// (the dispatch path's `bv_reconstruct_eliminations`, same machinery).
    pub(super) deferred_eliminations: Vec<(TermId, TermId)>,
    /// Size of the encoded vocabulary (`var_to_term` + `var_to_constraint`)
    /// when [`Solver::intern_compound_uf_args_into_arith`] last ran.  A
    /// re-check that encoded nothing new skips the repair outright (the
    /// 600-rerun convergence pins in `scope_rebase_tests` re-run the whole
    /// search on identical terms).
    pub(super) last_iface_repair_vocab: usize,
    /// Memoized [`PreprocessOutcome`] of the current assertion set, with the
    /// assertion count it was computed at (see
    /// [`Self::bv_preprocess_assertions`]); cleared on push/pop/reset so a
    /// count can never alias a different assertion set.
    pub(super) bv_preprocess_cache: Option<(
        usize,
        usize,
        crate::solver::bv_preprocess::PreprocessOutcome,
    )>,
    /// Whether a UF application with a BV argument or result has been seen.
    /// Sticky input to the unified-blasting gate: these interfaces need the
    /// explained exchange implemented by the embedded BV bridge.
    pub(super) has_bv_uf_interface: bool,
    /// Whether a **unified BV generation** is active (the BV-circuit
    /// unification campaign, Option A stage 1; see [`bv_unified`]).
    /// Mirrors `BvSolver::is_unified` on the solver side so the rebasing
    /// sites and the assertion path can decide without borrowing the theory
    /// solvers out from under the `TheoryManager`.
    pub(super) bv_unified: bool,
    /// Pending **order-encoding specs** for large `distinct` over BitVec
    /// (Option A stage 2, see `bv_unified`): one per spine-asserted
    /// `distinct` whose arguments are all bit-vectors of one width and
    /// whose arity exceeds the pairwise threshold.  Each spec carries the
    /// argument wires plus the minted pad wires; the unified link pass
    /// builds its bitonic network into the main core (draining the spec),
    /// and any spec still unbuilt at `check` entry falls back to the
    /// pairwise encoding materialised at base scope (the lazy
    /// architecture's behaviour), so a generation that never engaged or
    /// died leaves the term correctly encoded either way.
    pub(super) bv_order_specs: Vec<BvOrderSpec>,
    /// Order-encoding specs whose network was built into the main core
    /// (kept for the equality-guard sweep at `check` entry).
    pub(super) bv_order_built: Vec<BvOrderSpec>,
    /// `(distinct term, eq atom var)` pairs already guarded by
    /// [`bv_unified::Solver::add_order_spec_eq_guards`] (dedup across
    /// checks).
    pub(super) bv_order_guarded: FxHashSet<(TermId, nixie_sat::Var)>,
    /// Whether every assertion so far is inside the eager pure-BV dispatch's
    /// fragment (updated per assertion; any non-BV/Bool content, a user
    /// scope, or a non-blastable shape clears it).  While true, the unified
    /// link pass stays off: the dispatch's single-shot embedded solve is the
    /// better architecture for that fragment, and linking first would
    /// bit-blast every file twice (once into the main core, once into the
    /// dispatch's instance).
    pub(super) all_assertions_bv_fragment: bool,
    /// Whether we've seen arithmetic BV operations (division/remainder)
    /// Used to decide when to run eager BV checking
    pub(super) has_bv_arith_ops: bool,
}

impl BvRouting {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.bv_unified = false;
        self.bv_preprocess_at_count = usize::MAX;
        self.bv_preprocess_cache = None;
        self.deferred_bv_asserts.clear();
        self.deferred_flush_pending = false;
        self.deferred_eliminations.clear();
        self.bv_order_specs.clear();
        self.bv_order_built.clear();
        self.bv_order_guarded.clear();
        self.all_assertions_bv_fragment = true;
        self.has_bv_uf_interface = false;
        self.has_bv_arith_ops = false;
        self.bv_terms.clear();
    }
}

/// The arithmetic encoder's memos, axiom ledgers and case-split bookkeeping.
#[derive(Debug)]
pub(crate) struct ArithEncoding {
    /// Whether some linear constraint was parsed with a too-big `IntConst`
    /// abstracted to a free tableau column (see
    /// `Solver::parse_arith_comparison`).  The abstraction is exact for
    /// refutations and unproven for models, so a `Sat` over it requires the
    /// full-assertion model certification before it may be printed.
    ///
    /// Scope-consistent: snapshotted by `push`, restored by `pop`, cleared
    /// by `reset` – the same contract as `has_quantifiers`.
    pub(super) arith_abstracted_big_const: bool,
    /// Arithmetic terms (Int/Real variables for model extraction)
    pub(super) arith_terms: FxHashSet<TermId>,
    /// Numeric **constants that must be visible to theory combination**, with
    /// their literal values.
    ///
    /// `nelson_oppen_combine`'s arithmetic-to-EUF probe only pairs terms that
    /// are both EUF application arguments *and* arithmetic interface terms. A
    /// constant in an argument position is an application argument but not, on
    /// its own, an interface term – so a pair like `(n, 1)` is never proposed,
    /// the entailed `n = 1` is never derived, and the congruence that rests on
    /// it never fires. Pinning the constant (a tautological `c = c` row,
    /// asserted every round because theory resets wipe encode-time state)
    /// makes it visible and closes that gap.
    ///
    /// Two populations reach here, both from `purify_numeric_uf_args`:
    ///
    /// * constant arguments of a function the per-function gate leaves
    ///   **un-purified** because it appears inside a quantifier – congruence
    ///   then closes `f(y) = f(3)` (the `pr30#3` class);
    /// * constant **array indices** of `select`/`store`, which are pinned
    ///   rather than purified because the array theory matches indices by
    ///   `TermId` – congruence then closes `select(A, n) = select(A, 1)`
    ///   (see `agent/memory/studies/2026-09-14-array-index-entailed-equal-to-a-constant.md`).
    pub(super) interface_const_pins: FxHashMap<TermId, Rational64>,
    /// Grammar-driven arithmetic purification state (QF_ANIA): rewrites
    /// non-polynomial numeric subterms (select, compound, …) under arith
    /// operators into fresh shared vars so NIA sees pure polynomials.
    pub(super) arith_purify: purify_arith::PurifyState,
    /// Cache for parsed arithmetic constraints, keyed by the comparison term id.
    /// `ParsedArithConstraint` is purely structural (depends only on the term graph),
    /// so it is safe to reuse across CDCL backtracks.
    pub(super) arith_parse_cache: FxHashMap<TermId, Option<ParsedArithConstraint>>,
    /// Comparison atoms whose linear parse failed because the folded
    /// constant (or a coefficient) left `Rational64` width mid-walk – a
    /// *structural* fact about the atom, so exactly like
    /// [`Self::arith_parse_cache`] it is never rolled back on `pop`.  Such an
    /// atom carries no linear constraint and must not be trusted as a free
    /// Boolean: `arith_atoms_need_theory` gates every verdict over it to
    /// `Unknown`.  (Construction-time constant folding in `TermManager`
    /// removes the wide-literal cases before a parse ever sees them; this is
    /// the residual class – accumulated sums across nested `Sub`/`Mul`.)
    pub(super) arith_parse_overflow: FxHashSet<TermId>,
    /// `div` / `mod` / numeric-`ite` terms whose defining axioms have already
    /// been asserted (see [`Solver::instantiate_arith_axioms`]).  The linear
    /// solver treats those terms as opaque atoms, so this set is what tells the
    /// honesty gate whether an atom's meaning is actually present: an atom
    /// mentioning a term that is *not* in here has no theory semantics and
    /// `check` must answer `Unknown`.
    pub(super) arith_defined_terms: FxHashSet<TermId>,
    /// Whether the *current* check's verdict came from the nonlinear
    /// dispatcher (`dispatch_nl_solver` / `dispatch_ff_solver`), which
    /// encodes the arithmetic terms the linear CDCL(T) path cannot
    /// axiomatize (symbolic-divisor division, nonlinear products) as exact
    /// polynomial constraints. The `arith_defs_incomplete` honesty gate
    /// exists for the *linear* path – an undefined term there is a free
    /// Boolean – and must not veto a verdict from the engine that decided
    /// exactly those terms. Cleared at every `check_core` entry.
    pub(super) nl_dispatch_answered: bool,
    /// The transcendental (delta-ICP) dispatcher answered THIS check: its
    /// verdicts rest on its own interval arithmetic over the original
    /// assertions, so the linear-layer honesty gates that would otherwise
    /// downgrade a `Sat` (unparseable atoms, big-const abstraction) do not
    /// apply to it.  See `check_trans`.
    pub(super) trans_dispatch_answered: bool,
    /// z3-style triangle-axiom pairs `(ite-result term, const)` already
    /// asserted (see [`Solver::axiomatize_arith_constant_equalities`]).
    /// Trailed so the axiomatization is idempotent across repeated `check`s on
    /// an unchanged goal yet re-runs for a pair whose clauses a `pop` retracted.
    pub(super) arith_const_axiom_pairs: FxHashSet<(TermId, i64)>,
    /// Terms that the *current* assertion stack pins to a concrete integer,
    /// i.e. `t` appears in some top-level `(assert (= t <literal>))`.
    ///
    /// Consumed by [`Solver::finite_expand_assertion`] so that a quantifier
    /// guard such as `(< i n)` counts as a concrete bound once `(= n 5)` has
    /// been asserted.  Every entry is a consequence of the live assertion set,
    /// so substituting it preserves both `sat` and `unsat`.
    ///
    /// Folded in incrementally (see `entailed_int_consts_upto`) to keep the
    /// scan linear in the number of assertions over a whole run instead of
    /// quadratic, and dropped wholesale by `pop` – an entry justified by a
    /// retracted assertion must never survive it.
    pub(super) entailed_int_consts: FxHashMap<TermId, num_bigint::BigInt>,
    /// How many entries of `assertions` have been folded into
    /// `entailed_int_consts`.  Reset to `0` by `pop`, which invalidates the
    /// whole map.
    pub(super) entailed_int_consts_upto: usize,
    /// Terms already given an explicit integer case-split lemma during the
    /// current `check`, so we never re-split the same term.  Deduplication
    /// makes the in-loop non-convex-LIA refinement terminate (see
    /// [`Solver::refine_int_case_split`]).
    pub(super) case_split_terms: FxHashSet<TermId>,

    /// Minted CDCL-visible LIA branch atoms (`(>= form k)`, the item-96
    /// channel – see the `LiaBranchRequest` type in the arithmetic solver).
    /// Memo: an already-minted atom is never re-minted (the term is
    /// hash-consed, so the same (form, k) request lands here twice at
    /// most).  The atoms are ordinary Boolean atoms in the SAT database,
    /// permanent for the search like every learned clause.
    pub(super) lia_branch_atoms: FxHashSet<TermId>,
    /// Reset-and-re-solve rounds spent minting LIA branch atoms within the
    /// current `check` (bounded so a pathological walk cannot loop the
    /// channel forever; budget out ⇒ the honest `Unknown` the
    /// `resource_exhausted` gate already owns).
    pub(super) lia_branch_rounds: u32,
    /// Number of reset-and-re-solve refinement rounds spent on integer
    /// case-splitting within the current `check`.  Capped by
    /// [`MAX_CASE_SPLIT_ROUNDS`] in `int_case_split`.
    pub(super) case_split_rounds: u32,
    /// `collect_int_uf_args`'s kept scan (see `int_case_split`): the roots
    /// visited and the answer they gave.  A pure function of terms and of
    /// the root list, so it is never rolled back: a root list that does not
    /// extend the kept one rebuilds.
    pub(super) int_uf_args: super::int_case_split::IntUfArgsScan,
}

impl ArithEncoding {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.arith_abstracted_big_const = false;
        self.interface_const_pins.clear();
        self.arith_terms.clear();
        self.arith_parse_cache.clear();
        self.arith_defined_terms.clear();
        self.arith_const_axiom_pairs.clear();
        // The assertions that entailed these constants are gone; a survivor
        // would license a finite-range expansion the new formula never asserts.
        self.entailed_int_consts.clear();
        self.entailed_int_consts_upto = 0;
        self.case_split_terms.clear();
        self.case_split_rounds = 0;
        self.int_uf_args.scan.clear();
        self.int_uf_args.seen.clear();
        self.int_uf_args.out.clear();
    }
}

/// `ite` definitions and the table-lookup shapes recognised over them.
#[derive(Debug)]
pub(crate) struct IteTables {
    /// Fresh constants introduced by `eliminate_nonbool_ite` to stand for
    /// non-Bool `ite` subterms (named `__nixie_ite_*`).  These are the terms
    /// whose value is fixed by an `ite` side-condition equality and that must
    /// merge with their constant value in EUF for congruence closure to reduce
    /// nested UF chains (the EufLaArithmetic/hard family).  Tracked so the
    /// z3-style triangle axiomatization can target exactly them, keeping the
    /// added boolean structure small.
    pub(crate) ite_result_terms: FxHashSet<TermId>,
    /// How many set-sorted `ite`s `eliminate_nonbool_ite` has turned into
    /// a variable with two conditional equalities, over the solver's life.
    /// Those equalities are new atoms the set reduction never saw (it runs
    /// before the mux pass), so the assertion path re-runs the reduction
    /// when this moves ([`super::encode::assert`]`::` the second survey).
    pub(crate) set_ites_eliminated: usize,
    /// Definitions of those same fresh `__nixie_ite_*` constants (recorded
    /// by `eliminate_nonbool_ite`): variable → `(cond, then-branch,
    /// else-branch)`, branches already substituted.  Consumed by
    /// [`Solver::derive_parity_lemmas`] to evaluate a column's two-phase
    /// image (its value under `cond` true / false) exactly.  Entries are
    /// keyed by hash-consed `TermId`s and written idempotently (the same
    /// `ite` term always maps to the same fresh variable), so the map may
    /// safely outlive the scope that created an entry: a stale entry is
    /// only ever consulted for variables that occur in the *current*
    /// assertions, and those re-created after a `pop` re-insert the same
    /// key with the same definition.  Cleared on `reset`.
    pub(super) ite_defs: FxHashMap<TermId, parity_lemma::IteDef>,
    /// Index terms of equality-`ite` lookup tables flattened by
    /// [`Solver::flatten_eq_ite_tables`].  Used for eager finite-domain case
    /// splits so CDCL pins `(= idx k)` and table covering clauses unit-propagate.
    pub(super) table_index_terms: FxHashSet<TermId>,
    /// Domain case-split equalities for table indices: `idx → [(k, lit(= idx k))]`
    /// in ascending `k` order.  Built by [`Solver::eager_table_index_case_split`]
    /// and used to boolean-link comparison atoms (`>`, `>=`, …) so nested ite
    /// guards like `(> j0 0)` unit-propagate once a domain value is chosen.
    pub(super) table_index_domain_eqs: FxHashMap<TermId, Vec<(i64, nixie_sat::Lit)>>,
    /// Terms known to be 0/1-valued (flattened binary tables + folds).
    pub(super) zero_one_terms: FxHashSet<TermId>,
    /// Union of equality-ite keys seen for each table index (for domain split
    /// when only a one-sided bound is asserted).
    pub(super) table_index_keys: FxHashMap<TermId, Vec<i64>>,
    /// Unit equality aliases from nullary define-fun (`(= name body)`): map both
    /// sides to the named variable so bounds on `name` apply to inlined `body`
    /// table indices (EM inlines Discord's body at parse time).
    pub(super) unit_eq_rep: FxHashMap<TermId, TermId>,
    /// Heuristic score for domain value `k` of table index `idx`: sum of
    /// absolute constant payloads at that key across flattened tables.  Used to
    /// VSIDS-bump high-value domain equalities first (e.g. R9-heavy indices).
    pub(super) table_index_key_score: FxHashMap<TermId, FxHashMap<i64, i64>>,
    /// Flattened table results known to be 0/1-valued (for cheap result domain
    /// split + comparison linking so `(> r 0)` unit-props when `r` is fixed).
    pub(super) binary_table_results: FxHashSet<TermId>,
}

impl IteTables {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.ite_result_terms.clear();
        self.ite_defs.clear();
        self.table_index_terms.clear();
        self.table_index_domain_eqs.clear();
        self.zero_one_terms.clear();
        self.table_index_keys.clear();
        self.unit_eq_rep.clear();
        self.table_index_key_score.clear();
        self.binary_table_results.clear();
    }
}

/// The mod-2 lemma pass's rows and ledger.
#[derive(Debug)]
pub(crate) struct ParityState {
    /// Monotone counter bumped on every user-level mutation that can change
    /// the parity-lemma basis (`assert` / `assert_named` / `pop`).  The
    /// derivation in [`Solver::derive_parity_lemmas`] runs at the next
    /// `check_core` entry after a bump – never per theory check (the
    /// measured failure mode; see
    /// `agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).
    pub(super) parity_generation: u64,
    /// Value of [`Solver::parity_generation`] at the last derivation.
    pub(super) parity_last_derived: u64,
    /// Integer-equality rows harvested from the assertions, scoped by the
    /// trail (`TrailOp::ParityScanAdded`).
    pub(super) parity_rows: Vec<parity_lemma::ParityRow>,
    /// Number of assertions already harvested into
    /// [`Solver::parity_rows`]; restored by the same trail op on `pop`.
    pub(super) parity_watermark: usize,
    /// Ground xor lemmas already emitted (hash-consed term ids), scoped by
    /// the trail (`TrailOp::ParityLemmaAdded`) in lockstep with the SAT
    /// clauses `pop` retracts.
    pub(super) parity_lemmas: FxHashSet<TermId>,
}

impl ParityState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.parity_generation = self.parity_generation.wrapping_add(1);
        self.parity_last_derived = self.parity_generation;
        self.parity_rows.clear();
        self.parity_watermark = 0;
        self.parity_lemmas.clear();
    }
}

/// Floating point: the fold lemmas and the ground scan's cache.
#[derive(Debug)]
pub(crate) struct FpState {
    /// Ground FP fold lemmas already emitted (hash-consed term ids), scoped
    /// by the trail (`TrailOp::FpFoldLemmaAdded`) in lockstep with the SAT
    /// clauses `pop` retracts (see `solver/fp_fold.rs`).
    pub(super) fp_fold_lemmas: FxHashSet<TermId>,
    /// Per-`check` flags for the FP fold fall-through (see the FP honesty
    /// gate in `check_core`): fold clauses were asserted this check, so the
    /// gate defers to the search (`fp_fold_pending`) and any `Sat` the
    /// search returns must first survive `try_fp_model_sat`
    /// (`fp_fold_verify`).  Both reset at `check_core` entry.
    pub(super) fp_fold_pending: bool,
    pub(super) fp_fold_verify: bool,
    /// Cache for FP constraint checking results.
    pub(super) fp_constraint_cache: FxHashMap<TermId, FpConstraintData>,
}

impl FpState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.fp_constraint_cache.clear();
    }
}

/// Arrays: the structure seen, the axiom ledger and the certified completion.
#[derive(Debug)]
pub(crate) struct ArrayState {
    /// Set to `true` when any array `select`/`store` operation is encoded.  Gates
    /// the lazy array-axiom instantiation refinement (see
    /// [`Solver::instantiate_array_axioms`]) so non-array problems pay no cost.
    pub(super) has_array_ops: bool,
    /// Per-solver memo of terms *proven* free of array operations
    /// (`Select`/`Store`/`array_sorted`), so `mark_array_ops`'s per-assert
    /// walk skips proven subtrees instead of re-walking every shared
    /// meganode prefix (same shape as `blastable_memo`; solver-owned
    /// because TermIds are manager-relative).
    pub(super) array_free_memo: core::cell::RefCell<FxHashSet<TermId>>,
    /// Shared budget for independent model certificates.
    pub(super) certified_array_model: Option<FxHashMap<TermId, TermId>>,
    pub(super) completion_work: Arc<array_completion_certify::CompletionWork>,
    pub(super) replaced_candidate: Option<array_completion_certify::ReplacedCandidate>,
    pub(super) candidate_certified_as_printed: bool,
    /// Incremental array-theory bookkeeping (Stage 1 of
    /// `agent/memory/handoffs/2026-09-array-theory-plan.md`): every `select(array, index)` term
    /// internalised by the encoder, recorded as `(select_term, array, index)`.
    /// Populated at encode time and retracted on `pop`/`reset` via the trail.
    /// Pure bookkeeping for now – no propagation – so Stages 2–5 can react to
    /// reads/writes during the CDCL search instead of collecting them afresh
    /// each lazy-refinement round.
    pub(super) array_select_terms: Vec<(TermId, TermId, TermId)>,
    /// Same as [`array_select_terms`] for `store(base, index, value)` terms,
    /// recorded as `(store_term, base, index, value)`.
    pub(super) array_store_terms: Vec<(TermId, TermId, TermId, TermId)>,
    /// Incremental array-theory index (Stage 5 of `ARRAY_THEORY_PLAN.md`):
    /// `base -> store terms` and `array -> select terms`, scoped by the user
    /// context.  Populated at encode time alongside the flat Stage-1 records
    /// above; the event-driven stages (3–6) consume it for O(1) lookup of the
    /// reads/writes on an array instead of rescanning the formula each
    /// lazy-refinement round.
    pub(super) array_theory: array_theory::ArrayTheory,
    /// Ground array-axiom instances (read-over-write / extensionality /
    /// select-congruence) already added to the SAT core as lemmas, keyed by the
    /// interned lemma term id.  Guarantees each valid instance is asserted at
    /// most once, which makes the in-loop refinement in `check` terminate: every
    /// refinement round either adds a strictly new instance or reports `Sat`.
    pub(super) array_axiom_instances: FxHashSet<TermId>,
    /// Whether the lazy array-axiom refinement loop reached its fixpoint in
    /// the last `check` (every applicable instance asserted, candidate model
    /// violating none).  `Context`'s array honesty gate consults this: a
    /// positive `store = store` equality that survived to `Sat` used to be
    /// downgraded to `Unknown` unconditionally, but a fixpoint of the
    /// refinement loop *is* the element-wise agreement check that gate was
    /// waiting for.  Left `false` when the instance budget ran out – that
    /// exit is not a fixpoint, and certifying it would fabricate `Sat`.
    pub(crate) array_axioms_saturated: bool,
    /// Witness pairs minted by the array refinement loop in the current
    /// `check` (see `array_axioms::MAX_ARRAY_WITNESS_PAIRS`).  Reset at
    /// every `check_core` entry.
    pub(super) array_witness_mints: usize,
    /// Set when the witness budget refused a mint in the current `check`:
    /// the refinement is NOT saturated (a separated pair may lack its
    /// differing-read witness), so the array honesty gate must answer
    /// `Unknown` rather than certify the candidate model.
    pub(super) array_witness_budget_exhausted: bool,
    /// Ground array ITE branch definitions installed in the current scopes.
    pub(super) array_ite_definitions: FxHashSet<TermId>,
    /// The `(array, store)` and `(array, const)` pairs whose equality guards a
    /// read lemma across a merged class (`array_axioms`, Phases 2.4 and 2.45). The guard is
    /// a fact the search already holds, not an array equality the formula
    /// asks about, so the refinement does not take it up as one: read
    /// congruence and extensionality over every guard multiplied reads until
    /// a lasso query stalled. A pair the input states keeps its families.
    pub(super) class_row_guards: FxHashSet<(TermId, TermId)>,
}

impl ArrayState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.certified_array_model = None;
        self.has_array_ops = false;
        self.array_select_terms.clear();
        self.array_store_terms.clear();
        self.array_theory.reset();
        self.array_axiom_instances.clear();
        self.array_ite_definitions.clear();
        self.class_row_guards.clear();
    }
}

/// Datatypes: the axiom ledger and what the model needs of it.
#[derive(Debug)]
pub(crate) struct DatatypeState {
    /// Datatype constructor constraints: variable -> constructor name
    /// Used to detect mutual exclusivity conflicts (var = C1 AND var = C2 where C1 != C2)
    pub(super) dt_var_constructors: FxHashMap<TermId, nixie_core::interner::Spur>,
    /// Ground datatype-axiom instances (exhaustiveness, exclusivity,
    /// reconstruction, selector-over-constructor, congruence, acyclicity)
    /// already added to the SAT core as lemmas, keyed by the interned lemma
    /// term id.  See [`Solver::instantiate_dt_axioms`].
    pub(super) dt_axiom_instances: FxHashSet<TermId>,
    /// Set to `true` when the datatype axiom budget ran out before every
    /// instance had been asserted.  The remaining axiomatisation is then a
    /// strict subset of the theory, so `Unsat` is still trustworthy but a `Sat`
    /// must be reported as `Unknown`.
    pub(super) dt_axioms_incomplete: bool,
    /// `dt.size!` variables whose model entries the CURRENT build actually
    /// re-derived from a reconstructed value (`rederive_size_measures`).
    /// The collision gate consults this: a size side is only in scope when
    /// its value is authoritative (a failed derivation leaves the tableau
    /// default, which is noise for this purpose).
    pub(super) dt_derived_size_vars: FxHashSet<TermId>,
}

impl DatatypeState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.dt_var_constructors.clear();
        self.dt_axiom_instances.clear();
        self.dt_axioms_incomplete = false;
    }
}

/// Sets and bags: what the reduction minted, declined and left unconstrained.
#[derive(Debug)]
pub(crate) struct SetBagState {
    /// Equality atoms over bag-sorted terms that the **reduction** minted
    /// (pair congruence, choose emptiness): persisted across asserts so the
    /// next pass's re-survey – which re-walks the conjoined axioms – can
    /// tell them from user-written equalities and refuse them extensionality
    /// witnesses (the pair pass states their congruence directly). Stale
    /// entries after a `pop` only ever suppress; a re-asserted equality is
    /// user-written and therefore exempt from the suppression.
    pub(super) bag_minted_eq_atoms: FxHashSet<TermId>,
    /// Fold terms the bag reduction could not pin to an unrolled chain
    /// (order-sensitive function, opaque or symbolic-multiplicity domain,
    /// unroll budget), with the reason. They stay free – sound for `unsat`
    /// – and the model pass certifies any `sat` resting on them (faithful
    /// synthesis from the bag's assembled cells plus an assertion check
    /// for domain declines; an unconditional degrade for order-sensitive
    /// ones; see `extract_bag_model`). Persisted across asserts like the
    /// minted-atom registry: entries are hash-consed term ids, a stale
    /// entry after a `pop` only ever adds a check the model pass then
    /// skips (a fold not in the current assertions is neither certified
    /// nor degraded).
    pub(super) bag_declined_folds: FxHashMap<TermId, nixie_theories::bag::FoldDecline>,
    /// Unary `define-fun` definitions usable by `bag.map`/`bag.filter`
    /// (and binary ones by `bag.fold`): the function's interned name to
    /// its [`BagFunDef`]. The reduction inlines the body per element –
    /// exactly the parser's call-site substitution – so its images and
    /// the user's `(f x)` spellings are the same terms. Definitions are
    /// script-global (SMT-LIB forbids redefinition), so entries are never
    /// removed.
    pub(crate) bag_fun_defs: FxHashMap<nixie_core::interner::Spur, nixie_theories::bag::BagFunDef>,
    /// A finite-set term was encoded, but there is no set theory to constrain
    /// its atoms yet.
    ///
    /// `set.member`, `set.subset` and `set.card` become opaque SAT atoms with
    /// nothing forcing them to agree with set semantics, so the SAT layer is
    /// free to pick either value. Dropped constraints keep `Unsat` sound –
    /// fewer clauses can only make a refutation harder – but a `Sat` may rest
    /// on an assignment no set satisfies, which is a wrong answer. This flag
    /// degrades exactly that case to `Unknown`.
    pub(super) set_terms_unconstrained: bool,
    /// The set reduction stopped at its axiom budget once in this solver:
    /// no more set axioms are minted (see `Reduction::axiom_budget`).
    /// Monotonic, like `has_set_or_bag_terms` – a `pop` does not un-fire it.
    pub(super) set_axiom_budget_fired: bool,
    /// Monotonic "a set- or bag-sorted term was encoded at least once".
    /// Gates the per-assertion set/bag re-survey (which walks the whole
    /// assertion stack); with no such term anywhere the reductions are
    /// provably empty, so the survey is skipped. Monotonic on purpose: a
    /// `pop` that removes the last set term keeps the slow path – never
    /// the reverse – so the gate can only be conservative.
    pub(super) has_set_or_bag_terms: bool,
    /// Disequality-witness clauses minted at a candidate for a conditional
    /// set equality the candidate denies (`Solver::refine_set_disequalities`):
    /// `(= a b) \u{2228} (k \u{2208} a) xor (k \u{2208} b)`. Each is a root
    /// of the reduction that follows its minting and of the model survey's,
    /// so its element is defined, counted and read back like any other.
    /// Scoped: the clauses go with the scope that minted them (TRAIL:
    /// `LazySetRootsLen`).
    pub(super) lazy_set_roots: Vec<TermId>,
    /// The set axioms asserted to the SAT core so far, in order: those
    /// conjoined onto assertions at assert time and those a lazy mint
    /// re-derived as clauses of their own. A re-derivation asserts only
    /// what is absent. Scoped (TRAIL: `SetAxiomsLen`).
    pub(super) asserted_set_axioms: Vec<TermId>,
    /// Lookup for [`Self::asserted_set_axioms`].
    pub(super) asserted_set_axiom_set: FxHashSet<TermId>,
    /// The equality atoms of the implicit set pairs (`Reduction::prefer_equal`),
    /// for the phase the search tries first. Persisted across asserts: a
    /// stale atom is one the search no longer decides.
    pub(super) prefer_equal_set_eq_atoms: Vec<TermId>,
}

impl SetBagState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.lazy_set_roots.clear();
        self.asserted_set_axioms.clear();
        self.asserted_set_axiom_set.clear();
        self.prefer_equal_set_eq_atoms.clear();
        self.bag_minted_eq_atoms.clear();
    }
}

/// Finite fields: presence, the dispatch's answer and its certificate.
#[derive(Debug)]
pub(crate) struct FfState {
    /// The finite-field UNSAT certificate of the last `Unsat` (§8 of the
    /// FF design): the checkable object – ideal-membership cofactors or a
    /// pigeonhole count – that certified mode re-verifies before letting
    /// an FF `unsat` through. Travels with the verdict exactly as `model`
    /// does; cleared by `invalidate_results`.
    pub(super) ff_certificate: Option<(
        nixie_theories::ff_theory::FfCertificate,
        Vec<nixie_core::ast::TermId>,
    )>,
    /// Honesty gate (soundness) for finite fields: `true` once any FF-sorted
    /// term or a container of fields occurs in an assertion/encoding. The FF decision procedure
    /// (`check_ff.rs`) runs as an eager whole-problem dispatch; if an FF term
    /// still reached CDCL(T), no engine owns it, and a `Sat` would rest on an
    /// assignment no field satisfies. Degrades exactly that case to `Unknown`.
    pub(super) ff_terms_unconstrained: bool,
    /// The current check's complete goal was solved and model-validated by
    /// the FF dispatcher. Reset for every core check, never scope-restored.
    /// This must not clear the persistent, scope-trailed FF presence flag:
    /// a later assertion can move the goal outside the supported fragment.
    pub(super) ff_dispatch_answered: bool,
}

/// Model evaluation's per-certificate flags and repair counters.
#[derive(Debug)]
pub(crate) struct CertifyState {
    /// Encoded ordinary UF applications whose numeric constants were not pinned.
    /// These require a concrete function-interpretation certificate at Sat.
    pub(super) unpinned_uf_apps: FxHashSet<TermId>,
    /// CERTIFICATE-mode numeric equality: during
    /// [`Solver::model_certifies_assertions`] the shared evaluator treats an
    /// exact value COLLISION on `=` as TRUE (the equality holds under the
    /// assignment – a positive verification), while the refutation gates keep
    /// the collision `Undetermined` (a collision must never veto a `not (=
    /// ..)` candidate – see `combine_eq`).  Saved/restored around the
    /// certificate's evaluations; evaluation-local, never trailed.
    pub(super) eq_collision_verifies: core::cell::Cell<bool>,
    /// Whether the certificate conjunct being evaluated read a value from
    /// the live tableau rather than a published constant. An evaluation
    /// returns it to the certificate instead of a thread carrying it: the
    /// flag is this solver's, reset per conjunct by the certificate and set
    /// by the live read paths (`model_eval`).
    pub(super) certify_live_read: core::cell::Cell<bool>,
    /// The certificate's δ-instantiation (`real + δ₀·delta` concretizes the
    /// strict-bound deltas – the same trick as the dive leaf's snapshot,
    /// item 90): computed once per [`Solver::model_certifies_assertions`]
    /// from [`ArithSolver::delta_instantiation_exact`]; `None` when no
    /// positive δ₀ exists (a point that violates its own strict bounds –
    /// the certificate then reads without instantiation and the boundary
    /// comparisons soften as ever).  Evaluation-local, never trailed.
    pub(super) certify_delta0: core::cell::RefCell<Option<num_rational::BigRational>>,
    /// Rounds of the lazy congruence-gap repair used by the current check.
    /// Budgeted: the repair's care-splits perturb the search, and on goals
    /// the plain search already decides (`wisas/xs_8_13`, ~7 s `unsat`) an
    /// unbounded loop turned it into a timeout.  The budget trades back.
    pub(super) congruence_gap_repair_rounds: u32,
}

impl CertifyState {
    /// What `Solver::reset` returns to its initial value.
    pub(super) fn reset(&mut self) {
        self.unpinned_uf_apps.clear();
    }
}
