//! Trail operations and context state for push/pop support

use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_sat::{Lit, Var};

use super::types::Polarity;

/// Trail operation for efficient undo
///
/// Every piece of solver state that assertion processing derives from the
/// *current* scope must be undoable, either through one of these operations or
/// through a snapshot field in [`ContextState`].  State that survives a `pop`
/// keeps a retracted assertion's fact alive and produces wrong verdicts (a
/// datatype constructor recorded inside a popped scope used to force a false
/// `unsat`).  See [`super::Solver::debug_assert_scope_restored`] for the
/// compile-time reminder that keeps this list in sync with the solver fields.
#[derive(Debug, Clone)]
pub(crate) enum TrailOp {
    /// An assertion was added
    AssertionAdded { index: usize },
    /// A large-`distinct` injective-map encoding registered its argument
    /// list (`Solver::injective_distinct_specs`).  Popping the scope removes
    /// the encoding's clauses, so the spec must go too – a stale spec would
    /// keep demanding pairwise-distinct model values for terms the popped
    /// scope no longer constrains and could downgrade a later, legitimate
    /// `Sat` to `Unknown`.
    DistinctSpecAdded,
    /// An integer `distinct` registered its argument list for Hall's
    /// condition (`Solver::numeric_distinct_specs`).  Popping the scope
    /// retracts the term's encoding, so the spec must go too: a stale spec
    /// would read bounds of terms the popped scope no longer constrains.
    NumericDistinctSpecAdded,
    /// A Hall clause was asserted for an integer `distinct`
    /// (`Solver::hall_lemmas`).  Popping the scope retracts the clause, so
    /// the key must go too, or the clause is never re-asserted after the pop.
    HallLemmaAdded { lemma: TermId },
    /// A co-located split trichotomy clause was emitted (and its dedup key
    /// recorded) by `refine_colocated_splits`.  Popping the scope removes the
    /// clause, so the key must go too or the pair is never re-split after the
    /// pop – the same retract-with-the-clause discipline as
    /// `NumericEqSplitPairAdded`.
    ColocatedSplitPairAdded { pair: (TermId, TermId) },
    /// A `¬distinct ∨ ¬(t_i = t_j)` guard clause was asserted (the
    /// distinct-semantics companion pass of the array refinement).  The
    /// clause is retracted with the popped SAT scope; the dedup key goes
    /// with it.
    DistinctGuardClauseAdded { term: TermId },
    /// A numeric-equality trichotomy pair was recorded (and its clause
    /// emitted into the *current* SAT scope) by
    /// `ensure_numeric_equality_splits`.  A `pop` removes the clause with the
    /// scope, so the dedup entry must go too or the pair is never re-emitted
    /// after the pop – leaving the equality atom a free Boolean and losing
    /// disequality reasoning (found via the recfun port: a
    /// `push / check-sat / pop / assert / check-sat` sequence answered a
    /// refuted goal `sat`).
    NumericEqSplitPairAdded { pair: (TermId, TermId) },
    /// A numeric equality's strict split was deferred (no clause emitted)
    /// by `add_arith_eq_split` under the passive-side rule.  A `pop` removes
    /// the assertion that carried the pair, so the deferral goes too and the
    /// next `check` decides the pair afresh.  Emission of the clause by any
    /// path removes the entry without a trail op: on `pop` this op then
    /// finds nothing to remove, and `NumericEqSplitPairAdded` retracts the
    /// clause it did emit.
    NumericEqSplitPairDeferred { pair: (TermId, TermId) },
    /// A triangle-axiom (term, constant) pair was recorded (and its clauses
    /// emitted into the *current* SAT scope) by
    /// `axiomatize_arith_constant_equalities`.  Same pop-retraction contract
    /// as `NumericEqSplitPairAdded`: the clauses go with the scope, so the
    /// dedup key must go with them.
    ArithConstAxiomPairAdded { pair: (TermId, i64) },
    /// A variable was created
    VarCreated { term: TermId },
    /// A constraint was added
    ConstraintAdded { var: Var },
    /// False assertion flag was set
    FalseAssertionSet,
    /// A named assertion was added
    NamedAssertionAdded { index: usize },
    /// A bitvector term was added
    BvTermAdded { term: TermId },
    /// An arithmetic term was added
    ArithTermAdded { term: TermId },
    /// A datatype variable was pinned to a constructor
    DtVarConstructorAdded { term: TermId },
    /// A compound term was marked as fully traversed by `track_theory_vars`
    TrackedCompoundAdded { term: TermId },
    /// A ground array-axiom instance was asserted to the SAT core
    ArrayAxiomInstanceAdded { term: TermId },
    /// Lazily minted set disequality-witness clauses joined the reduction's
    /// roots: `lazy_set_roots` had `len` entries before. A `pop` truncates
    /// them – the clauses and the axioms re-derived over their elements go
    /// with the scope.
    LazySetRootsLen { len: usize },
    /// Set axioms were recorded as asserted: `asserted_set_axioms` had `len`
    /// entries before. A `pop` truncates the list and rebuilds the lookup,
    /// so a later scope re-asserts what it still needs.
    SetAxiomsLen { len: usize },
    /// A `div` / `mod` / numeric-`ite` term received its defining axioms
    ArithDefinedTermAdded { term: TermId },
    /// Integer-equality rows were harvested into `Solver::parity_rows` and
    /// the assertion watermark advanced (see `derive_parity_lemmas`).  A
    /// `pop` removes the rows and restores the watermark in lockstep with
    /// the `AssertionAdded` truncations of the same scope.
    ParityScanAdded { rows_len: usize, watermark: usize },
    /// A ground xor parity lemma was asserted to the SAT core.  The clause
    /// is retracted with the scope, so the dedup entry must go too or a
    /// later scope would never re-emit the (still valid) lemma.
    ParityLemmaAdded { term: TermId },
    /// A ground FP fold lemma (see [`super::Solver::instantiate_fp_folds`])
    /// was asserted to the SAT core.  The dedup entry is retracted with the
    /// scope so a later one re-emits the still-valid clause.
    FpFoldLemmaAdded { term: TermId },
    /// A z3-style triangle axiom `(t = c) ⟺ (t ≤ c ∧ t ≥ c)` was asserted for
    /// the `(term, const)` pair (see `axiomatize_arith_constant_equalities`).
    ArithConstAxiomAdded { term: TermId, const_val: i64 },
    /// A care-graph equality atom was encoded as a CDCL decision variable.
    CareSplitAdded { a: TermId, b: TermId },
    /// A ground datatype-axiom instance was asserted to the SAT core
    DtAxiomInstanceAdded { term: TermId },
    /// A ground array/datatype root entered the current assertion scope.
    GroundInstanceRootAdded { term: TermId },
    /// A quantified ground instance's complete rewrite was installed.
    GroundInstancePrepared { term: TermId, conditional: bool },
    /// Conditional branch equalities for a ground array ITE were installed.
    ArrayIteDefined { term: TermId },
    /// An encoded UF application acquired an unpinned numeric interface.
    UnpinnedUfAppAdded { term: TermId },
    /// A Tseitin-memo entry was written by [`super::Solver::encode`].
    ///
    /// `previous` carries the value the write displaced (`None` when the term
    /// had no entry), so `pop` can restore a polarity that was *widened* inside
    /// the scope instead of dropping the narrower pre-scope encoding along with
    /// it.  See [`super::Solver::pop`] for why the memo must be retracted
    /// per entry rather than cleared wholesale.
    EncodedTermAdded {
        term: TermId,
        previous: Option<(Lit, Polarity)>,
    },
}

/// State for push/pop with trail-based undo
///
/// Holds the scope-dependent state that is cheaper to snapshot wholesale than
/// to journal operation by operation: monotone counters and sticky flags.
#[derive(Debug, Clone)]
pub(crate) struct ContextState {
    pub(crate) num_assertions: usize,
    pub(crate) num_vars: usize,
    pub(crate) has_false_assertion: bool,
    /// Trail position at the time of push
    pub(crate) trail_position: usize,
    /// Number of quantifiers tracked by MBQI at the time of push
    pub(crate) num_mbqi_quantifiers: usize,
    /// Number of quantifiers registered with the e-matching engine at push
    pub(crate) num_ematch_quantifiers: usize,
    /// `has_quantifiers` flag at the time of push
    pub(crate) has_quantifiers: bool,
    /// Function interfaces owned by quantifiers at the time of push.
    pub(crate) quantifier_uf_funcs: FxHashSet<nixie_core::interner::Spur>,
    /// `unowned_quantifier_seen` flag at the time of push: a quantifier the
    /// retracted scope left without an owning engine must stop gating `sat`
    /// once the scope is gone (and a still-unowned one from before the push
    /// must keep gating it).
    pub(crate) unowned_quantifier_seen: bool,
    /// `arith_abstracted_big_const` flag at the time of push: a too-big
    /// `IntConst` column abstracted inside the retracted scope must stop
    /// gating `sat` once the scope is gone.
    pub(crate) arith_abstracted_big_const: bool,
    /// `has_bv_arith_ops` flag at the time of push
    pub(crate) has_bv_arith_ops: bool,
    /// `has_array_ops` flag at the time of push
    pub(crate) has_array_ops: bool,
    /// `encode_depth_exceeded` flag at the time of push
    pub(crate) encode_depth_exceeded: bool,
    /// `set_terms_unconstrained` flag at the time of push
    pub(crate) set_terms_unconstrained: bool,
    /// `ff_terms_unconstrained` flag at the time of push
    pub(crate) ff_terms_unconstrained: bool,
    /// `dt_axioms_incomplete` flag at the time of push
    pub(crate) dt_axioms_incomplete: bool,
    /// Snapshot of the incremental array-theory index's journals at push, so
    /// `pop` undoes the `select`/`store` entries encoded in this scope
    /// (Stage 5, `agent/memory/handoffs/2026-09-array-theory-plan.md`).
    pub(crate) array_theory_scope: super::array_theory::ArrayTheoryScope,
    /// `model_blocking_active` at push: the blocking clauses are SAT-scoped
    /// (retracted by `sat.pop()` with the scope), so the counter must roll
    /// back in lockstep or a later `Unsat` would be downgraded forever / never.
    pub(crate) model_blocking_active: usize,
    pub(crate) model_blocks_nongenuine: usize,
}

#[cfg(debug_assertions)]
impl super::Solver {
    /// Debug-build guard: verify that [`super::Solver::pop`] restored every
    /// piece of scope-dependent state to its push-time value.
    ///
    /// The `let Solver { .. }` below is deliberately **exhaustive** (no `..`
    /// rest pattern): adding a field to the solver stops this file compiling
    /// until the author classifies it, which is the whole point.  Each field is
    /// tagged with why it needs no undo, or with the mechanism that undoes it:
    ///
    /// - `INVARIANT` – configuration, or a cache keyed by immutable term
    ///   structure (interning, parse/simplify memos).  Never derived from
    ///   *which* assertions are active, so it is valid in every scope.
    /// - `TRAIL` – undone by a [`TrailOp`] replayed above.
    /// - `SNAPSHOT` – restored from [`ContextState`] and checked below.
    /// - `SCOPED` – owned by a sub-solver with its own push/pop, or returned to
    ///   its base state by [`super::Solver::rebase_theory_state`], which `pop`
    ///   calls (it is also every `check`'s first act).
    /// - `RESULT` – output of the last `check`, not an input to the next one.
    ///   Discarded by [`super::Solver::invalidate_results`] at the top of `pop`:
    ///   a verdict belongs to the assertion stack it was computed on, and an
    ///   unsat core additionally *indexes* that stack.
    ///
    /// `polarities` is the one entry that survives a `pop` by design:
    /// `collect_polarities` merges monotonically towards `Both`, so a stale
    /// entry can only make the Tseitin encoder emit *both* implication
    /// directions – never fewer clauses than the live assertions require.
    pub(super) fn debug_assert_scope_restored(&self, state: &ContextState) {
        let super::Solver {
            user_state: _, // INVARIANT: registration at root; search scopes unwind per solve.
            registered_theories: _, // INVARIANT: registration at construction; reset() resets each.
            config: _,     // INVARIANT: user configuration
            sat: _,        // SCOPED: SatSolver::push/pop
            atoms:
                super::state::Atoms {
                    branch_priority: _,        // NOT trailed: empty queue is sound
                    term_to_var: _,            // TRAIL: VarCreated
                    var_to_term: _,            // SNAPSHOT: num_vars
                    var_to_constraint: _,      // TRAIL: ConstraintAdded
                    var_to_parsed_arith: _,    // TRAIL: ConstraintAdded
                    aprop_reason_to_var: _,    // CACHE: marked dirty by the retraction sites
                    polarities: _,             // INVARIANT: monotone (see above)
                    polarity_aware: _,         // INVARIANT: user option
                    theory_aware_branching: _, // INVARIANT: user option
                    tracked_compound_terms: _, // TRAIL: TrackedCompoundAdded
                    encoded_terms: _, // TRAIL: EncodedTermAdded (carries the displaced entry, so a polarity widened inside the scope is restored rather than dropped)

                    // (the 2026-11-24 BV landings)
                    constraint_sweep_pending: _, // NOT trailed: append-only journal of
                    // first constraint registrations, read only behind the sweep
                    // cursor; `push`/`pop` end the unified-BV generation (cursor
                    // reset), and the sweep re-derives each entry's linkage from the
                    // live `var_to_term` and sort tables.
                    constraint_sweep_cursor: _, // NOT trailed: a sweep position; reset
                                                // to 0 when a unified-BV generation ends.
                },
            euf: _,                // SCOPED: reset by `rebase_theory_state`
            arith: _,              // SCOPED: reset by `rebase_theory_state`
            bv: _,                 // SCOPED: reset by `rebase_theory_state`
            debug_tag: _,          // debug only: never read on a semantic path
            model_euf_snapshot: _, // RESULT: cleared by `invalidate_results`
            // at the top of `pop` (model-production snapshot).
            budget:
                super::state::CheckBudget {
                    check_deadline: _, // NOT trailed: recomputed by `begin_check_budget`
                    // at every `check` entry; a stale value never gates a new check.
                    check_theory_conflict_ceiling: _, // NOT trailed: ditto
                    // NOT trailed: the caller's handle on the check, set by
                    // `set_interrupt` / `set_search_poll` and re-armed on the
                    // engines at every `check` entry.
                    interrupt: _,
                    poll: _,
                },
            arrays:
                super::state::ArrayState {
                    certified_array_model: _, // RESULT: cleared by `invalidate_results`
                    completion_work: _,       // RESULT: reset to a fresh Arc by
                    // `invalidate_results` (per-answer certificate budget).
                    replaced_candidate: _, // RESULT: cleared by `invalidate_results`
                    candidate_certified_as_printed: _, // RESULT: cleared by `invalidate_results`
                    has_array_ops: _,      // SNAPSHOT
                    array_theory: _,       // SCOPED: snapshot/`pop` via `array_theory_scope`
                    // in `ContextState` (entries are encoded at `assert` time, not as
                    // individual `TrailOp`s).
                    array_select_terms: _, // Stage-1 bookkeeping: accumulates across
                    // `assert`s; no consumer yet (Stages 2–5 of ARRAY_THEORY_PLAN),
                    // so a stale entry after `pop` is harmless; cleared by `reset`.
                    array_store_terms: _,      // same as `array_select_terms`
                    axioms: _, // TRAIL: ArrayAxiomInstanceAdded; per-check budget; monotone guards
                    array_axioms_saturated: _, // recomputed by every check's loop
                    array_ite_definitions: _, // TRAIL: ArrayIteDefined
                    array_free_memo: _, // INVARIANT: ditto, terms proven free of
                               // array operations.
                },
            bv_route:
                super::state::BvRouting {
                    last_iface_repair_vocab: _, // RESET BY PUSH/POP: the memo is
                    // invalidated there (usize::MAX), so a popped scope's smaller
                    // vocabulary always re-runs the idempotent repair.
                    has_bv_ring_ops: _, // NOT trailed: monotone routing input; a stale
                    // `true` after pop only keeps the lazy route.
                    bv_preprocess_at_count: _, // NOT trailed: a stale value only
                    // re-runs an idempotent (implied-clause) pass.
                    bv_preprocess_cache: _, // NOT trailed: `push`/`pop` clear it, so
                    // a stale value cannot outlive its scope's assertions.
                    assert_ask: _, // NOT trailed: a pure term-keyed memo (issue #171);
                    // `reset` clears it.
                    assert_ask_dumped: _, // NOT trailed: a diagnostic's file counter.
                    eqfrag_member: _,     // NOT trailed: a pure property of each term (issue #176).
                    deferred_bv_asserts: _, // NOT trailed: `push`/`pop` mark the
                    // pending raw flush (the clauses must land at the base scope);
                    // `reset` clears.
                    deferred_flush_pending: _, // NOT trailed: same lifecycle.
                    deferred_eliminations: _,  // NOT trailed: replayed per-check from
                    // the current preprocessing outcome; cleared on reset/flush.
                    has_bv_wide_mul: _, // NOT trailed: monotone routing input; same
                    // conservative direction (keeps the dispatch).
                    bv_elim_var_occurrences: _, // NOT trailed: routing hint only;
                    // stale high counts keep the default eager blast.
                    bv_elim_deferred: _, // NOT trailed: routing bookkeeping; a stale
                    // entry is re-linked eagerly on the next dispatch decline.
                    has_bv_uf_interface: _, // NOT trailed: monotone routing input; same
                    // conservative direction as the flag above.
                    bv_unified: _, // NOT trailed: `push` ends the generation, and
                    // `pop` rebases (embedded reset) regardless.
                    all_assertions_bv_fragment: _, // NOT trailed: `push` clears it;
                    // a stale `false` only keeps the lazy route.
                    bv_order_specs: _, // NOT trailed: specs only record at base scope
                    // (the eligibility gate requires an empty context stack), so no
                    // scope ever retracts one.
                    bv_order_built: _, // NOT trailed: base-scope circuits, permanent
                    // like the specs that produced them.
                    bv_order_guarded: _, // NOT trailed: monotone dedup set; a stale
                    // entry only skips a duplicate (valid) clause.
                    bv_terms: _,         // TRAIL: BvTermAdded
                    has_bv_arith_ops: _, // SNAPSHOT
                    blastable_memo: _,   // INVARIANT: memo of terms PROVEN blastable (a
                                         // property of the term's structure, never of the active scope).
                },
            sets:
                super::state::SetBagState {
                    has_set_or_bag_terms: _, // NOT trailed: monotonic survey gate; a
                    // stale `true` after pop only keeps the slow, exact path.
                    set_terms_unconstrained: _, // SNAPSHOT
                    // NOT trailed: monotonic – once the axiom budget fired,
                    // minting again is what ran out of memory.
                    set_axiom_budget_fired: _,
                    // PERSISTED: minted-atom suppression entries survive pops –
                    // they only ever suppress witnesses, a re-asserted equality
                    // is user-written and exempt, so a stale entry cannot change
                    // a verdict (see the field's doc on `Solver`).
                    bag_minted_eq_atoms: _,
                    // PERSISTED: declined-fold ids survive pops – the model pass
                    // skips ids no longer in the assertions, so a stale entry
                    // cannot degrade a later `sat` (see the field's doc).
                    bag_declined_folds: _,
                    // PERSISTED: definitions are script-global (see the field doc).
                    bag_fun_defs: _,
                    // TRAIL: LazySetRootsLen / SetAxiomsLen – truncated on pop.
                    lazy_set_roots: _,
                    asserted_set_axioms: _,
                    asserted_set_axiom_set: _,
                    // PERSISTED: a phase preference for an atom the search
                    // may still decide; a stale one decides nothing.
                    prefer_equal_set_eq_atoms: _,
                },
            asserted:
                super::state::Asserted {
                    define_fun_equations: _, // NOT trailed: script-level (SMT-LIB
                    // definitions persist across push/pop); cleared on `reset`.
                    logic: _,                  // INVARIANT: set before any assertion
                    assertions: _,             // SNAPSHOT: num_assertions
                    certificate_assertions: _, // SNAPSHOT: num_assertions
                    named_assertions: _,       // TRAIL: NamedAssertionAdded
                    has_false_assertion: _,    // SNAPSHOT + TRAIL: FalseAssertionSet
                    encode_depth_exceeded: _,  // SNAPSHOT
                    stack_budget_exhausted: _, // NOT trailed: a refusal outlives scopes; only `reset` forgets it
                    last_features: _,          // SNAPSHOT: recomputed in `check_core`; dropped
                                               // wholesale by `invalidate_results` on any stack move, so a value
                                               // left by a popped scope is stale and overwritten before reuse.
                },
            diff: _,            // SCOPED: reset by `rebase_theory_state`
            derived_reasons: _, // SCOPED: pruned with the theory scopes it explains, cleared by `rebase_theory_state` with the three solvers
            #[cfg(feature = "std")]
            #[cfg(feature = "nlsat")]
                nlsat: _, // SCOPED: NlsatTheory::push/pop
            mbqi: _,            // SNAPSHOT: num_mbqi_quantifiers
            ematch_engine: _,   // SNAPSHOT: num_ematch_quantifiers
            quant:
                super::state::QuantState {
                    has_quantifiers: _,         // SNAPSHOT
                    unowned_quantifier_seen: _, // SNAPSHOT (ContextState)
                    quantifier_uf_funcs: _,     // SNAPSHOT: quantifier completion ownership
                    numarg_proxies: _,          // accumulates arg->proxy entries; a stale entry
                    // only makes `eval_in_model` try a proxy that is no longer asserted
                    // (it falls back to the original term), so it is sound to leave.
                    // (This comment sat on the pin map below, which it never
                    // described; the pin map holds constant->value, not arg->proxy.)
                    prepared_ground_instances: _, // TRAIL: GroundInstancePrepared
                    ground_instance_roots: _,     // TRAIL: GroundInstanceRootAdded
                    next_skolem_id: _,            // INVARIANT: monotone – a popped scope's Skolem
                                                  // names must never be handed out again, so this counter deliberately
                                                  // survives `pop` (re-using an id would alias two distinct witnesses).
                },
            arith_enc:
                super::state::ArithEncoding {
                    arith_abstracted_big_const: _, // SNAPSHOT (ContextState)
                    arith_terms: _,                // TRAIL: ArithTermAdded
                    interface_const_pins: _,       // accumulates constant->value pins; a stale
                    // entry after `pop` only re-asserts a tautological `c = c` row,
                    // which constrains nothing and can widen no model, so it is sound
                    // to leave (cleared only by `reset`).
                    arith_parse_cache: _, // INVARIANT: keyed by term structure
                    arith_parse_overflow: _, // INVARIANT: keyed by term structure (same contract as arith_parse_cache)
                    arith_purify: _,         // rebuilt from assertions each check
                    axioms: _,               // TRAIL: ArithDefinedTermAdded
                    nl_dispatch_answered: _, // NOT trailed: per-check flag,
                    trans_dispatch_answered: _, // NOT trailed: per-check flag,
                    arith_const_axiom_pairs: _, // TRAIL: ArithConstAxiomAdded
                    entailed_int_consts: _, // cleared wholesale by `pop` (see the field doc); empty = re-fold, never stale
                    entailed_int_consts_upto: _, // reset to 0 with the map above
                    case_split_terms: _,    // PER-SEARCH: cleared at `check_core` entry, so a
                    // value left by a popped scope's `check` is overwritten before the
                    // next search reads it (the case-split lemmas are SAT-scoped and
                    // retracted by `pop`; the dedup set must not outlive them).
                    case_split_rounds: _, // PER-SEARCH: same lifetime as `case_split_terms`
                    int_uf_args: _, // INVARIANT: a pure function of terms and of the root list;
                    // a root list that does not extend the kept one rebuilds
                    lia_branch_atoms: _, // PER-SEARCH: the minted atoms are SAT-database
                    lia_branch_rounds: _, // PER-SEARCH: same lifetime as the memo
                },
            outcome:
                super::state::Outcome {
                    model: _,               // RESULT: cleared by `invalidate_results`
                    unsat_core: _,          // RESULT: cleared by `invalidate_results`
                    produce_unsat_cores: _, // INVARIANT: user option
                    trans_delta_sat: _,     // NOT trailed: per-check flag
                    // (cleared at every check entry, like its sibling above)
                    // (same lifecycle as `nl_dispatch_answered` above)
                    // cleared at every check_core entry; a pop mid-check cannot
                    // leave a stale verdict attribution behind.
                    #[cfg(test)]
                        mbqi_round_clauses: _, // INVARIANT: test-only event log,
                    // deliberately cumulative across `check`s and scopes (see the field
                    // doc); restoring it would defeat what it measures.
                    #[cfg(test)]
                        collision_repair_clauses: _, // same lifecycle as the log above
                    #[cfg(test)]
                        search_end_clauses: _, // same lifecycle as the log above
                    last_check: _, // RESULT: cleared by `invalidate_results` (the
                    // cached verdict belongs to the assertion stack it was computed on,
                    // exactly as `model` does)
                    certification_failure: _, // RESULT: cleared with the cached verdict
                    settings_epoch: _,        // INVARIANT: monotone – it counts *settings*
                    // mutations, which are not scoped by push/pop; rolling it back would
                    // let a cached verdict from before a `set-option` be matched again
                    // after the pop.
                    nl_algebraic_values: _, // RESULT: cleared with the cached verdict by
                    // `invalidate_results` – the channel belongs to the check that
                    // populated it, exactly as the model does.
                    #[cfg(test)]
                        repair_paths_saw_model: _, // INVARIANT: test-only event log,
                    // deliberately cumulative across `check`s and scopes; restoring it
                    // would defeat what it measures.
                    model_blocking_active: _, // SNAPSHOT: restored from ContextState in
                    // lockstep with `sat.pop()` retracting the blocking clauses (the
                    // counter is a *lifetime* count for the scope, deliberately NOT
                    // per-search: a second `check` must keep downgrading over the
                    // first one's still-live restrictions).
                    model_blocks_nongenuine: _, // SNAPSHOT: same lifetime as
                                                // `model_blocking_active` – the clauses the count describes are
                                                // retracted by the same `sat.pop()`.
                },
            scopes:
                super::state::Scopes {
                    context_stack: _,            // the scope stack itself
                    trail: _,                    // the undo journal itself
                    theory_processed_up_to: _,   // INVARIANT: never read
                    last_entry_root_literals: _, // a counter, never a witness
                },
            proof: _, // RESULT: emptied in place by `invalidate_results` (the
            // `Option` carries the `:produce-proofs` setting, so it is not taken)
            simplifier: _, // INVARIANT: term -> simplified term
            statistics: _, // INVARIANT: cumulative counters
            ite:
                super::state::IteTables {
                    // A count over the solver's life; the assertion path
                    // compares it before and after one mux pass.
                    set_ites_eliminated: _,
                    ite_result_terms: _, // accumulates ite-result vars across `assert`s;
                    // a stale entry after `pop` only makes `axiomatize_arith_constant_
                    // equalities` re-emit a *valid* (redundant) triangle axiom, so it is
                    // sound to leave it (cleared wholesale only by `reset`).
                    ite_defs: _, // same accumulation discipline as `ite_result_terms`:
                    // entries are idempotent per hash-consed `ite` term, and a stale
                    // entry is only ever consulted for variables present in the live
                    // assertions (see the field doc in `solver/mod.rs`).
                    table_index_terms: _, // accumulates equality-ite table indices across
                    // `assert`s; a stale entry after `pop` only makes
                    // `eager_table_index_case_split` re-emit a *valid* (redundant)
                    // covering case-split, so it is sound to leave it (cleared only by
                    // `reset`).
                    table_index_domain_eqs: _, // accumulates domain case-split equalities;
                    // a stale entry only makes `link_table_index_comparisons` re-link a
                    // *valid* (redundant) implication, so it is sound to leave it
                    // (cleared only by `reset`).
                    zero_one_terms: _, // accumulates known 0/1-valued terms across `assert`s;
                    // a stale entry only makes later folds/splits re-apply *valid*
                    // (redundant) rewrites, so it is sound to leave it (cleared only by
                    // `reset`).
                    table_index_keys: _, // accumulates equality-ite keys per index across
                    // `assert`s; a stale entry only widens a *valid* domain split, so it
                    // is sound to leave it (cleared only by `reset`).
                    unit_eq_rep: _, // accumulates nullary define-fun `(= name body)` aliases;
                    // a stale entry only makes a domain split inherit a *valid* (possibly
                    // redundant) bound, so it is sound to leave it (cleared only by
                    // `reset`).
                    table_index_key_score: _, // accumulates per-key payload scores used only
                    // to order VSIDS bumps; a stale entry only re-orders a *valid*
                    // branching hint, so it is sound to leave it (cleared only by
                    // `reset`).
                    binary_table_results: _, // accumulates flattened 0/1-valued table results
                                             // across `assert`s; a stale entry only re-emits *valid* (redundant)
                                             // result splits / comparison links, so it is sound to leave it
                                             // (cleared only by `reset`).
                },
            parity: _, // TRAIL: ParityScanAdded, ParityLemmaAdded; generation monotone
            dt:
                super::state::DatatypeState {
                    dt_var_constructors: _,  // TRAIL: DtVarConstructorAdded
                    axioms: _,               // TRAIL: DtAxiomInstanceAdded; incomplete SNAPSHOT
                    dt_derived_size_vars: _, // RESULT: cleared and repopulated per build
                },
            fp:
                super::state::FpState {
                    fp_constraint_cache: _, // INVARIANT: keyed by assertion term
                    fold: _,                // TRAIL: FpFoldLemmaAdded
                    fp_fold_pending: _,     // PER-CHECK: reset in `check_core`
                    fp_fold_verify: _,      // PER-CHECK: set in the FP honesty gate
                },
            ff:
                super::state::FfState {
                    ff_certificate: _, // RESULT: cleared with the cached verdict by
                    // `invalidate_results` – the certificate belongs to the check
                    // that produced it, exactly as the model does.
                    ff_terms_unconstrained: _, // SNAPSHOT
                    ff_dispatch_answered: _,   // NOT trailed: per-check ownership
                },
            distinct:
                super::state::DistinctState {
                    care_split_pairs: _,           // TRAIL: CareSplitAdded
                    numeric_eq_split_pairs: _,     // dedup across `check`s; SAT base
                    deferred_numeric_eq_splits: _, // TRAIL:
                    // NumericEqSplitPairDeferred – every insertion is
                    // journaled and retracted by that op; an emission ends
                    // the deferral with no op (the clause's own op covers it).
                    active_numeric_terms: _, // NOT trailed: a term a popped
                    // assertion made active only defers less (the up-front
                    // clause), and the next `check` rebuilds the set.
                    deferred_splits_emitted: _, // INVARIANT: monotone lifetime
                    // counter, like `arrangement_rounds`.
                    deferring_passive_eq_splits: _, // TRANSIENT: save/restored
                    // around one assert-time walk; false at every scope boundary.

                    // clauses survive `pop`, so a stale entry only suppresses re-emitting
                    // a clause that is still present (sound).
                    suppress_numeric_eq_trichotomy: _, // TRANSIENT: save/restored around a single
                    // `encode_depth` call in `encode_distinct_injective`; never observed
                    // set across an assertion boundary.
                    pending_numeric_eq_splits: _, // TRANSIENT: drained to empty by every
                    // `encode` before control returns to any caller, so no entry can
                    // outlive the encode that queued it, let alone a scope.
                    draining_numeric_eq_splits: _, // TRANSIENT: re-entrancy guard held
                    // only inside `drain_numeric_eq_splits`; false at every scope
                    // boundary.
                    has_injective_distinct: _, // INVARIANT: monotone latch – set once an
                    // injective-map encoding exists; a popped scope's clauses vanish but
                    // keeping the latch on only *over*-enables the (sound, deduplicated)
                    // care-split proposals and the model honesty gate. Never re-cleared.
                    colocated_split_done: _, // TRAIL: ColocatedSplitPairAdded – every
                    distinct_guard_clauses: _, // TRAIL: DistinctGuardClauseAdded
                    // insertion is journaled and retracted by exactly that op with the
                    // clause it accompanied.
                    colocated_rounds: _, // INVARIANT: monotone lifetime counter, mirroring
                    // `arrangement_rounds`; the dedup set does the per-pair work.
                    injective_distinct_specs: _, // INVARIANT: grows monotonically with each
                    // encoding; a popped encoding's spec is checked against models it no
                    // longer constrains. A stale spec can only demand pairwise-distinct
                    // values of terms that were once `distinct` arguments: the gate then
                    // compares model values and, at worst, downgrades a `Sat` it cannot
                    // verify to `Unknown` – never the reverse. (Trimming on pop would
                    // need its own trail entry for no soundness gain.)
                    next_distinct_id: _, // INVARIANT: monotone – same rationale as
                    // `next_skolem_id`: a popped large-`distinct` encoding's fresh sort,
                    // functions and e-graph value ids must never be re-attached to a
                    // different encoding, and re-encoding the same `Distinct` term after
                    // a pop must mint a fresh family rather than collide with the popped
                    // one's (still-interned) terms.
                    numeric_distinct_specs: _, // TRAIL: NumericDistinctSpecAdded – the
                    // spec's atoms and bounds are the scope's, so a popped scope's spec
                    // must not be read into a clause.
                    hall_lemmas: _, // TRAIL: HallLemmaAdded – each key is
                    // journalled and retracted with the clause it deduplicates.
                    arrangement_rounds: _, // PER-SEARCH: mirrors `case_split_rounds`;
                                           // the internalized atoms are SAT-scoped (retracted by `pop`), so
                                           // the round counter must not outlive them.
                                           // FP fold state: the dedup set is SAT-scoped (each entry is
                                           // journalled by `TrailOp::FpFoldLemmaAdded` and retracted with
                                           // its clause); the two per-check flags are recomputed at every
                                           // `check_core` entry before anything can read them.
                },
            certify:
                super::state::CertifyState {
                    unpinned_uf_apps: _,      // TRAIL: UnpinnedUfAppAdded
                    eq_collision_verifies: _, // EVALUATION-LOCAL: saved/restored
                    certify_live_read: _,     // EVALUATION-LOCAL: reset per conjunct
                    certify_delta0: _,        // EVALUATION-LOCAL: same lifetime as the flag above
                    // around each certificate evaluation, never read across checks.
                    // clauses like case-split lemmas – retracted by `pop` – and the
                    // memo is cleared at `check_core` entry with the rounds counter
                    // (`check_core` owns both; see `MAX_LIA_BRANCH_ROUNDS`).
                    congruence_gap_repair_rounds: _, // PER-CHECK: budget of the lazy congruence-gap repair
                },
            solving: _, // TRANSIENT: set only for the extent of one
                        // `check_core` call, and `push`/`pop` cannot run inside one.
        } = self;

        debug_assert_eq!(self.scopes.trail.len(), state.trail_position);
        debug_assert_eq!(self.asserted.assertions.len(), state.num_assertions);
        debug_assert_eq!(self.atoms.var_to_term.len(), state.num_vars);
        debug_assert_eq!(self.asserted.has_false_assertion, state.has_false_assertion);
        debug_assert_eq!(self.mbqi.num_quantifiers(), state.num_mbqi_quantifiers);
        debug_assert_eq!(
            self.ematch_engine.num_quantifiers(),
            state.num_ematch_quantifiers
        );
        debug_assert_eq!(self.quant.has_quantifiers, state.has_quantifiers);
        debug_assert_eq!(self.quant.quantifier_uf_funcs, state.quantifier_uf_funcs);
        debug_assert_eq!(self.bv_route.has_bv_arith_ops, state.has_bv_arith_ops);
        debug_assert_eq!(self.arrays.has_array_ops, state.has_array_ops);
        debug_assert_eq!(
            self.asserted.encode_depth_exceeded,
            state.encode_depth_exceeded
        );
        debug_assert_eq!(
            self.sets.set_terms_unconstrained,
            state.set_terms_unconstrained
        );
        debug_assert_eq!(self.ff.ff_terms_unconstrained, state.ff_terms_unconstrained);
        debug_assert_eq!(
            self.dt.axioms.dt_axioms_incomplete,
            state.dt_axioms_incomplete
        );
    }
}

/// Regression tests for [`FpConstraintCollector::collect`]'s conversion from
/// native recursion (no depth guard, no visited set) to an explicit worklist
/// with a `TermId`-keyed visited set – see `collect`'s doc comment for the
/// full rationale.
#[cfg(test)]
mod tests;
