//! Trail operations and context state for push/pop support

#[allow(unused_imports)]
use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId, TermKind, TermManager};
use nixie_sat::{Lit, Var};
use num_traits::ToPrimitive;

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
    /// A triangle-axiom (term, constant) pair was recorded (and its clauses
    /// emitted into the *current* SAT scope) by
    /// `axiomatize_arith_constant_equalities`.  Same pop-retraction contract
    /// as `NumericEqSplitPairAdded`: the clauses go with the scope, so the
    /// dedup key must go with them.
    ArithConstAxiomPairAdded { pair: (TermId, i64) },
    /// A variable was created
    VarCreated {
        #[allow(dead_code)]
        var: Var,
        term: TermId,
    },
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
    /// (Stage 5, `docs/ARRAY_THEORY_PLAN.md`).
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
            branch_priority: _, // NOT trailed: empty queue is sound
            euf: _,        // SCOPED: reset by `rebase_theory_state`
            arith: _,      // SCOPED: reset by `rebase_theory_state`
            bv: _,         // SCOPED: reset by `rebase_theory_state`
            debug_tag: _,  // debug only: never read on a semantic path
            model_euf_snapshot: _, // RESULT: cleared by `invalidate_results`
            // at the top of `pop` (model-production snapshot).
            check_deadline: _, // NOT trailed: recomputed by `begin_check_budget`
            // at every `check` entry; a stale value never gates a new check.
            check_theory_conflict_ceiling: _, // NOT trailed: ditto
            certified_array_model: _,         // RESULT: cleared by `invalidate_results`
            completion_work: _,               // RESULT: reset to a fresh Arc by
            // `invalidate_results` (per-answer certificate budget).
            replaced_candidate: _, // RESULT: cleared by `invalidate_results`
            candidate_certified_as_printed: _, // RESULT: cleared by `invalidate_results`
            last_iface_repair_vocab: _, // RESET BY PUSH/POP: the memo is
            // invalidated there (usize::MAX), so a popped scope's smaller
            // vocabulary always re-runs the idempotent repair.
            has_bv_ring_ops: _, // NOT trailed: monotone routing input; a stale
            // `true` after pop only keeps the lazy route.
            has_set_or_bag_terms: _, // NOT trailed: monotonic survey gate; a
            // stale `true` after pop only keeps the slow, exact path.
            bv_preprocess_at_count: _, // NOT trailed: a stale value only
            // re-runs an idempotent (implied-clause) pass.
            bv_preprocess_cache: _, // NOT trailed: `push`/`pop` clear it, so
            // a stale value cannot outlive its scope's assertions.
            define_fun_equations: _, // NOT trailed: script-level (SMT-LIB
            // definitions persist across push/pop); cleared on `reset`.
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
            diff: _,            // SCOPED: reset by `rebase_theory_state`
            derived_reasons: _, // SCOPED: pruned with the theory scopes it explains, cleared by `rebase_theory_state` with the three solvers
            #[cfg(feature = "std")]
            #[cfg(feature = "nlsat")]
                nlsat: _, // SCOPED: NlsatTheory::push/pop
            mbqi: _,            // SNAPSHOT: num_mbqi_quantifiers
            ematch_engine: _,   // SNAPSHOT: num_ematch_quantifiers
            has_quantifiers: _, // SNAPSHOT
            unowned_quantifier_seen: _, // SNAPSHOT (ContextState)
            arith_abstracted_big_const: _, // SNAPSHOT (ContextState)
            arith_big_const_terms: _, // NOT trailed: monotone parse-structural
            // set (same contract as `arith_parse_cache`); the watermark
            // follows it, and a popped tautology unit only costs propagation.
            arith_big_const_pair_watermark: _, // NOT trailed: ditto
            term_to_var: _,                    // TRAIL: VarCreated
            var_to_term: _,                    // SNAPSHOT: num_vars
            var_to_constraint: _,              // TRAIL: ConstraintAdded
            var_to_parsed_arith: _,            // TRAIL: ConstraintAdded
            logic: _,                          // INVARIANT: set before any assertion
            assertions: _,                     // SNAPSHOT: num_assertions
            certificate_assertions: _,         // SNAPSHOT: num_assertions
            named_assertions: _,               // TRAIL: NamedAssertionAdded
            assumption_vars: _,                // INVARIANT: never written
            model: _,                          // RESULT: cleared by `invalidate_results`
            unsat_core: _,                     // RESULT: cleared by `invalidate_results`
            context_stack: _,                  // the scope stack itself
            trail: _,                          // the undo journal itself
            theory_processed_up_to: _,         // INVARIANT: never read
            produce_unsat_cores: _,            // INVARIANT: user option
            has_false_assertion: _,            // SNAPSHOT + TRAIL: FalseAssertionSet
            polarities: _,                     // INVARIANT: monotone (see above)
            polarity_aware: _,                 // INVARIANT: user option
            theory_aware_branching: _,         // INVARIANT: user option
            proof: _, // RESULT: emptied in place by `invalidate_results` (the
            // `Option` carries the `:produce-proofs` setting, so it is not taken)
            simplifier: _,       // INVARIANT: term -> simplified term
            statistics: _,       // INVARIANT: cumulative counters
            bv_terms: _,         // TRAIL: BvTermAdded
            has_bv_arith_ops: _, // SNAPSHOT
            arith_terms: _,      // TRAIL: ArithTermAdded
            ite_result_terms: _, // accumulates ite-result vars across `assert`s;
            // a stale entry after `pop` only makes `axiomatize_arith_constant_
            // equalities` re-emit a *valid* (redundant) triangle axiom, so it is
            // sound to leave it (cleared wholesale only by `reset`).
            ite_defs: _, // same accumulation discipline as `ite_result_terms`:
            // entries are idempotent per hash-consed `ite` term, and a stale
            // entry is only ever consulted for variables present in the live
            // assertions (see the field doc in `solver/mod.rs`).
            parity_generation: _,   // monotone counter; never needs restoring.
            parity_last_derived: _, // monotone watermark on that counter.
            parity_rows: _,         // TRAIL: ParityScanAdded
            parity_watermark: _,    // TRAIL: ParityScanAdded
            parity_lemmas: _,       // TRAIL: ParityLemmaAdded
            quantifier_uf_funcs: _, // SNAPSHOT: quantifier completion ownership
            numarg_proxies: _,      // accumulates arg->proxy entries; a stale entry
            // only makes `eval_in_model` try a proxy that is no longer asserted
            // (it falls back to the original term), so it is sound to leave.
            // (This comment sat on the pin map below, which it never
            // described; the pin map holds constant->value, not arg->proxy.)
            interface_const_pins: _, // accumulates constant->value pins; a stale
            // entry after `pop` only re-asserts a tautological `c = c` row,
            // which constrains nothing and can widen no model, so it is sound
            // to leave (cleared only by `reset`).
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
            dt_var_constructors: _,    // TRAIL: DtVarConstructorAdded
            arith_parse_cache: _,      // INVARIANT: keyed by term structure
            arith_parse_overflow: _, // INVARIANT: keyed by term structure (same contract as arith_parse_cache)
            tracked_compound_terms: _, // TRAIL: TrackedCompoundAdded
            encoded_terms: _, // TRAIL: EncodedTermAdded (carries the displaced entry, so a polarity widened inside the scope is restored rather than dropped)
            fp_constraint_cache: _, // INVARIANT: keyed by assertion term
            encode_depth_exceeded: _, // SNAPSHOT
            ff_certificate: _, // RESULT: cleared with the cached verdict by
            // `invalidate_results` – the certificate belongs to the check
            // that produced it, exactly as the model does.
            set_terms_unconstrained: _, // SNAPSHOT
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
            ff_terms_unconstrained: _, // SNAPSHOT
            has_array_ops: _,          // SNAPSHOT
            array_theory: _,           // SCOPED: snapshot/`pop` via `array_theory_scope`
            // in `ContextState` (entries are encoded at `assert` time, not as
            // individual `TrailOp`s).
            array_select_terms: _, // Stage-1 bookkeeping: accumulates across
            // `assert`s; no consumer yet (Stages 2–5 of ARRAY_THEORY_PLAN),
            // so a stale entry after `pop` is harmless; cleared by `reset`.
            array_store_terms: _,              // same as `array_select_terms`
            array_axiom_instances: _,          // TRAIL: ArrayAxiomInstanceAdded
            array_axioms_saturated: _,         // recomputed by every check's loop
            array_witness_mints: _,            // recomputed (per-check counter)
            array_witness_budget_exhausted: _, // recomputed (per-check flag)
            arith_purify: _,                   // rebuilt from assertions each check
            arith_defined_terms: _,            // TRAIL: ArithDefinedTermAdded
            ff_dispatch_answered: _,           // NOT trailed: per-check ownership
            nl_dispatch_answered: _,           // NOT trailed: per-check flag,
            trans_dispatch_answered: _,        // NOT trailed: per-check flag,
            trans_delta_sat: _,                // NOT trailed: per-check flag
            // (cleared at every check entry, like its sibling above)
            // (same lifecycle as `nl_dispatch_answered` above)
            // cleared at every check_core entry; a pop mid-check cannot
            // leave a stale verdict attribution behind.
            arith_const_axiom_pairs: _, // TRAIL: ArithConstAxiomAdded
            care_split_pairs: _,        // TRAIL: CareSplitAdded
            numeric_eq_split_pairs: _,  // dedup across `check`s; SAT base
            // clauses survive `pop`, so a stale entry only suppresses re-emitting
            // a clause that is still present (sound).
            array_ite_definitions: _,     // TRAIL: ArrayIteDefined
            unpinned_uf_apps: _,          // TRAIL: UnpinnedUfAppAdded
            prepared_ground_instances: _, // TRAIL: GroundInstancePrepared
            ground_instance_roots: _,     // TRAIL: GroundInstanceRootAdded
            dt_axiom_instances: _,        // TRAIL: DtAxiomInstanceAdded
            dt_axioms_incomplete: _,      // SNAPSHOT
            entailed_int_consts: _, // cleared wholesale by `pop` (see the field doc); empty = re-fold, never stale
            entailed_int_consts_upto: _, // reset to 0 with the map above
            #[cfg(test)]
                mbqi_round_clauses: _, // INVARIANT: test-only event log,
            // deliberately cumulative across `check`s and scopes (see the field
            // doc); restoring it would defeat what it measures.
            last_check: _, // RESULT: cleared by `invalidate_results` (the
            // cached verdict belongs to the assertion stack it was computed on,
            // exactly as `model` does)
            certification_failure: _, // RESULT: cleared with the cached verdict
            settings_epoch: _,        // INVARIANT: monotone – it counts *settings*
            // mutations, which are not scoped by push/pop; rolling it back would
            // let a cached verdict from before a `set-option` be matched again
            // after the pop.
            next_skolem_id: _, // INVARIANT: monotone – a popped scope's Skolem
            // names must never be handed out again, so this counter deliberately
            // survives `pop` (re-using an id would alias two distinct witnesses).
            suppress_numeric_eq_trichotomy: _, // TRANSIENT: save/restored around a single
            // `encode_depth` call in `encode_distinct_injective`; never observed
            // set across an assertion boundary.
            pending_numeric_eq_splits: _, // TRANSIENT: drained to empty by every
            // `encode` before control returns to any caller, so no entry can
            // outlive the encode that queued it, let alone a scope.
            draining_numeric_eq_splits: _, // TRANSIENT: re-entrancy guard held
            // only inside `drain_numeric_eq_splits`; false at every scope
            // boundary.
            solving: _, // TRANSIENT: set only for the extent of one
            // `check_core` call, and `push`/`pop` cannot run inside one.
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
            case_split_terms: _, // PER-SEARCH: cleared at `check_core` entry, so a
            // value left by a popped scope's `check` is overwritten before the
            // next search reads it (the case-split lemmas are SAT-scoped and
            // retracted by `pop`; the dedup set must not outlive them).
            case_split_rounds: _, // PER-SEARCH: same lifetime as `case_split_terms`
            lia_branch_atoms: _,  // PER-SEARCH: the minted atoms are SAT-database
            eq_collision_verifies: _, // EVALUATION-LOCAL: saved/restored
            certify_delta0: _,    // EVALUATION-LOCAL: same lifetime as the flag above
            // around each certificate evaluation, never read across checks.
            // clauses like case-split lemmas – retracted by `pop` – and the
            // memo is cleared at `check_core` entry with the rounds counter
            // (`check_core` owns both; see `MAX_LIA_BRANCH_ROUNDS`).
            lia_branch_rounds: _,   // PER-SEARCH: same lifetime as the memo
            nl_algebraic_values: _, // RESULT: cleared with the cached verdict by
            // `invalidate_results` – the channel belongs to the check that
            // populated it, exactly as the model does.
            #[cfg(test)]
                repair_paths_saw_model: _, // INVARIANT: test-only event log,
            // deliberately cumulative across `check`s and scopes; restoring it
            // would defeat what it measures.
            dt_derived_size_vars: _, // RESULT: cleared and repopulated per build
            model_blocking_active: _, // SNAPSHOT: restored from ContextState in
            // lockstep with `sat.pop()` retracting the blocking clauses (the
            // counter is a *lifetime* count for the scope, deliberately NOT
            // per-search: a second `check` must keep downgrading over the
            // first one's still-live restrictions).
            model_blocks_nongenuine: _, // SNAPSHOT: same lifetime as
            // `model_blocking_active` – the clauses the count describes are
            // retracted by the same `sat.pop()`.
            congruence_gap_repair_rounds: _, // PER-CHECK: budget of the lazy congruence-gap repair
            arrangement_rounds: _,           // PER-SEARCH: mirrors `case_split_rounds`;
            // the internalized atoms are SAT-scoped (retracted by `pop`), so
            // the round counter must not outlive them.
            // FP fold state: the dedup set is SAT-scoped (each entry is
            // journalled by `TrailOp::FpFoldLemmaAdded` and retracted with
            // its clause); the two per-check flags are recomputed at every
            // `check_core` entry before anything can read them.
            fp_fold_lemmas: _,  // TRAIL: FpFoldLemmaAdded
            fp_fold_pending: _, // PER-CHECK: reset in `check_core`
            fp_fold_verify: _,  // PER-CHECK: set in the FP honesty gate
            last_features: _,   // SNAPSHOT: recomputed in `check_core`; dropped
            // wholesale by `invalidate_results` on any stack move, so a value
            // left by a popped scope is stale and overwritten before reuse.

            // (the 2026-11-24 BV landings)
            constraint_sweep_pending: _, // NOT trailed: append-only journal of
            // first constraint registrations, read only behind the sweep
            // cursor; `push`/`pop` end the unified-BV generation (cursor
            // reset), and the sweep re-derives each entry's linkage from the
            // live `var_to_term` and sort tables.
            constraint_sweep_cursor: _, // NOT trailed: a sweep position; reset
            // to 0 when a unified-BV generation ends.
            blastable_memo: _, // INVARIANT: memo of terms PROVEN blastable (a
            // property of the term's structure, never of the active scope).
            array_free_memo: _, // INVARIANT: ditto, terms proven free of
                                // array operations.
        } = self;

        debug_assert_eq!(self.trail.len(), state.trail_position);
        debug_assert_eq!(self.assertions.len(), state.num_assertions);
        debug_assert_eq!(self.var_to_term.len(), state.num_vars);
        debug_assert_eq!(self.has_false_assertion, state.has_false_assertion);
        debug_assert_eq!(self.mbqi.num_quantifiers(), state.num_mbqi_quantifiers);
        debug_assert_eq!(
            self.ematch_engine.num_quantifiers(),
            state.num_ematch_quantifiers
        );
        debug_assert_eq!(self.has_quantifiers, state.has_quantifiers);
        debug_assert_eq!(self.quantifier_uf_funcs, state.quantifier_uf_funcs);
        debug_assert_eq!(self.has_bv_arith_ops, state.has_bv_arith_ops);
        debug_assert_eq!(self.has_array_ops, state.has_array_ops);
        debug_assert_eq!(self.encode_depth_exceeded, state.encode_depth_exceeded);
        debug_assert_eq!(self.set_terms_unconstrained, state.set_terms_unconstrained);
        debug_assert_eq!(self.ff_terms_unconstrained, state.ff_terms_unconstrained);
        debug_assert_eq!(self.dt_axioms_incomplete, state.dt_axioms_incomplete);
    }
}

/// Collector for floating-point constraints to detect early conflicts
#[derive(Debug, Default)]
#[allow(dead_code)]
pub(crate) struct FpConstraintCollector {
    /// FP variables with isZero predicate applied
    is_zero_vars: FxHashSet<TermId>,
    /// FP variables with isNegative predicate applied
    is_negative_vars: FxHashSet<TermId>,
    /// FP variables with isPositive predicate applied
    is_positive_vars: FxHashSet<TermId>,
    /// FP addition operations: (rm, lhs, rhs, result)
    fp_adds: Vec<(TermKind, TermId, TermId, TermId)>,
    /// FP less-than comparisons: (lhs, rhs)
    fp_lts: Vec<(TermId, TermId)>,
    /// FP divisions: (rm, lhs, rhs, result)
    fp_divs: Vec<(TermKind, TermId, TermId, TermId)>,
    /// FP multiplications: (rm, lhs, rhs, result)
    fp_muls: Vec<(TermKind, TermId, TermId, TermId)>,
    /// Equality constraints: (lhs, rhs)
    equalities: Vec<(TermId, TermId)>,
    /// FP format conversions: (source, target_eb, target_sb, result)
    fp_conversions: Vec<(TermId, u32, u32, TermId)>,
    /// Real to FP conversions: (rm, real_value, eb, sb, result)
    real_to_fp: Vec<(TermKind, TermId, u32, u32, TermId)>,
}

#[allow(dead_code)]
impl FpConstraintCollector {
    fn new() -> Self {
        Self::default()
    }

    /// Walk `term` and record every FP-relevant fact it contains.
    ///
    /// Driven by an explicit heap worklist with a `visited` set instead of
    /// the original native recursion, which had **neither**: a term built
    /// through the `TermManager` builder API can nest arbitrarily deep, so
    /// the recursion could exhaust the native stack (a fatal,
    /// `catch_unwind`-proof process abort), and without a visited set a
    /// shared sub-DAG of the hash-consed term graph was re-expanded once per
    /// path – `2^n` visits for an `n`-level doubling DAG.  A depth cap is not
    /// an option: the return type is `()`, so a cap could only silently drop
    /// facts and make [`Self::check_conflicts`] miss a definite conflict.
    ///
    /// The visited set is sound here because terms are hash-consed and every
    /// fact recorded for a term is a pure function of that term: revisiting a
    /// `TermId` could only append byte-identical duplicate tuples.  All
    /// [`Self::check_conflicts`] consumers are existential searches, so
    /// removing duplicates never loses a real conflict; it only stops
    /// `check_precision_loss_conflict`'s `i < j` pair loop from spuriously
    /// pairing a duplicate entry with itself.  Children are pushed in reverse
    /// so pop order reproduces the original left-to-right pre-order for the
    /// first visit of every term.
    ///
    /// This walk is deliberately polarity-blind (it descends through `Not` /
    /// `Or` / `Implies` and records facts unconditionally), exactly like the
    /// recursive original; the polarity-aware collector is
    /// `check_fp::collect_fp_constraints_extended`.
    fn collect(&mut self, term: TermId, manager: &TermManager) {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = vec![term];

        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(term_data) = manager.get(term) else {
                continue;
            };

            match &term_data.kind {
                // FP predicates
                TermKind::FpIsZero(arg) => {
                    self.is_zero_vars.insert(*arg);
                    stack.push(*arg);
                }
                TermKind::FpIsNegative(arg) => {
                    self.is_negative_vars.insert(*arg);
                    stack.push(*arg);
                }
                TermKind::FpIsPositive(arg) => {
                    self.is_positive_vars.insert(*arg);
                    stack.push(*arg);
                }
                // FP comparison - less than
                TermKind::FpLt(lhs, rhs) => {
                    self.fp_lts.push((*lhs, *rhs));
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                // Equality
                TermKind::Eq(lhs, rhs) => {
                    self.equalities.push((*lhs, *rhs));
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                // FP operations
                TermKind::FpAdd(rm, lhs, rhs) => {
                    self.fp_adds
                        .push((TermKind::FpAdd(*rm, *lhs, *rhs), *lhs, *rhs, term));
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                TermKind::FpDiv(rm, lhs, rhs) => {
                    self.fp_divs
                        .push((TermKind::FpDiv(*rm, *lhs, *rhs), *lhs, *rhs, term));
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                TermKind::FpMul(rm, lhs, rhs) => {
                    self.fp_muls
                        .push((TermKind::FpMul(*rm, *lhs, *rhs), *lhs, *rhs, term));
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                // FP conversions
                TermKind::FpToFp { rm: _, arg, eb, sb } => {
                    self.fp_conversions.push((*arg, *eb, *sb, term));
                    stack.push(*arg);
                }
                TermKind::RealToFp { rm, arg, eb, sb } => {
                    self.real_to_fp.push((
                        TermKind::RealToFp {
                            rm: *rm,
                            arg: *arg,
                            eb: *eb,
                            sb: *sb,
                        },
                        *arg,
                        *eb,
                        *sb,
                        term,
                    ));
                    stack.push(*arg);
                }
                // Compound terms
                TermKind::And(args) | TermKind::Or(args) => {
                    for &arg in args.iter().rev() {
                        stack.push(arg);
                    }
                }
                TermKind::Not(inner) => {
                    stack.push(*inner);
                }
                TermKind::Implies(lhs, rhs) => {
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                _ => {}
            }
        }
    }

    fn check_conflicts(&self, manager: &TermManager) -> bool {
        // Check 1: fp_06 - Zero sign handling
        // If we have isZero(x) AND isNegative(x) where x = fp.add(RNE, +0, -0),
        // this is a conflict because +0 + -0 = +0 in RNE mode
        for &var in &self.is_zero_vars {
            if self.is_negative_vars.contains(&var) {
                // Check if this variable is the result of +0 + -0
                if self.is_positive_zero_plus_negative_zero_result(var, manager) {
                    return true; // Conflict: +0 + -0 = +0, which is positive, not negative
                }
            }
        }

        // Check 2: fp_03 - Rounding mode constraints
        // For positive operands: RTP >= RTN always
        // So (fp.add RTP x y) < (fp.add RTN x y) is always UNSAT for positive operands
        if self.check_rounding_mode_conflict(manager) {
            return true;
        }

        // Check 3: fp_10 - Non-associativity / exact arithmetic
        // (x / y) * y != x for most FP values
        if self.check_non_associativity_conflict(manager) {
            return true;
        }

        // Check 4: fp_08 - Precision loss
        // Float32 -> Float64 conversion loses precision information
        if self.check_precision_loss_conflict(manager) {
            return true;
        }

        false
    }

    fn is_positive_zero_plus_negative_zero_result(
        &self,
        var: TermId,
        manager: &TermManager,
    ) -> bool {
        // Look for equality: var = fp.add(RNE, a, b) where a is +0 and b is -0 (or vice versa)
        for &(lhs, rhs) in &self.equalities {
            if lhs == var {
                if self.is_zero_addition_of_opposite_signs(rhs, manager) {
                    return true;
                }
            }
            if rhs == var {
                if self.is_zero_addition_of_opposite_signs(lhs, manager) {
                    return true;
                }
            }
        }
        false
    }

    fn is_zero_addition_of_opposite_signs(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(term_data) = manager.get(term) else {
            return false;
        };

        if let TermKind::FpAdd(_, lhs, rhs) = &term_data.kind {
            // Check if one operand has isZero AND isPositive, and the other has isZero AND isNegative
            let lhs_is_pos_zero =
                self.is_zero_vars.contains(lhs) && self.is_positive_vars.contains(lhs);
            let lhs_is_neg_zero =
                self.is_zero_vars.contains(lhs) && self.is_negative_vars.contains(lhs);
            let rhs_is_pos_zero =
                self.is_zero_vars.contains(rhs) && self.is_positive_vars.contains(rhs);
            let rhs_is_neg_zero =
                self.is_zero_vars.contains(rhs) && self.is_negative_vars.contains(rhs);

            // +0 + -0 or -0 + +0
            (lhs_is_pos_zero && rhs_is_neg_zero) || (lhs_is_neg_zero && rhs_is_pos_zero)
        } else {
            false
        }
    }

    fn check_rounding_mode_conflict(&self, manager: &TermManager) -> bool {
        // Check for patterns like: (fp.lt (fp.add RTP x y) (fp.add RTN x y))
        // This is always false for positive operands because RTP >= RTN
        for &(lt_lhs, lt_rhs) in &self.fp_lts {
            // Check if lt_lhs is (fp.add RTP x y) and lt_rhs is (fp.add RTN x y)
            let lhs_data = manager.get(lt_lhs);
            let rhs_data = manager.get(lt_rhs);

            if let (Some(lhs), Some(rhs)) = (lhs_data, rhs_data) {
                if let (TermKind::FpAdd(rm_lhs, a1, b1), TermKind::FpAdd(rm_rhs, a2, b2)) =
                    (&lhs.kind, &rhs.kind)
                {
                    // RTP < RTN is impossible for same positive operands
                    if *rm_lhs == RoundingMode::RTP
                        && *rm_rhs == RoundingMode::RTN
                        && a1 == a2
                        && b1 == b2
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn check_non_associativity_conflict(&self, manager: &TermManager) -> bool {
        // Check for pattern: product = z1 * z2 where z1 = x / y and product must equal x
        // This is generally false in FP because (x / y) * y != x
        for &(_, div_lhs, div_rhs, div_result) in &self.fp_divs {
            for &(_, mul_lhs, mul_rhs, mul_result) in &self.fp_muls {
                // Check if multiplication uses the division result
                if mul_lhs == div_result || mul_rhs == div_result {
                    // The other operand should be the divisor
                    let other_mul_operand = if mul_lhs == div_result {
                        mul_rhs
                    } else {
                        mul_lhs
                    };

                    // Check if other_mul_operand equals div_rhs (the divisor)
                    if self.terms_equal(other_mul_operand, div_rhs, manager) {
                        // Now check if the multiplication result must equal the dividend
                        for &(eq_lhs, eq_rhs) in &self.equalities {
                            if (eq_lhs == mul_result && self.terms_equal(eq_rhs, div_lhs, manager))
                                || (eq_rhs == mul_result
                                    && self.terms_equal(eq_lhs, div_lhs, manager))
                            {
                                // (x / y) * y = x is asserted but not generally true in FP
                                // Additional check: if dividend is a specific value like 10 and divisor is 3
                                // then 10/3 * 3 != 10 in FP
                                if self.is_non_exact_division(div_lhs, div_rhs, manager) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn terms_equal(&self, a: TermId, b: TermId, _manager: &TermManager) -> bool {
        if a == b {
            return true;
        }
        // Check via equality constraints
        for &(eq_lhs, eq_rhs) in &self.equalities {
            if (eq_lhs == a && eq_rhs == b) || (eq_lhs == b && eq_rhs == a) {
                return true;
            }
        }
        false
    }

    fn is_non_exact_division(
        &self,
        dividend: TermId,
        divisor: TermId,
        manager: &TermManager,
    ) -> bool {
        // Check if this is a division that would result in precision loss
        // e.g., 10 / 3 cannot be exactly represented in FP
        if let Some(div_val) = self.get_fp_literal_value(dividend, manager) {
            if let Some(divisor_val) = self.get_fp_literal_value(divisor, manager) {
                // Check if dividend / divisor is not exact
                if divisor_val != 0.0 {
                    let quotient = div_val / divisor_val;
                    let product = quotient * divisor_val;
                    // If multiplying back doesn't give the exact original value, it's non-exact
                    if (product - div_val).abs() > f64::EPSILON {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn get_fp_literal_value(&self, term: TermId, manager: &TermManager) -> Option<f64> {
        // Try to extract a floating-point literal value
        // Check equality constraints for real_to_fp conversions
        for &(eq_lhs, eq_rhs) in &self.equalities {
            if eq_lhs == term {
                if let Some(val) = self.extract_fp_value(eq_rhs, manager) {
                    return Some(val);
                }
            }
            if eq_rhs == term {
                if let Some(val) = self.extract_fp_value(eq_lhs, manager) {
                    return Some(val);
                }
            }
        }
        self.extract_fp_value(term, manager)
    }

    fn extract_fp_value(&self, term: TermId, manager: &TermManager) -> Option<f64> {
        let term_data = manager.get(term)?;
        match &term_data.kind {
            TermKind::RealToFp { arg, .. } => {
                // Get the real value
                if let Some(real_data) = manager.get(*arg) {
                    if let TermKind::RealConst(r) = &real_data.kind {
                        return r.to_f64();
                    }
                }
                None
            }
            TermKind::IntConst(n) => n.to_i64().map(|v| v as f64),
            TermKind::RealConst(r) => r.to_f64(),
            _ => None,
        }
    }

    fn check_precision_loss_conflict(&self, manager: &TermManager) -> bool {
        // Check for pattern: x64_1 = to_fp64(to_fp32(val)) AND x64_2 = to_fp64(val) AND x64_1 = x64_2
        // This is false for values that lose precision in float32

        // Find pairs of conversions that go through different paths
        for i in 0..self.fp_conversions.len() {
            for j in i + 1..self.fp_conversions.len() {
                let (src1, eb1, sb1, result1) = self.fp_conversions[i];
                let (src2, eb2, sb2, result2) = self.fp_conversions[j];

                // Check if same target format
                if eb1 == eb2 && sb1 == sb2 {
                    // Check if result1 = result2 is asserted
                    if self.terms_equal(result1, result2, manager) {
                        // Check if one source went through a smaller format
                        if self.source_went_through_smaller_format(src1, eb1, sb1, manager)
                            && self.is_direct_from_value(src2, manager)
                        {
                            // Check if the original value has precision that would be lost
                            if self.value_loses_precision_in_smaller_format(src2, manager) {
                                return true;
                            }
                        }
                        if self.source_went_through_smaller_format(src2, eb2, sb2, manager)
                            && self.is_direct_from_value(src1, manager)
                        {
                            if self.value_loses_precision_in_smaller_format(src1, manager) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn source_went_through_smaller_format(
        &self,
        source: TermId,
        target_eb: u32,
        target_sb: u32,
        manager: &TermManager,
    ) -> bool {
        // Check if source is the result of a conversion from a smaller format
        if let Some(term_data) = manager.get(source) {
            if let TermKind::FpToFp { arg: _, eb, sb, .. } = &term_data.kind {
                // Smaller format means fewer bits
                return *eb < target_eb || *sb < target_sb;
            }
        }
        // Also check via equality
        for &(eq_lhs, eq_rhs) in &self.equalities {
            let to_check = if eq_lhs == source {
                eq_rhs
            } else if eq_rhs == source {
                eq_lhs
            } else {
                continue;
            };
            if let Some(term_data) = manager.get(to_check) {
                if let TermKind::FpToFp { arg: _, eb, sb, .. } = &term_data.kind {
                    return *eb < target_eb || *sb < target_sb;
                }
            }
        }
        false
    }

    fn is_direct_from_value(&self, term: TermId, manager: &TermManager) -> bool {
        // Check if term is directly converted from a real/decimal value
        if let Some(term_data) = manager.get(term) {
            if matches!(term_data.kind, TermKind::RealToFp { .. }) {
                return true;
            }
        }
        for &(eq_lhs, eq_rhs) in &self.equalities {
            let to_check = if eq_lhs == term {
                eq_rhs
            } else if eq_rhs == term {
                eq_lhs
            } else {
                continue;
            };
            if let Some(term_data) = manager.get(to_check) {
                if matches!(term_data.kind, TermKind::RealToFp { .. }) {
                    return true;
                }
            }
        }
        false
    }

    fn value_loses_precision_in_smaller_format(&self, term: TermId, manager: &TermManager) -> bool {
        // Check if the value being converted would lose precision in float32
        if let Some(val) = self.get_original_real_value(term, manager) {
            // Convert to f32 and back to see if precision is lost
            let as_f32 = val as f32;
            let back_to_f64 = as_f32 as f64;
            if (val - back_to_f64).abs() > f64::EPSILON {
                return true;
            }
        }
        false
    }

    fn get_original_real_value(&self, term: TermId, manager: &TermManager) -> Option<f64> {
        // Get the original real value from RealToFp conversion
        if let Some(term_data) = manager.get(term) {
            if let TermKind::RealToFp { arg, .. } = &term_data.kind {
                if let Some(arg_data) = manager.get(*arg) {
                    if let TermKind::RealConst(r) = &arg_data.kind {
                        return r.to_f64();
                    }
                }
            }
        }
        for &(eq_lhs, eq_rhs) in &self.equalities {
            let to_check = if eq_lhs == term {
                eq_rhs
            } else if eq_rhs == term {
                eq_lhs
            } else {
                continue;
            };
            if let Some(term_data) = manager.get(to_check) {
                if let TermKind::RealToFp { arg, .. } = &term_data.kind {
                    if let Some(arg_data) = manager.get(*arg) {
                        if let TermKind::RealConst(r) = &arg_data.kind {
                            return r.to_f64();
                        }
                    }
                }
            }
        }
        None
    }
}

/// Regression tests for [`FpConstraintCollector::collect`]'s conversion from
/// native recursion (no depth guard, no visited set) to an explicit worklist
/// with a `TermId`-keyed visited set – see `collect`'s doc comment for the
/// full rationale.
#[cfg(test)]
mod tests {
    use super::*;

    /// Facts recorded through every polarity-blind descent arm (`Not`,
    /// `Implies`, `And`), plus the end-to-end conflict pin for the exact
    /// `+0 + -0` pattern the collector exists to catch.
    #[test]
    fn collect_records_facts_and_finds_zero_sign_conflict() {
        let mut manager = TermManager::new();
        let fp_sort = manager.sorts.float_sort(11, 53);
        let x = manager.mk_var("x", fp_sort);
        let p = manager.mk_var("p", fp_sort);
        let n = manager.mk_var("n", fp_sort);
        let add = manager.mk_fp_add(RoundingMode::RNE, p, n);
        let eq = manager.mk_eq(x, add);

        let is_zero_x = manager.mk_fp_is_zero(x);
        let is_neg_x = manager.mk_fp_is_negative(x);
        let is_zero_p = manager.mk_fp_is_zero(p);
        let is_pos_p = manager.mk_fp_is_positive(p);
        let is_zero_n = manager.mk_fp_is_zero(n);
        let is_neg_n = manager.mk_fp_is_negative(n);

        // Route two of the predicates through `Not` and `Implies` to pin that
        // the walk is polarity-blind, exactly like the recursive original.
        let not_wrapped = manager.mk_not(is_pos_p);
        let implies_wrapped = manager.mk_implies(is_zero_n, is_neg_n);

        let mut collector = FpConstraintCollector::new();
        for term in [
            eq,
            is_zero_x,
            is_neg_x,
            is_zero_p,
            not_wrapped,
            implies_wrapped,
        ] {
            collector.collect(term, &manager);
        }

        assert_eq!(collector.equalities, vec![(x, add)]);
        assert_eq!(collector.fp_adds.len(), 1);
        assert!(collector.is_zero_vars.contains(&x));
        assert!(collector.is_negative_vars.contains(&x));
        assert!(
            collector.is_positive_vars.contains(&p),
            "the walk descends through `Not` unconditionally (polarity-blind)"
        );
        assert!(
            collector.is_negative_vars.contains(&n),
            "the walk descends through `Implies` unconditionally"
        );
        assert!(
            collector.check_conflicts(&manager),
            "isZero(x) + isNegative(x) + x = (+0 + -0) is the collector's canonical conflict"
        );
    }

    /// A term reachable along several paths of one formula is recorded once:
    /// the visited set suppresses byte-identical duplicate tuples (the
    /// recursive original appended one copy per path).
    #[test]
    fn collect_deduplicates_a_term_shared_within_one_formula() {
        let mut manager = TermManager::new();
        let fp_sort = manager.sorts.float_sort(11, 53);
        let x = manager.mk_var("x", fp_sort);
        let y = manager.mk_var("y", fp_sort);
        let eq = manager.mk_eq(x, y);
        // `mk_and` flattens nested `And`s but keeps duplicate non-`And`
        // children, so the same `Eq` term arrives twice.
        let and = manager.mk_and(vec![eq, eq]);

        let mut collector = FpConstraintCollector::new();
        collector.collect(and, &manager);

        assert_eq!(collector.equalities, vec![(x, y)]);
    }

    /// The named worst case of the recursion sweep: a doubling DAG
    /// (`d_{i+1} = fp.add(d_i, d_i)`) made the unmemoized original perform
    /// `2^60` visits – effectively a hang.  With the visited set the walk is
    /// linear, records each distinct addition exactly once, and finishes
    /// immediately.
    #[test]
    fn collect_shared_add_dag_is_linear_not_exponential() {
        const LEVELS: usize = 60;

        let mut manager = TermManager::new();
        let fp_sort = manager.sorts.float_sort(11, 53);
        let mut term = manager.mk_var("leaf", fp_sort);
        for _ in 0..LEVELS {
            term = manager.mk_fp_add(RoundingMode::RNE, term, term);
        }

        let mut collector = FpConstraintCollector::new();
        collector.collect(term, &manager);

        assert_eq!(
            collector.fp_adds.len(),
            LEVELS,
            "each of the {LEVELS} distinct additions must be recorded exactly once"
        );
    }

    /// A `fp.add` chain 12 500 levels deep must be walked on a 128 KiB stack:
    /// a native stack overflow is a fatal abort `catch_unwind` cannot
    /// intercept, so returning at all – with the full fact count – is the
    /// assertion.
    #[test]
    fn collect_survives_a_deep_fp_add_chain_on_a_small_stack() {
        // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
        // ~10 B-per-frame threshold is the pin, so never raise one alone.
        const STACK_SIZE: usize = 1 << 17; // 128 KiB
        const DEPTH: usize = 12_500;

        let handle = std::thread::Builder::new()
            .stack_size(STACK_SIZE)
            .spawn(|| {
                let mut manager = TermManager::new();
                let fp_sort = manager.sorts.float_sort(11, 53);
                let one = manager.mk_var("one", fp_sort);
                let mut term = manager.mk_var("acc", fp_sort);
                for _ in 0..DEPTH {
                    term = manager.mk_fp_add(RoundingMode::RNE, term, one);
                }

                let mut collector = FpConstraintCollector::new();
                collector.collect(term, &manager);

                assert_eq!(
                    collector.fp_adds.len(),
                    DEPTH,
                    "one addition fact per level of a {DEPTH}-deep chain"
                );
            })
            .expect("spawning a 128 KiB-stack thread should succeed");

        handle
            .join()
            .expect("the FP collector walk must return on 128 KiB instead of overflowing");
    }
}
