//! MBQI Integration with Main Solver
//!
//! This module handles the integration of MBQI with the main SMT solver.
//! It provides callbacks, communication interfaces, and coordination logic.

#![allow(missing_docs)]

#[allow(unused_imports)]
use crate::prelude::*;
use core::fmt;
use nixie_core::ast::traversal::collect_free_vars_including_patterns;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::interner::Spur;
use nixie_core::sort::{SortId, SortKind};
#[cfg(feature = "std")]
use nixie_time::{Duration, Instant};
use smallvec::SmallVec;

use super::conflict_driven::ConflictScores;
use super::counterexample::CounterExampleGenerator;
use super::finite_model::FiniteModelFinder;
use super::heuristics::MBQIBudget;
use super::instantiation::InstantiationEngine;
use super::lazy_instantiation::LazyInstantiator;
use super::model_checker::{MinedFalsifier, ModelCheckOutcome, ModelChecker};
use super::model_completion::CompletedModel;
use super::model_completion::ModelCompleter;
use super::sat_certify;
use super::{
    Instantiation, InstantiationReason, MBQIResult, MBQIStats, QuantifiedFormula, QuantifierId,
};

mod goal;
mod search_state;

pub use search_state::MbqiSearchCheckpoint;

/// Upper bound on the number of candidate values the counterexample generator
/// enumerates per bound variable.
///
/// This MUST stay in sync with
/// [`CounterExampleGenerator::max_candidates_per_var`](super::counterexample).
/// It is used to decide whether a *finite* domain (e.g. a small uninterpreted
/// sort universe) was enumerated *exhaustively*: only then can the absence of a
/// counterexample be reported as a genuine `Satisfied` (sat) result. A finite
/// sample over an infinite or incompletely-enumerated domain proves nothing.
const FINITE_ENUM_LIMIT: usize = 10;

/// Upper bound on the number of candidate *tuples* (cartesian-product
/// combinations across all bound variables) the counterexample generator
/// enumerates for a single quantifier.
///
/// This MUST stay in sync with the `max_cex_per_quantifier * 20` bound passed
/// to [`CounterExampleGenerator::enumerate_combinations`](super::counterexample)
/// from `generate` (currently `5 * 20 = 100`).
///
/// Enumeration is truncated once this many combinations have been produced, and
/// the generator does **not** lower `all_evaluations_ground` on that truncation
/// (the odometer varies variable 0 fastest, so trailing variables never leave
/// their first candidate).  Therefore, even when every individual bound variable
/// ranges over a genuinely finite domain, the absence of a counterexample proves
/// satisfaction **only** when the *product* of the per-variable candidate-domain
/// sizes does not exceed this cap -- otherwise some tuples were never tried and
/// `Satisfied` (sat) would be unsound.
const COMBINATION_ENUM_CAP: usize = 100;

/// Upper bound on the number of instantiation tuples the SAT-certification pass
/// ([`super::sat_certify`]) enumerates per quantifier.
///
/// Certification enumerates the *complete* relevant / bounded domain (never a
/// truncated sample), so this cap bounds work without affecting soundness: a
/// quantifier whose relevant domain exceeds the cap is simply reported
/// ineligible and handled by the normal path.  It comfortably covers the target
/// benchmarks (e.g. two Int variables bounded to `[0, 10]` give 121 tuples).
const SAT_CERTIFY_CAP: usize = 4096;

/// Callback trait for solver communication
pub trait SolverCallback: fmt::Debug {
    /// Called when new instantiations are generated
    fn on_instantiation(&mut self, inst: &Instantiation);

    /// Called when a conflict is detected
    fn on_conflict(&mut self, quantifier: TermId, reason: &[TermId]);

    /// Called when MBQI starts a new round
    fn on_round_start(&mut self, round: usize);

    /// Called when MBQI completes a round
    fn on_round_end(&mut self, round: usize, result: &MBQIResult);

    /// Check if solver should stop (e.g., timeout)
    fn should_stop(&self) -> bool;
}

/// MBQI integration manager
#[derive(Debug)]
pub struct MBQIIntegration {
    /// Model completer
    model_completer: ModelCompleter,
    pub(crate) publication_candidate: Option<CompletedModel>,
    /// Instantiation engine
    instantiation_engine: InstantiationEngine,
    /// Lazy instantiator
    lazy_instantiator: LazyInstantiator,
    /// Finite model finder
    finite_model_finder: FiniteModelFinder,
    /// Counterexample generator
    cex_generator: CounterExampleGenerator,
    /// Z3-style nested-solver model checker (see `model_checker`)
    model_checker: ModelChecker,
    /// Model-repair blocking clauses collected during the current round
    /// (Z3's `add_blocking_clause` analogue, adapted to nixie's
    /// architecture): one commitment set per duplicate falsifier whose
    /// evaluation consumed only ground-model facts.  Drained by the
    /// solver after the round; each becomes the clause
    /// `or_i (atom_i != value_i)`, excluding the arrangement the
    /// falsification rested on from the next candidate model.
    model_repair_clauses: Vec<Vec<(TermId, TermId)>>,
    /// Logic hint for the nested solver ("UFLRA", ...), set by
    /// [`MBQIIntegration::set_logic_hint`].
    logic_hint: Option<String>,
    /// Tracked quantifiers
    quantifiers: Vec<QuantifiedFormula>,
    /// Generated instantiations (for deduplication)
    generated_instantiations: FxHashMap<InstantiationKey, usize>,
    /// Extra candidate terms per sort (e.g. Skolem function applications)
    extra_candidates: FxHashMap<SortId, Vec<TermId>>,
    /// Whether blind instantiation has been attempted (one-shot guard)
    blind_attempted: bool,
    /// Current round number
    current_round: usize,
    /// Lifetime round-consumption counter (STATS reporting): unlike
    /// `current_round`, NEVER rewound by `restore_search_state` – the
    /// per-check round counter is search state, the report is a stat.
    rounds_consumed_total: usize,
    /// Per-round instantiation budget.
    budget: MBQIBudget,
    /// Conflict-driven quantifier activity.
    conflict_scores: ConflictScores,
    /// Maximum rounds
    max_rounds: usize,
    /// Set only by the explicit `mbqi-max-rounds` option (NOT by the
    /// test-only `set_max_rounds`): reaching `max_rounds` then ends the
    /// solve instead of merely disabling further MBQI rounds.
    hard_round_limit: bool,
    /// Time limit
    #[cfg(feature = "std")]
    time_limit: Option<Duration>,
    /// Start time
    #[cfg(feature = "std")]
    start_time: Option<Instant>,
    /// Statistics
    stats: MBQIStats,
    /// Quantifiers whose defining role a constructor/hint table currently
    /// owns (the last completion's `constructor_sources`).  The solver
    /// suspends these in the E-matching engine: a trigger match at a
    /// compound term mints the next compound level (the chase the tables
    /// exist to kill), while the table plus its semantic-domain pins
    /// already cover every relevant tuple.  Refreshed every round;
    /// `clear()` empties it with the rest of the per-solve state.
    active_table_quantifiers: FxHashSet<TermId>,
    /// Whether the previous round ended barren (no fresh instantiation
    /// anywhere) – the static-model signal that arms the convergence
    /// dividend (see `ModelChecker::refund_on_barren_round`).
    last_round_barren: bool,
    /// Consecutive barren rounds without a verdict – two arms the
    /// targeted cardinality escalation (see
    /// `ModelCompleter::thaw_axes_only`).
    barren_streak: u32,
    /// The search's quantifier-free assertions, for the assertion gate
    /// (see [`Self::ground_assertions_hold`]): the completed structure
    /// is `sat`-worthy only if it *evaluates* them true, not merely if
    /// the ground solver's own model (its source) did.
    ground_assertions: Vec<TermId>,
    goal_assertions: Vec<TermId>,
    unnamed_only: bool,
    /// Cached answer to [`Self::goal_uses_constructor_tables`] – a
    /// static property of the quantifier set, invalidated whenever the
    /// set changes.
    tables_goal_cache: Option<bool>,
    /// The readback's assertion-mentioned compound/representative pairs
    /// (see [`Self::note_compound_representations`]).
    compound_representations: Vec<(TermId, TermId)>,
    /// Per-assertion violation counts (the gate's repair-arm arming):
    /// the asserted-equality materialization fires only on a
    /// *persistent* violation – the second and later rounds the same
    /// assertion fails against the completed structure.  A round-1
    /// violation is the rows still in flux (the structure has not yet
    /// converged to anything), and materializing the equality pin there
    /// derails the row search exactly like the round-1 export did
    /// (measured on set16: `sat` -> `unknown` with the always-adopt
    /// gate).
    gate_violations_seen: FxHashMap<TermId, u32>,
    /// Whether the gate's materialization has fired this search (the
    /// literal-binding channel's arming signal – see
    /// `CompletedModel::literal_channel_armed`).
    gate_materialized: bool,
}

impl MBQIIntegration {
    /// Create a new MBQI integration
    pub fn new() -> Self {
        Self {
            model_completer: ModelCompleter::new(),
            publication_candidate: None,
            instantiation_engine: InstantiationEngine::new(),
            lazy_instantiator: LazyInstantiator::new(),
            finite_model_finder: FiniteModelFinder::new(),
            cex_generator: CounterExampleGenerator::new(),
            model_checker: ModelChecker::new(),
            model_repair_clauses: Vec::new(),
            logic_hint: None,
            quantifiers: Vec::new(),
            generated_instantiations: FxHashMap::default(),
            extra_candidates: FxHashMap::default(),
            blind_attempted: false,
            current_round: 0,
            rounds_consumed_total: 0,
            budget: MBQIBudget::new(1024),
            conflict_scores: ConflictScores::new(0.95),
            active_table_quantifiers: FxHashSet::default(),
            last_round_barren: false,
            barren_streak: 0,
            ground_assertions: Vec::new(),
            goal_assertions: Vec::new(),
            unnamed_only: false,
            tables_goal_cache: None,
            compound_representations: Vec::new(),
            gate_violations_seen: FxHashMap::default(),
            gate_materialized: false,
            max_rounds: 100,
            hard_round_limit: false,
            #[cfg(feature = "std")]
            time_limit: Some(Duration::from_secs(60)),
            #[cfg(feature = "std")]
            start_time: None,
            stats: MBQIStats::new(),
        }
    }

    /// Add a quantified formula
    pub fn add_quantifier(&mut self, term: TermId, manager: &TermManager) {
        self.tables_goal_cache = None;
        let Some(t) = manager.get(term) else {
            return;
        };

        match &t.kind {
            nixie_core::ast::TermKind::Forall { vars, body, .. } => {
                let bound_vars: SmallVec<[(Spur, SortId); 4]> = vars.iter().copied().collect();
                self.quantifiers
                    .push(QuantifiedFormula::new(term, bound_vars, *body, true));
                self.stats.num_quantifiers += 1;
            }
            nixie_core::ast::TermKind::Exists { vars, body, .. } => {
                let bound_vars: SmallVec<[(Spur, SortId); 4]> = vars.iter().copied().collect();
                self.quantifiers
                    .push(QuantifiedFormula::new(term, bound_vars, *body, false));
                self.stats.num_quantifiers += 1;
            }
            _ => {}
        }
    }

    /// Register a **boundary** universal with its propositional guard: the
    /// quantifier is not unconditionally asserted (it sits behind a
    /// disjunction, an `ite` arm, ...), so its instances are only valid as
    /// guarded clauses `(!q | body[t])` – which is still valid in every
    /// model, because `q`'s meaning *is* the quantified formula.
    pub fn add_guarded_quantifier(
        &mut self,
        term: TermId,
        guard: nixie_sat::Lit,
        manager: &TermManager,
    ) {
        let Some(t) = manager.get(term) else {
            return;
        };
        if let nixie_core::ast::TermKind::Forall { vars, body, .. } = &t.kind {
            // A quantifier that is also spine-registered keeps its stronger
            // unguarded registration; do not track it twice.
            if self.quantifiers.iter().any(|q| q.term == term) {
                return;
            }
            self.tables_goal_cache = None;
            let bound_vars: SmallVec<[(Spur, SortId); 4]> = vars.iter().copied().collect();
            let mut qf = QuantifiedFormula::new(term, bound_vars, *body, true);
            qf.guard = Some(guard);
            self.quantifiers.push(qf);
            self.stats.num_quantifiers += 1;
        }
    }

    /// Record which boundary quantifiers' branches the SAT core currently
    /// commits FALSE (vacuously satisfied) – refreshed by the solver before
    /// each MBQI round.  An inactive guard makes the round skip the
    /// quantifier's counterexample search entirely: its guarded instances
    /// are inert under `!q`, and searching them would only starve the loop
    /// toward `unknown`.
    pub fn sync_guard_commitments(&mut self, inactive: &FxHashSet<TermId>) {
        for q in &mut self.quantifiers {
            q.guard_inactive = q.guard.is_some() && inactive.contains(&q.term);
        }
    }

    /// Remember the logic name so the nested model-checker solver routes its
    /// theories the same way the outer solver does.
    pub fn set_logic_hint(&mut self, logic: &str) {
        self.logic_hint = Some(logic.to_string());
    }

    /// Register the search's quantifier-free assertions (the assertion
    /// gate's input – see `Self::ground_assertions_hold`).  Called once
    /// per search by the solver; cleared with the rest of the per-search
    /// state.
    pub fn set_ground_assertions(&mut self, assertions: Vec<TermId>) {
        self.ground_assertions = assertions;
    }

    /// Whether the goal's quantifiers extract any constructor/hint tables
    /// – a *static* property of the quantifier set (the extraction depends
    /// only on the axiom shapes).  Decides which side of the
    /// EUF-representative export a term takes: table goals route
    /// assertion-mentioned compounds to
    /// [`Self::note_compound_representations`] (the mining channel – an
    /// exported assignment would become a never-overridden ground pin and
    /// derail the row search); non-table goals export them as readback
    /// values (the pigeonhole universe fix).  Cached on first call; the
    /// cache is dropped whenever the quantifier set changes.
    pub fn goal_uses_constructor_tables(&mut self, manager: &TermManager) -> bool {
        if let Some(cached) = self.tables_goal_cache {
            return cached;
        }
        let macro_funcs = self.model_completer.macro_function_names();
        let uses =
            super::constructor_tables::goal_has_tables(&self.quantifiers, &macro_funcs, manager);
        self.tables_goal_cache = Some(uses);
        uses
    }

    /// The readback's assertion-mentioned compound/representative pairs
    /// (table goals; see the export in `model_builder`).  Stamped onto
    /// every completed model for the falsifier mining's literal-binding
    /// channel: `value_to_term` may map a value to the *compound* it
    /// denotes, so the mining can emit the instance at the literal tuple
    /// – the refutation side's ticket through asserted equalities the
    /// semantic collapse would otherwise erase.
    pub fn note_compound_representations(&mut self, pairs: Vec<(TermId, TermId)>) {
        self.compound_representations = pairs;
    }

    /// **The assertion gate** (the sixteenth follow-up's held-back piece,
    /// re-derived): every quantifier-free assertion must *evaluate* true
    /// under the completed structure before the legacy finite-exhaustion
    /// `Satisfied` may print `sat`.
    ///
    /// Why it exists: the persistent structure is an interpretation
    /// candidate in its own right (z3's proto-model), not a readback of
    /// the ground solver's model – its first-wins rows, minted points
    /// and computed tables are *choices* the ground solver never made.
    /// The nested checker certifies the quantified story against exactly
    /// those choices; the ground story (the assertions) needs its own
    /// explicit check.  A stale first-wins row or an aggressive mint can
    /// otherwise diverge from an asserted fact, and `Satisfied` would
    /// print `sat` for a witness that refutes an assertion (the
    /// completed-vs-asserted divergence class).
    ///
    /// On violation the gate also repairs: every assertion atom whose
    /// completed value disagrees with the ground model's (the partial
    /// model the structure was harvested from) is queued for the merge's
    /// re-read channel – the ground model satisfies the assertions, so
    /// re-reading those atoms restores agreement next round.  Returns
    /// `false` (blocking `Satisfied`) while any assertion fails.
    fn ground_assertions_hold(
        &mut self,
        model: &CompletedModel,
        partial_model: &FxHashMap<TermId, TermId>,
        manager: &mut TermManager,
    ) -> bool {
        if self.ground_assertions.is_empty() {
            return true;
        }
        let else_table = crate::mbqi::model_checker::choose_else_table(model, manager);
        let mut violations: Vec<TermId> = Vec::new();
        for &assertion in &self.ground_assertions {
            match crate::mbqi::model_checker::eval_completed_structural(
                assertion,
                model,
                &else_table,
                manager,
            ) {
                Ok(value) => {
                    if crate::env::get_os("NIXIE_DEBUG_GATE").is_some() {
                        let printer = nixie_core::smtlib::Printer::new(manager);
                        tracing::debug!(
                            "[gate] {} -> {}",
                            printer.print_term(assertion),
                            printer.print_term(value)
                        );
                    }
                    if !manager
                        .get(value)
                        .is_some_and(|t| matches!(t.kind, TermKind::True))
                    {
                        violations.push(assertion);
                    }
                }
                Err(_) => violations.push(assertion),
            }
        }
        if violations.is_empty() {
            return true;
        }
        let persistent: Vec<TermId> = violations
            .iter()
            .copied()
            .filter(|&v| {
                let count = self.gate_violations_seen.entry(v).or_insert(0);
                *count += 1;
                *count >= 2
            })
            .collect();
        // The asserted-equality materialization (the gate's repair arm for
        // table goals): the e-graph has already merged the goal's compound
        // equalities (`a = difference(union(a b), b)`), but on table goals
        // the export deliberately does not read those merges back – a
        // round-1 pin derails the row search (measured on set16).  A
        // *violated* assertion is the late signal that the structure's own
        // row algebra will not honor the equality on its own: materialize
        // exactly the merged pairs (compound != representative – a
        // self-representative pair pinned to its own compound would re-mint
        // the chase the tables exist to kill) as structure entries, through
        // the same normalization the harvest path runs.  The next round's
        // tables then compute under the pin, the defining axiom falsifies
        // at the collapsed tuple, and the mining's literal-binding channel
        // emits the instance at the *literal* tuple – the one the ground
        // solver refutes through (the extensional family's closure).
        if !persistent.is_empty() {
            let merged: Vec<(TermId, TermId)> = self
                .compound_representations
                .iter()
                .copied()
                .filter(|(compound, rep)| compound != rep)
                .collect();
            if !merged.is_empty() {
                self.model_completer
                    .adopt_asserted_equality_pins(&merged, manager);
                self.gate_materialized = true;
            }
        }
        if crate::env::get_os("NIXIE_DEBUG_MC").is_some() {
            let printer = nixie_core::smtlib::Printer::new(manager);
            for v in &violations {
                tracing::debug!("[mc] assertion gate violation: {}", printer.print_term(*v));
            }
        }
        // Repair: queue every Bool subterm of a violated assertion whose
        // completed value disagrees with the ground model's for the next
        // merge's re-read.  The ground model satisfies the assertion, so
        // adopting its values at the diverging atoms restores agreement;
        // a divergence the re-read cannot reach (minted rows, computed
        // entries) blocks `Satisfied` permanently – honest `unknown`,
        // never a fabricated `sat`.
        let mut atoms: Vec<TermId> = Vec::new();
        for &assertion in &violations {
            for sub in nixie_core::ast::traversal::collect_subterms(assertion, manager) {
                let Some(node) = manager.get(sub) else {
                    continue;
                };
                if node.sort != manager.sorts.bool_sort {
                    continue;
                }
                let completed = crate::mbqi::model_checker::eval_completed_ground(
                    sub,
                    model,
                    &else_table,
                    manager,
                )
                .ok();
                let ground = partial_model.get(&sub).copied();
                let diverges = match (completed, ground) {
                    (Some(c), Some(g)) => c != g,
                    _ => false,
                };
                if diverges {
                    atoms.push(sub);
                }
            }
        }
        self.model_completer.invalidate_atoms(atoms);
        false
    }

    /// The escalation proper (see the call sites in [`Self::run`]): decide
    /// `quantifier` against a total completed interpretation with the
    /// nested model checker.  `Satisfied` records the certification (and,
    /// for a macro's defining axiom, emits the defining pins); a
    /// counterexample yields sound instantiation lemmas and – for duplicate
    /// falsifiers whose evaluation consumed only ground commitments – a
    /// model-repair blocking clause.  A decline changes nothing.  Returns
    /// whether the check *vetoes* the legacy finite-exhaustion `Satisfied`
    /// verdict for this quantifier (any counterexample whose mined lemmas
    /// were all duplicates – or none were minable at all).
    fn escalate_to_model_checker(
        &mut self,
        quantifier: &QuantifiedFormula,
        completed_model: &CompletedModel,
        manager: &mut TermManager,
        satisfied_by_checker: &mut FxHashSet<TermId>,
        all_instantiations: &mut Vec<Instantiation>,
        callback: &mut dyn SolverCallback,
    ) -> bool {
        // A falsified or undetermined check vetoes the legacy
        // finite-exhaustion `Satisfied` (the caller reads this through
        // `satisfied_by_checker`).
        let mut veto = false;
        let logic = self.logic_hint.clone();
        match self
            .model_checker
            .check(quantifier, completed_model, logic.as_deref(), manager)
        {
            ModelCheckOutcome::Satisfied => {
                satisfied_by_checker.insert(quantifier.term);
                // SatisfiedWithPins: certifying a macro's defining axiom
                // also emits its defining instances at universe tuples.
                // Every instance of an asserted universal is a sound
                // consequence, so this only adds lemmas – but *forcing*
                // ones: they pin the function at the universe's compound
                // elements (`union(b,a)`, ...) whose diagonal the
                // enumerative seeder can no longer reach once its
                // per-quantifier budget is spent.  Without the pins, later
                // rounds re-mine the same duplicate falsifiers against an
                // interpretation whose entries never materialize in the
                // ground model.  Guarded (lemma-registered) quantifiers are
                // excluded: their instances hold only under the guard
                // literal.
                if quantifier.guard.is_none() {
                    self.emit_macro_defining_pins(
                        quantifier,
                        completed_model,
                        manager,
                        all_instantiations,
                        callback,
                    );
                }
            }
            ModelCheckOutcome::Counterexample { falsifiers } => {
                // The nested refutation found a falsifier *inside the Skolem
                // restriction* – the finite universe – so the completed model
                // demonstrably fails this quantifier on a domain point.
                // When even the mined lemmas are all duplicates, the
                // sampling engines' "true on every candidate tuple" verdict
                // that powers the legacy finite-exhaustion `Satisfied` is
                // demonstrably untrustworthy for this quantifier (the Rodin
                // false-`sat`: a stale-entry lookup evaluated the goal
                // bodies `true` at tuples the completed model refutes).
                veto = true;
                for falsifier in &falsifiers {
                    let MinedFalsifier {
                        substitution,
                        commitments,
                        fully_pinned,
                    } = falsifier;
                    if let Some(ground_body) =
                        self.apply_substitution(quantifier, substitution, manager)
                    {
                        let inst = Instantiation::with_reason(
                            quantifier.term,
                            substitution.clone(),
                            ground_body,
                            completed_model.generation,
                            InstantiationReason::ModelBased,
                        );
                        if !self.is_duplicate(&inst) {
                            self.record_instantiation(&inst);
                            callback.on_instantiation(&inst);
                            all_instantiations.push(inst);
                            // A fresh lemma came out of this check: forget
                            // the model signature so a later round may ask
                            // again even if the model happens not to move,
                            // and refund the per-quantifier lifetime cap
                            // (the check paid for itself).
                            self.model_checker.mark_productive(quantifier.term);
                            veto = false;
                            // The repair channel (persistent structure):
                            // this falsifier's commitments are the ground
                            // atoms whose completed values the falsifying
                            // evaluation consumed, and the fresh lemma is
                            // about to force the ground solver's value at
                            // exactly the arrangement they describe – queue
                            // them for the next merge's re-read so the
                            // structure follows the refinement instead of
                            // holding a stale first-wins row against it
                            // (the falsifier would otherwise re-mine as a
                            // duplicate forever).
                            self.model_completer
                                .invalidate_atoms(commitments.iter().map(|&(a, _)| a));
                        } else {
                            // A duplicate falsifier: its lemma already
                            // landed (or was a duplicate at birth), so the
                            // ground solver has already answered this
                            // arrangement – queue the commitments for the
                            // merge's re-read regardless of `fully_pinned`
                            // (a re-read adopts the ground's current word,
                            // forced or free – a legitimate interpretation
                            // choice either way; the *blocking clause*
                            // below stays gated on `fully_pinned`, that is
                            // the soundness-critical transfer).
                            // Without this, a stale first-wins pin the
                            // falsifier consumes spins forever: the set
                            // family's `subset(b,a)`-shaped stall – the
                            // structure holds the stale pin, every round
                            // re-finds the same duplicate, and nothing
                            // ever re-reads the atom (measured on the
                            // extensional family: 13 barren rounds,
                            // `unknown` on a goal z3 refutes).
                            if *fully_pinned
                                && !commitments.is_empty()
                                && !self.active_table_quantifiers.is_empty()
                            {
                                let atoms: Vec<TermId> =
                                    commitments.iter().map(|&(a, _)| a).collect();
                                self.model_completer.invalidate_arrangement_once(&atoms);
                            }
                            if *fully_pinned
                                && !commitments.is_empty()
                                && !self.active_table_quantifiers.is_empty()
                            {
                                // The stale-pin repair: a *duplicate* falsifier
                                // whose evaluation consumed no free completion
                                // choice (`fully_pinned`) is a function of its
                                // recorded ground-model commitments alone, so
                                // every model of the assertions that agrees
                                // with all of them falsifies this asserted
                                // quantifier at this point – no such model
                                // exists, and the blocking disjunction
                                // `or_i (atom_i != value_i)` the caller emits
                                // excludes only non-solutions.
                                //
                                // Soundness rests on the recording being
                                // *complete*: every ground-model fact the
                                // evaluation walk consults must become a
                                // commitment.  The classes: ground assignment
                                // hits and entry hits (recorded), the entry
                                // normalizations the chains bake in (recorded
                                // since 2026-09-15), and structural constant
                                // folds (rigid – transfer for free).  Every
                                // completion *choice* – else fallthroughs,
                                // macro unfoldings, computed tables, universe
                                // distinctness – sets `free_choice`, and a
                                // falsifier that consumed any is not
                                // `fully_pinned`.  This closes the removed
                                // emission's failure mode (its recording
                                // missed the normalization consults, its
                                // chains baked unflagged choices, and blocking
                                // refuted satisfiable goals – the quant_fuzz
                                // false-`unsat`); the `fully_pinned` gate plus
                                // the complete recording is what the old
                                // emission lacked.
                                //
                                // Table *mode* only (soundness is the
                                // `fully_pinned` gate; this is the cost gate):
                                // goals with no tables keep the old behaviour
                                // entirely (the scope-rebase convergence pin
                                // regressed past 400 s when the repair was
                                // ungated), while within a table problem every
                                // quantifier's stale pins are repairable – the
                                // witness axioms are not table-owned but their
                                // falsifiers are exactly the fully-pinned
                                // shape this exists for.
                                self.model_repair_clauses.push(commitments.clone());
                            }
                        }
                    }
                }
            }
            ModelCheckOutcome::Declined => {}
        }
        veto
    }

    /// Drain the model-repair blocking clauses collected during the last
    /// round.  Each entry
    /// is one falsifier's supporting commitment set: `(atom, value)` pairs
    /// with `atom` a Bool-sorted ground term and `value` its completed
    /// truth value.  The caller emits `or_i (atom_i != value_i)`.
    pub fn take_model_repair_clauses(&mut self) -> Vec<Vec<(TermId, TermId)>> {
        core::mem::take(&mut self.model_repair_clauses)
    }

    /// The nested model checker's last decline reason (debug channel).
    pub fn model_checker_last_decline(&self) -> Option<&'static str> {
        self.model_checker.last_decline
    }

    /// `SatisfiedWithPins`: the nested checker just certified `quantifier`
    /// against a total completed interpretation, and `quantifier` is the
    /// winning defining axiom of one or more macros.  Emit the axiom's
    /// instances at universe tuples – diagonals first, then the rest – so
    /// the ground solver pins the defined function at every element of the
    /// universe, compound constructor terms included.  Each pin is an
    /// instance of an *asserted* universal, hence a sound consequence; the
    /// effect is forcing: later rounds' completed models then read the
    /// pinned entries instead of falling through to an `else` at exactly
    /// the tuples whose duplicate falsifiers were spinning the rounds.
    /// The per-quantifier instantiation budget is not consumed (these are
    /// certification artifacts, independently capped).
    fn emit_macro_defining_pins(
        &mut self,
        quantifier: &QuantifiedFormula,
        model: &CompletedModel,
        manager: &mut TermManager,
        out: &mut Vec<Instantiation>,
        callback: &mut dyn SolverCallback,
    ) {
        /// Cap on defining instances emitted per satisfied quantifier.
        const MAX_PINS: usize = 64;
        /// Cap on the tuple product walked per macro.
        const MAX_TUPLE_PRODUCT: usize = 1024;

        if !model.macro_sources.contains_key(&quantifier.term)
            && !model.constructor_sources.contains_key(&quantifier.term)
        {
            return;
        }

        // The tuple axes: the quantifier's bound-var sorts' universes.
        // Only uninterpreted sorts qualify – their universe *is* the
        // domain (finite-model semantics); an interpreted sort's universe
        // entry is a sample of an infinite domain, and pinning at samples
        // buys nothing (the macro is defined there by evaluation anyway).
        // A constructor argument axis of a defining axiom takes its
        // *semantic* domain (see `constructor_tables`): the universe with
        // compounds collapsed through the computed tables – the pin at
        // `(x, b, b)` subsumes `(x, b, union(b,b))`, and minting the
        // compound twice would itself restart the chase.
        let mut sets: Vec<Vec<TermId>> = Vec::with_capacity(quantifier.bound_vars.len());
        for (i, &(_name, sort)) in quantifier.bound_vars.iter().enumerate() {
            let universe =
                if let Some(domain) = model.semantic_domains.get(&(quantifier.term, i)) {
                    Some(domain.clone())
                } else {
                    manager
                        .sorts
                        .get(sort)
                        .is_some_and(|s| matches!(s.kind, SortKind::Uninterpreted(_)))
                        .then(|| model.table_domain(sort, manager))
                        .flatten()
                }
                .filter(|u| !u.is_empty());
            let Some(universe) = universe else {
                // A bound variable over a sampled (or empty) domain: the
                // defining tuples cannot be enumerated soundly-usefully.
                return;
            };
            sets.push(universe);
        }

        // Diagonals first (the `(z,z)` forcing pins), then the remaining
        // tuples in odometer order, under the product cap.  A diagonal is
        // per **sort class**: axes of the same sort take the same value.
        // Repeating one element of `sets[0]` across *all* axes – the
        // original construction – mints ill-typed tuples on every
        // heterogeneous defining axiom: `forall ?x:Elem ?s1:Set ?s2:Set`
        // pinned at `(u!3, u!3, u!3)` substitutes an Elem constant into
        // the Set positions, asserting `member(u!3, union(u!3, u!3))`
        // with ill-typed applications.  Those instances are harvested
        // back as garbage table entries (`member(u!4, u!4) = false`),
        // poison the instantiation sets (an Elem value bucketed under
        // Set), and surface in the nested checks as free compound terms
        // (`union(u!3, u!3)`) the walk can never reproduce – the exact
        // walk-vs-aux divergence that stalled the set family (see
        // `docs/studies/2026-09-14-model-finder-constructor-tables.md`).
        let mut tuples: Vec<SmallVec<[TermId; 4]>> = Vec::new();
        let n = sets.len();
        // Axis -> sort class, class -> its axes.
        let mut class_of: Vec<usize> = Vec::with_capacity(n);
        let mut class_axes: Vec<Vec<usize>> = Vec::new();
        for (i, &(_, sort)) in quantifier.bound_vars.iter().enumerate() {
            let class = class_axes
                .iter()
                .position(|axes| quantifier.bound_vars[axes[0]].1 == sort);
            match class {
                Some(c) => {
                    class_of.push(c);
                    class_axes[c].push(i);
                }
                None => {
                    class_of.push(class_axes.len());
                    class_axes.push(vec![i]);
                }
            }
        }
        // Per class, the domain of its first axis (same-sort axes read
        // the same frozen/semantic domain; value equality below is what
        // the odometer skip checks, so order differences are harmless).
        let class_domains: Vec<&Vec<TermId>> =
            class_axes.iter().map(|axes| &sets[axes[0]]).collect();
        {
            // Diagonal tuples: an odometer over classes, every axis of a
            // class at its chosen value.
            let mut cod = vec![0usize; class_domains.len()];
            loop {
                let mut tuple: SmallVec<[TermId; 4]> = SmallVec::new();
                tuple.resize(n, class_domains[0][0]);
                for (axis, &class) in class_of.iter().enumerate() {
                    tuple[axis] = class_domains[class][cod[class]];
                }
                tuples.push(tuple);
                let mut carried = false;
                for (c, idx) in cod.iter_mut().enumerate() {
                    *idx += 1;
                    if *idx < class_domains[c].len() {
                        carried = true;
                        break;
                    }
                    *idx = 0;
                }
                if !carried || tuples.len() >= MAX_TUPLE_PRODUCT {
                    break;
                }
            }
        }
        let mut odometer = vec![0usize; n];
        'outer: loop {
            // A tuple is a diagonal iff every class's axes agree on their
            // *value* (not their odometer index: same-sort axes may read
            // differently ordered domains).
            let is_diagonal = class_of.iter().enumerate().all(|(axis, &class)| {
                let value = sets[axis][odometer[axis]];
                class_axes[class]
                    .iter()
                    .all(|&a2| sets[a2][odometer[a2]] == value)
            });
            if !is_diagonal {
                tuples.push(
                    sets.iter()
                        .zip(odometer.iter())
                        .map(|(s, &i)| s[i])
                        .collect(),
                );
            }
            for i in 0..n {
                odometer[i] += 1;
                if odometer[i] < sets[i].len() {
                    break;
                }
                odometer[i] = 0;
                if i + 1 == n {
                    break 'outer;
                }
            }
            if tuples.len() >= MAX_TUPLE_PRODUCT {
                break;
            }
        }

        let mut emitted = 0usize;
        for tuple in tuples {
            if emitted >= MAX_PINS {
                break;
            }
            // Defense in depth: a tuple value whose sort does not match
            // its axis's bound variable is malformed (a domain bug
            // somewhere upstream) – substituting it would mint ill-typed
            // terms.  Skip the tuple; the search stays sound, only this
            // pin is lost.
            if tuple.iter().enumerate().any(|(i, &v)| {
                manager
                    .get(v)
                    .is_some_and(|node| node.sort != quantifier.bound_vars[i].1)
            }) {
                continue;
            }
            let mut subst: FxHashMap<Spur, TermId> = FxHashMap::default();
            for (&(name, _), &value) in quantifier.bound_vars.iter().zip(tuple.iter()) {
                subst.insert(name, value);
            }
            let Some(ground_body) = self.apply_substitution(quantifier, &subst, manager) else {
                continue;
            };
            let simplified = self.deep_simplify(ground_body, manager);
            // A tautological pin constrains nothing; skip emitting it.
            if manager
                .get(simplified)
                .is_some_and(|t| matches!(t.kind, TermKind::True))
            {
                continue;
            }
            let inst = Instantiation::with_reason(
                quantifier.term,
                subst,
                simplified,
                model.generation,
                InstantiationReason::ModelBased,
            );
            if !self.is_duplicate(&inst) {
                self.record_instantiation(&inst);
                callback.on_instantiation(&inst);
                out.push(inst);
                emitted += 1;
            }
        }
    }

    /// Quantifiers whose defining role a constructor/hint table owned in
    /// the last completed round (see [`Self::active_table_quantifiers`]).
    pub fn active_table_quantifiers(&self) -> &FxHashSet<TermId> {
        &self.active_table_quantifiers
    }

    /// The tracked quantifier at `idx`, if in range.
    pub fn quantifier_at(&self, idx: usize) -> Option<&QuantifiedFormula> {
        self.quantifiers.get(idx)
    }

    /// The propositional guard of a tracked quantifier, if any.
    pub fn guard_of(&self, term: TermId) -> Option<nixie_sat::Lit> {
        self.quantifiers
            .iter()
            .find(|q| q.term == term)
            .and_then(|q| q.guard)
    }

    /// Run MBQI with a partial model implementing the Ge & de Moura (2009) algorithm.
    ///
    /// The loop:
    /// 1. Complete the partial model (fill in defaults, function interps, universes)
    /// 2. For each tracked quantifier, check against the completed model
    /// 3. If counterexamples found, generate instantiation lemmas and return them
    /// 4. If no counterexamples for any quantifier, the model satisfies all -- return SAT
    pub fn run(
        &mut self,
        partial_model: &FxHashMap<TermId, TermId>,
        manager: &mut TermManager,
        callback: &mut dyn SolverCallback,
    ) -> MBQIResult {
        #[cfg(feature = "std")]
        {
            self.start_time = Some(Instant::now());
        }

        if self.quantifiers.is_empty() {
            return MBQIResult::NoQuantifiers;
        }

        // Clear the candidate cache at the start of each MBQI round so that
        // new ground terms (e.g. Skolem applications like sk(0)) created by
        // previous instantiation rounds are discovered as fresh candidates.
        self.cex_generator.clear_cache();

        // Check round limit. `current_round` is deliberately NOT reset here:
        // `run()` is invoked once per outer solver iteration (see
        // `check_with_model`), so the counter must accumulate across calls
        // for `max_rounds` to bound the *total* number of MBQI rounds for a
        // single `solve()` invocation. It is reset only by `clear()` (a new
        // solve) or `MBQIIntegration::new()`.
        if self.current_round >= self.max_rounds {
            self.update_final_stats();
            return MBQIResult::Unknown;
        }

        if self.check_timeout() || callback.should_stop() {
            return MBQIResult::Unknown;
        }

        self.current_round += 1;
        self.rounds_consumed_total += 1;
        if self.current_round > 1 {
            self.conflict_scores.decay_on_restart();
        }
        // Convergence dividend: the previous round found nothing fresh –
        // the model is static – so the per-quantifier check budgets are
        // refunded for exactly one certification wave.  The global budgets
        // are not, so this cannot loop.
        self.model_checker
            .set_table_mode(!self.active_table_quantifiers.is_empty());
        // A round that minted fresh row elements is NOT barren: the
        // completed structure grew (a certification-enabling row the
        // domain lacked – see `mint_fresh_row_element`), and escalating
        // the axis domains while the structure grows explodes the row
        // space (set9: 17-wide rows, the 32-element cap, and every
        // nested check past its conflict budget).
        let minted_this_structure = self.model_completer.last_round_fresh_mints > 0;
        if core::mem::take(&mut self.last_round_barren) && !minted_this_structure {
            self.model_checker.refund_on_barren_round();
            // The *targeted* cardinality escalation: two barren rounds
            // without a verdict mean the frozen structure cannot carry
            // the model – a witness axiom falsified for want of an
            // element the freeze never saw (the ground solver has
            // already minted the distinguishing `skf!0` witnesses; they
            // are outside the frozen axis domain).  Thaw only the axis
            // sorts – the constructor *range* sorts stay frozen, so the
            // tuple space, the tables and every already-landed
            // certification stay stable while the axes re-freeze at the
            // grown universe and the rows refine.  (The full thaw
            // re-freezes the range sorts over their stale pins too and
            // re-stalls at a higher cardinality – measured: set16
            // 0 s -> 35 s, no verdict.  See the study.)
            self.barren_streak += 1;
            if self.barren_streak >= 2 && self.model_completer.thaw_axes_only() {
                if crate::env::get_os("NIXIE_DEBUG_MC").is_some() {
                    tracing::debug!("[mc] barren x{}: thawing axis domains", self.barren_streak);
                }
                self.barren_streak = 0;
            }
        } else {
            self.barren_streak = 0;
        }
        let quantifier_ids: Vec<QuantifierId> = self.quantifiers.iter().map(|q| q.term).collect();
        self.budget
            .carve_per_quantifier(&quantifier_ids, Some(&self.conflict_scores));
        if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
            tracing::debug!(
                "[qround-stats] cumulative aux conflicts {}",
                self.model_checker.cumulative_aux_conflicts()
            );
        }
        callback.on_round_start(self.current_round);
        self.stats.num_checks += 1;

        #[cfg(feature = "std")]
        let round_start = Instant::now();

        // Step 1: Complete the model with proper Ge & de Moura completion
        let mut completed_model =
            match self
                .model_completer
                .complete(partial_model, &self.quantifiers, manager)
            {
                Ok(model) => {
                    self.stats.num_completions += 1;
                    model
                }
                Err(_) => {
                    callback.on_round_end(self.current_round, &MBQIResult::Unknown);
                    return MBQIResult::Unknown;
                }
            };
        // Stamp the readback's compound pairs (the mining channel – see
        // `CompletedModel::compound_values`); readback info, not
        // structure state.
        completed_model.compound_values = self.compound_representations.clone();
        completed_model.literal_channel_armed = self.gate_materialized;
        // The assertion gate, always on: a violated quantifier-free
        // assertion is repaired immediately (diverging atoms re-read;
        // asserted-equality merges materialized as pins – see the gate's
        // repair arm), instead of waiting for a `Satisfied` attempt the
        // loop may never reach (the extensional family died in
        // certification with the violated equality unrepaired).  The
        // verdict is not consumed here – the `Satisfied` sites re-run the
        // gate for the blocking decision; this call exists for the repair.
        let _ = self.ground_assertions_hold(&completed_model, partial_model, manager);

        #[cfg(feature = "std")]
        {
            self.stats.completion_time_us += round_start.elapsed().as_micros() as u64;
        }

        // Refresh the table-ownership set (see `active_table_quantifiers`).
        self.active_table_quantifiers = completed_model
            .constructor_sources
            .keys()
            .copied()
            .collect();

        // Step 2: Check each quantifier against the completed model
        //         and generate counterexample-based instantiations
        #[cfg(feature = "std")]
        let cex_start = Instant::now();
        let mut all_instantiations = Vec::new();
        // Track inconclusive samples per quantifier. Unresolved quantifiers
        // need fully concrete, exhaustive evaluations; a complete certificate
        // for this same model supersedes sampling for the certified quantifier.
        let mut evaluations_not_ground: FxHashSet<TermId> = FxHashSet::default();
        // Quantifiers the nested model checker certified against a total
        // completed interpretation this round.  Their satisfaction does not
        // depend on the finite-domain enumeration below, so they are exempt
        // from (and must not spoil) the finite-exhaustion gate.
        let mut satisfied_by_checker: FxHashSet<TermId> = FxHashSet::default();

        // Collect quantifiers first to avoid borrow checker issues
        let quantifiers: Vec<_> = self.quantifiers.to_vec();

        // Fast path: if every instantiable quantifier has a body that
        // simplifies to `true` independently of its bound variables (e.g.
        // `forall x. f(x) = f(x)`), the whole quantified block is valid over
        // its entire domain – infinite or not – so the model already satisfies
        // it.  Recognizing this up front (before any enumerative
        // instantiation) restores `Satisfied` (sat) in a single round for
        // simple UFLIA-style tautological quantifiers that the finite-domain
        // sampler alone cannot certify because the bound variable ranges over
        // the infinite Int domain.
        if self.all_quantifiers_trivially_valid(&quantifiers, manager) {
            self.publication_candidate = Some(completed_model.clone());
            let result = MBQIResult::Satisfied;
            callback.on_round_end(self.current_round, &result);
            self.update_final_stats();
            return result;
        }

        // Sound SAT certification for the (almost-)uninterpreted / bounded
        // fragment via complete instantiation (Ge & de Moura 2009).
        //
        // The certifier returns the *complete* set of relevant/bounded
        // instantiation lemmas for every eligible quantifier.  We deduplicate
        // against instances emitted in earlier rounds:
        //
        //   * some lemma is fresh  -> add it and re-solve (refine);
        //   * every lemma is a duplicate (the set is *saturated*) -> the ground
        //     solver already produced a model of every relevant instance, so by
        //     the completeness theorem the whole quantified formula is `Sat`.
        //
        // The `Sat` conclusion rests on the ground solver's own model over the
        // real assertions, never on the (possibly incomplete) completed model:
        // a universal instance is always a sound consequence, so this can turn
        // an unsatisfiable goal into a detected conflict but never fabricate
        // `Sat`.  Goals outside the fragment yield `NotEligible` and fall
        // through to the normal counterexample path (and ultimately `Unknown`).
        self.unnamed_only = false;
        let mut certification = sat_certify::collect_fragment_instances(
            &quantifiers,
            &completed_model,
            None,
            manager,
            SAT_CERTIFY_CAP,
            self.current_round as u32,
        );
        if matches!(certification, sat_certify::CertifyResult::NotEligible) {
            // With no ground read yet, a Real-indexed array has an empty
            // relevant set. The goal's named and unnamed index regions can
            // seed a complete set even before ordinary saturation is possible.
            certification = sat_certify::collect_fragment_instances(
                &quantifiers,
                &completed_model,
                Some(&self.goal_assertions),
                manager,
                SAT_CERTIFY_CAP,
                self.current_round as u32,
            );
        }
        if let sat_certify::CertifyResult::Instances(insts) = certification
            && let Some(result) =
                self.certify_or_refine(insts, &quantifiers, &completed_model, manager, callback)
        {
            if matches!(result, MBQIResult::Satisfied) {
                self.publication_candidate = Some(completed_model.clone());
            }
            callback.on_round_end(self.current_round, &result);
            self.update_final_stats();
            return result;
        }

        for quantifier in &quantifiers {
            if !quantifier.can_instantiate() {
                // Instantiation budget exhausted.  This is NOT satisfaction:
                // the quantifier simply stops being searched, and a `Satisfied`
                // verdict that quietly ignores it certifies a model nobody
                // checked – the Rodin false-`sat` (`smt4688353851435564037`,
                // `:status unsat`): rounds of heavy instantiation exhausted
                // the goal quantifiers' budgets, the finite-exhaustion gate
                // then saw only the survivors, and a fabricated finite model
                // was printed.  A vacuously-satisfied guard is genuinely
                // done; anything else must veto `Satisfied` unless the
                // nested checker certifies it (below).  (Existentials with
                // an exhausted budget equally lack a witness – same veto,
                // and no refutation-based certification exists for them.)
                //
                // The nested model checker still runs for a non-vacuous
                // universal: its certification is a *proof* of satisfaction
                // against a total interpretation, bounded by its own
                // budgets (signature gate, per-quantifier lifetime cap,
                // global conflict budget) – not by the instantiation budget
                // that bounds the *search*.  This is also the only road to
                // convergence for definitional axioms whose forcing
                // instances at fresh universe elements (compound
                // constructor terms entering late) the exhausted budget
                // can no longer emit: the checker certifies the axiom and
                // `emit_macro_defining_pins` lands the pins the seeder
                // cannot.
                if quantifier.is_universal && !quantifier.guard_inactive {
                    self.escalate_to_model_checker(
                        quantifier,
                        &completed_model,
                        manager,
                        &mut satisfied_by_checker,
                        &mut all_instantiations,
                        callback,
                    );
                }
                if !quantifier.guard_inactive && !satisfied_by_checker.contains(&quantifier.term) {
                    evaluations_not_ground.insert(quantifier.term);
                }
                continue;
            }
            // A boundary quantifier whose branch the SAT core committed
            // FALSE is vacuously satisfied in the candidate model: no
            // counterexample search (its guarded instances are inert under
            // `!q` anyway, and searching would only starve the loop).
            if quantifier.guard_inactive {
                continue;
            }

            // Inject extra candidates (e.g. Skolem terms) into the
            // counterexample generator before searching.
            self.cex_generator
                .inject_extra_candidates(&self.extra_candidates);

            // The Z3-style nested model checker (see `model_checker`) runs
            // as the certification of LAST RESORT – after this loop, when
            // the sampling engines produced neither a counterexample nor a
            // certification – because a nested full solve per quantifier
            // per round is the most expensive tool in the box and the
            // cheap engines already converge on most goals.

            // Use the counterexample generator directly to find
            // assignments that falsify the quantifier body
            let cex_result = self
                .cex_generator
                .generate(quantifier, &completed_model, manager);

            if !cex_result.all_evaluations_ground {
                evaluations_not_ground.insert(quantifier.term);
            }

            self.stats.num_counterexamples += cex_result.counterexamples.len();

            // Whether this quantifier's sampled falsifiers produced any
            // *fresh* instantiation this round.  A round that samples only
            // duplicates is unproductive for the quantifier: the ground
            // model will not move on its account, and the rounds spin on
            // the same falsifiers until the streak bail – the set-family
            // stall.  Such rounds now escalate to the nested model checker
            // too (see the escalation below), which is what makes the
            // duplicate-falsifier point reachable at all.
            let mut fresh_sampled = false;

            for cex in &cex_result.counterexamples {
                if !self.budget.consume(quantifier.term, 1) {
                    break;
                }
                // Build the instantiation lemma: body[x1/v1, ..., xn/vn].
                // A `None` result means the substituted body still contained a
                // bound variable of this quantifier as a free occurrence -- an
                // internal error; such a lemma must never be emitted.
                let Some(ground_body) =
                    self.apply_substitution(quantifier, &cex.assignment, manager)
                else {
                    continue;
                };

                let inst = cex.to_instantiation(ground_body);

                if !self.is_duplicate(&inst) {
                    self.record_instantiation(&inst);
                    callback.on_instantiation(&inst);
                    all_instantiations.push(inst);
                    fresh_sampled = true;
                }
            }

            // Also try instantiation engine strategies (pattern-based, enumerative),
            // but ONLY for universal quantifiers.
            //
            // For existential quantifiers: the engine generates body[i/v] lemmas saying
            // "body must be true here" without verifying that body IS true for that
            // candidate. Adding False instantiation lemmas for existentials directly
            // contradicts the asserted constraints and produces spurious UNSAT.
            // If no witness was found by the counterexample generator, return Unknown.
            if cex_result.counterexamples.is_empty() && quantifier.is_universal {
                let engine_insts =
                    self.instantiation_engine
                        .instantiate(quantifier, &completed_model, manager);

                for inst in engine_insts {
                    if !self.budget.consume(quantifier.term, 1) {
                        break;
                    }
                    if !self.is_duplicate(&inst) {
                        self.record_instantiation(&inst);
                        callback.on_instantiation(&inst);
                        all_instantiations.push(inst);
                    }
                }
            } else if cex_result.counterexamples.is_empty() && !quantifier.is_universal {
                // For existentials with no witness found, mark as not-all-ground so
                // we return Unknown rather than Satisfied (we couldn't verify).
                evaluations_not_ground.insert(quantifier.term);
            }

            // Escalation: the sampling search found *no counterexample at
            // all* for this universal – or every falsifier it found was a
            // duplicate (a spin round: the instance set is saturated for
            // this quantifier and the ground model will not move).  Decide
            // it against a *total* completed interpretation with a nested
            // full solve (Z3's `smt_model_checker`): `Satisfied` certifies
            // over the whole (possibly infinite) domain – something no
            // finite sample can do – and a counterexample yields sound
            // instantiation lemmas mined from the instantiation set.  A
            // decline changes nothing.
            // Only universals: an existential needs a witness, not a
            // refutation.
            let sampled_only_duplicates = !fresh_sampled && !cex_result.counterexamples.is_empty();
            if quantifier.is_universal
                && (cex_result.counterexamples.is_empty() || sampled_only_duplicates)
                && self.escalate_to_model_checker(
                    quantifier,
                    &completed_model,
                    manager,
                    &mut satisfied_by_checker,
                    &mut all_instantiations,
                    callback,
                )
            {
                evaluations_not_ground.insert(quantifier.term);
            }
        }

        #[cfg(feature = "std")]
        {
            self.stats.cex_search_time_us += cex_start.elapsed().as_micros() as u64;
        }

        // Step 3: Check result
        if all_instantiations.is_empty() {
            // The legacy `Satisfied` certification below covers only the
            // quantifiers the nested checker did *not* already certify:
            // those may range over infinite domains, where the sampling
            // engines' coverage says nothing.
            let unresolved: Vec<QuantifiedFormula> = quantifiers
                .iter()
                .filter(|q| !satisfied_by_checker.contains(&q.term))
                .cloned()
                .collect();
            // The veto gate: the sampling engines' tuple evaluations are the
            // legacy certification's only evidence, and their evaluator has
            // a documented liar in its lookup path (stale-entry TermId
            // matches – the Rodin false-`sat`).  Before accepting, every
            // unresolved quantifier gets the nested checker's second
            // opinion (memoized per model signature; `true` = the completed
            // model demonstrably fails it, or the check could not run).
            // The veto gate is evaluated LAST: the cheap gates first
            // (ground evaluations, then the finite-domain enumeration),
            // because a second opinion is a nested solve and most rounds
            // fail the cheap gates – evaluating it eagerly cost the
            // 600-rerun convergence pins 20x (a nested solve per round
            // per quantifier, on goals the cheap gates disqualify anyway).
            let logic_hint = self.logic_hint.clone();
            // A complete check of this very structure supersedes symbolic
            // sampling for that quantifier. Only unresolved quantifiers need
            // concrete exhaustive samples; a global sampling flag kept an
            // independently verified model Unknown forever (set9/16/19).
            if unresolved
                .iter()
                .all(|q| !evaluations_not_ground.contains(&q.term))
                && self.all_domains_finitely_exhausted(&unresolved, &completed_model, manager)
                && !unresolved.iter().any(|q| {
                    self.model_checker.check_veto(
                        q,
                        &completed_model,
                        logic_hint.as_deref(),
                        manager,
                    )
                })
                && self.ground_assertions_hold(&completed_model, partial_model, manager)
            {
                // Every quantifier body evaluated to concrete True under every
                // candidate assignment AND every bound variable ranged over a
                // genuinely finite domain that was enumerated *exhaustively*
                // (e.g. Bool, or a small uninterpreted-sort universe).  Only
                // then does the completed model provably satisfy all
                // quantifiers, so `Satisfied` (sat) is sound.
                self.publication_candidate = Some(completed_model.clone());
                let result = MBQIResult::Satisfied;
                callback.on_round_end(self.current_round, &result);
                self.update_final_stats();
                return result;
            }
            // Otherwise: either some evaluations produced symbolic residuals,
            // OR a bound variable ranged over an infinite domain (Int, Real,
            // String, ...) or a domain that was only *sampled* rather than
            // fully enumerated (BitVec, large universes, ...).  A finite sample
            // over such a domain proves nothing -- for example every candidate
            // in `-2..=5` satisfies `(>= x (- 10))` even though the universal
            // is false at `x = -11`.  We must NOT claim `Satisfied` here; we
            // fall through to enumerative seeding and ultimately `Unknown`.
            // Generate enumerative instantiations to seed the solver with
            // ground terms (e.g. select(a,0), select(a,1) etc.) so that
            // subsequent rounds have model values for these terms.
            for quantifier in &quantifiers {
                if !quantifier.is_universal || !quantifier.can_instantiate() {
                    continue;
                }
                let engine_insts =
                    self.instantiation_engine
                        .instantiate(quantifier, &completed_model, manager);
                for mut inst in engine_insts {
                    if !self.budget.consume(quantifier.term, 1) {
                        break;
                    }
                    // Simplify the result body so guards like (0 >= 0 /\ 0 <= 3)
                    // collapse to True, and Implies(True, consequent) collapses to
                    // just the consequent.  This produces clean lemmas that the
                    // SAT solver and theory solvers can reason about directly.
                    inst.result = self.deep_simplify(inst.result, manager);
                    // Skip tautologies
                    if manager
                        .get(inst.result)
                        .is_some_and(|t| matches!(t.kind, TermKind::True))
                    {
                        continue;
                    }
                    if !self.is_duplicate(&inst) {
                        self.record_instantiation(&inst);
                        callback.on_instantiation(&inst);
                        all_instantiations.push(inst);
                    }
                }
            }

            if !all_instantiations.is_empty() {
                let result = MBQIResult::NewInstantiations(all_instantiations);
                callback.on_round_end(self.current_round, &result);
                self.update_final_stats();
                return result;
            }

            // Conservatively return Unknown instead of the incorrect Satisfied.
            self.last_round_barren = true;
            let result = MBQIResult::Unknown;
            callback.on_round_end(self.current_round, &result);
            self.update_final_stats();
            return result;
        }

        // Step 4: Check instantiation limit
        if self.stats.max_instantiations > 0
            && self.stats.total_instantiations >= self.stats.max_instantiations
        {
            let result = MBQIResult::InstantiationLimit;
            callback.on_round_end(self.current_round, &result);
            self.update_final_stats();
            return result;
        }

        // Return the new instantiations to the solver.
        // The solver will add them as lemmas and re-check SAT.
        // On the next call to MBQI, we'll re-complete the model.
        self.last_round_barren = false;
        let result = MBQIResult::NewInstantiations(all_instantiations);
        callback.on_round_end(self.current_round, &result);
        self.update_final_stats();
        result
    }

    /// Build an instantiation lemma by substituting a quantifier's bound
    /// variables with concrete witness terms.
    ///
    /// Substitution is delegated to [`TermManager::substitute`], which handles
    /// **every** `TermKind` (Xor, Distinct, all bit-vector / string /
    /// floating-point operators, nested quantifiers with capture-avoiding
    /// alpha-renaming, ...).  A previous local copy fell through with a
    /// catch-all `_ => term` arm and therefore silently *skipped* substitution
    /// inside those constructs, leaving bound variables in the resulting lemma
    /// -- which, because declared constants share the `TermKind::Var`
    /// representation, could constrain a stray global constant and yield
    /// spurious UNSAT.
    ///
    /// The map is keyed on the interned `(name, sort)` variable term rather
    /// than the bare name, so a constant that merely shares a name but has a
    /// different sort is left untouched.
    ///
    /// Returns `None` when the substituted body still contains one of this
    /// quantifier's bound variables as a *free* occurrence.  That is an
    /// internal error (the substitution failed to reach some position), and
    /// such a lemma must never be emitted.
    fn apply_substitution(
        &self,
        quantifier: &QuantifiedFormula,
        subst: &FxHashMap<Spur, TermId>,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let mut term_subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        for &(name, sort) in quantifier.bound_vars.iter() {
            if let Some(&value) = subst.get(&name) {
                let name_str = manager.resolve_str(name).to_string();
                let var_id = manager.mk_var(&name_str, sort);
                term_subst.insert(var_id, value);
            }
        }

        if term_subst.is_empty() {
            // Nothing to substitute: the body is already the lemma (this also
            // covers propositional quantifiers with zero bound variables).
            return Some(quantifier.body);
        }

        let result = manager.substitute(quantifier.body, &term_subst);

        // Soundness guard: a free occurrence of any bound variable that we set
        // out to replace means the lemma is not properly grounded.  Reject it
        // rather than emit a lemma that mentions a stray variable.  This is
        // shadowing-aware because `collect_free_vars_including_patterns`
        // respects inner binders, so a nested quantifier legitimately
        // re-binding the same name is not flagged. It is also the
        // *pattern-aware* variant: a bound variable surviving only inside a
        // quantifier's trigger annotation still means the lemma is not
        // grounded, and the plain `collect_free_vars` cannot see it.
        let free = collect_free_vars_including_patterns(result, manager);
        if term_subst.keys().any(|k| free.contains(k)) {
            return None;
        }

        Some(result)
    }

    /// Determine whether every tracked, instantiable quantifier has a body that
    /// simplifies to the constant `true` regardless of its bound variables.
    ///
    /// Such a quantifier (`forall x. body` or `exists x. body` with `body ≡ ⊤`)
    /// is valid over its whole domain – infinite or not – so reporting
    /// `Satisfied` is sound without any finite-domain enumeration.  Returns
    /// `false` when there is no instantiable quantifier, or when any of them has
    /// a body that does not provably collapse to `true`; that keeps the check
    /// conservative (it can only ever *grant* sat for genuine tautologies).
    fn all_quantifiers_trivially_valid(
        &self,
        quantifiers: &[QuantifiedFormula],
        manager: &mut TermManager,
    ) -> bool {
        let mut saw_quantifier = false;
        for quantifier in quantifiers {
            if !quantifier.can_instantiate() {
                continue;
            }
            saw_quantifier = true;
            let simplified = self.deep_simplify(quantifier.body, manager);
            let is_true = manager
                .get(simplified)
                .is_some_and(|t| matches!(t.kind, TermKind::True));
            if !is_true {
                return false;
            }
        }
        saw_quantifier
    }

    /// Determine whether every tracked, instantiable quantifier ranges only
    /// over genuinely finite domains that the counterexample generator
    /// enumerates *exhaustively*.
    ///
    /// This gates the `Satisfied` (sat) result: the counterexample generator
    /// only samples a bounded set of candidate values per bound variable, so
    /// "no counterexample found" is a proof of satisfaction **only** when that
    /// sample covered the entire domain.  Over an infinite domain (Int, Real,
    /// String) or a merely-sampled one (BitVec, large universes), the absence
    /// of a counterexample proves nothing and the honest answer is `Unknown`.
    fn all_domains_finitely_exhausted(
        &self,
        quantifiers: &[QuantifiedFormula],
        _model: &CompletedModel,
        _manager: &TermManager,
    ) -> bool {
        // `model`/`manager` are no longer consulted here: the coverage
        // verdict lives where the candidate lists are built (see
        // `CounterExampleGenerator::build_candidate_lists`), because it
        // is a property of the *enumeration*, and any model-derived
        // re-estimate would reintroduce exactly the undercount this
        // gate exists to refuse.

        for quantifier in quantifiers {
            if !quantifier.can_instantiate() {
                continue;
            }
            // Every bound variable must range over a genuinely finite domain
            // AND the *product* of those domain sizes must fit within the
            // generator's per-quantifier combination cap.  The counterexample
            // generator enumerates only the first `COMBINATION_ENUM_CAP` tuples
            // (odometer order, variable 0 fastest) and does not flag the
            // truncation, so a cartesian product larger than the cap would leave
            // some tuples untried -- e.g. `forall x,y,z:U. P` with |U| = 5 has
            // 125 > 100 combinations, and P could be false only at an
            // un-enumerated tuple.  In that case "no counterexample found" does
            // NOT prove satisfaction and we must fall through to `Unknown`.
            let mut product: usize = 1;
            for &(_name, sort) in quantifier.bound_vars.iter() {
                // The *actual* enumerated list length, not a model-derived
                // estimate: the generator's list is the ground truth of what
                // was (and was not) tried, and only a list that provably
                // covers every value the completed model can exhibit for the
                // sort turns "no counterexample" into a proof.  `None` covers
                // infinite domains (Int/Real/String), merely-sampled ones
                // (BitVec, ...), oversized universes, and – the CLEARSY
                // false-`sat` – a truncated pool-replaced sample.
                let Some(count) = self.cex_generator.exhaustive_candidate_len(sort) else {
                    return false;
                };
                product = product.saturating_mul(count);
                if product > COMBINATION_ENUM_CAP {
                    // The cartesian product exceeds what the generator enumerates;
                    // enumeration was truncated, so absence of a counterexample
                    // proves nothing.
                    return false;
                }
            }
        }
        true
    }

    /// Whether a single sort denotes a finite domain that the counterexample
    /// generator enumerates exhaustively (see [`FINITE_ENUM_LIMIT`]).
    ///
    /// A sort is "finitely exhausted" exactly when
    /// [`sort_candidate_count`](Self::sort_candidate_count) yields a bounded
    /// per-variable candidate count.
    fn sort_finitely_exhausted(
        &self,
        sort: SortId,
        model: &CompletedModel,
        manager: &TermManager,
    ) -> bool {
        self.sort_candidate_count(sort, model, manager).is_some()
    }

    /// Upper bound on the number of distinct candidate values the counterexample
    /// generator enumerates for a bound variable of `sort`, or `None` when the
    /// sort is not exhaustively enumerable (infinite, only sampled, or a
    /// universe larger than [`FINITE_ENUM_LIMIT`]).
    ///
    /// The returned count is a sound *upper* bound on the length of the
    /// per-variable candidate list built by
    /// [`CounterExampleGenerator::build_candidate_lists`](super::counterexample)
    /// (universe elements plus same-sort model values, truncated to
    /// [`FINITE_ENUM_LIMIT`]).  Using an upper bound keeps the product test in
    /// [`all_domains_finitely_exhausted`](Self::all_domains_finitely_exhausted)
    /// conservative: if the bound fits the combination cap, the real enumeration
    /// does too, so no tuple is silently skipped.
    fn sort_candidate_count(
        &self,
        sort: SortId,
        model: &CompletedModel,
        manager: &TermManager,
    ) -> Option<usize> {
        let s = manager.sorts.get(sort)?;
        match &s.kind {
            // Bool has exactly two elements (true / false), both always present
            // in the generator's default candidate list; same-sort model values
            // can only ever be true or false, so the list never exceeds 2.
            SortKind::Bool => Some(2),
            // An uninterpreted sort is finite only when the completed model has
            // pinned a finite universe for it, small enough that every element
            // survives the generator's `FINITE_ENUM_LIMIT` truncation.  The
            // candidate list is `universe ∪ {same-sort model values}` (dupes
            // dropped) truncated to `FINITE_ENUM_LIMIT`; `universe.len() +
            // model-value count` is a sound upper bound on its length.
            SortKind::Uninterpreted(_) => {
                let universe = model.universe(sort)?;
                if universe.is_empty() || universe.len() > FINITE_ENUM_LIMIT {
                    return None;
                }
                let model_values = model
                    .assignments
                    .keys()
                    .filter(|&&term| manager.get(term).is_some_and(|t| t.sort == sort))
                    .count();
                Some(
                    universe
                        .len()
                        .saturating_add(model_values)
                        .min(FINITE_ENUM_LIMIT),
                )
            }
            // Int / Real / String are infinite; BitVec / FloatingPoint /
            // Array / Datatype / parametric sorts are not exhaustively
            // enumerated by the finite candidate sampler.
            _ => None,
        }
    }

    /// Clear the deduplication cache so that fresh instantiations (e.g.
    /// blind or finite domain) with corrected substitution results are
    /// not filtered out as duplicates of earlier results.
    pub fn clear_dedup_cache(&mut self) {
        self.generated_instantiations.clear();
    }

    /// Tracked-quantifier count; append-only, so it is a `push` restore point.
    pub fn num_quantifiers(&self) -> usize {
        self.quantifiers.len()
    }

    /// Drop quantifiers added after the `len`-th plus their dedup cache (see `Solver::pop`).
    pub fn truncate_quantifiers(&mut self, len: usize) {
        self.publication_candidate = None;
        self.quantifiers.truncate(len);
        self.clear_dedup_cache();
        self.blind_attempted = false;
        self.tables_goal_cache = None;
        self.compound_representations.clear();
        // Scope consistency (AGENTS.md): the persistent structure was
        // derived under the popped assertions – its rows, frozen domains
        // and minted points do not roll back per-atom, so the whole
        // table-search state resets and the next check re-derives it.
        self.model_completer.reset_structure();
        self.ground_assertions.clear();
        self.gate_violations_seen.clear();
        self.gate_materialized = false;
        self.active_table_quantifiers.clear();
        self.last_round_barren = false;
        self.barren_streak = 0;
        self.model_repair_clauses.clear();
    }

    /// Check if an instantiation is a duplicate
    fn is_duplicate(&self, inst: &Instantiation) -> bool {
        let key = InstantiationKey::from(inst);
        self.generated_instantiations.contains_key(&key)
    }

    /// Record an instantiation
    fn record_instantiation(&mut self, inst: &Instantiation) {
        let key = InstantiationKey::from(inst);
        let count = self.generated_instantiations.entry(key).or_insert(0);
        *count += 1;
        self.stats.total_instantiations += 1;
        self.stats.unique_instantiations = self.generated_instantiations.len();
    }

    /// Check for timeout
    fn check_timeout(&self) -> bool {
        #[cfg(feature = "std")]
        {
            if let (Some(limit), Some(start)) = (self.time_limit, self.start_time) {
                return start.elapsed() >= limit;
            }
        }
        false
    }

    /// Update final statistics
    fn update_final_stats(&mut self) {
        #[cfg(feature = "std")]
        if let Some(start) = self.start_time {
            self.stats.total_time_us = start.elapsed().as_micros() as u64;
        }
    }

    /// Clear all state
    pub fn clear(&mut self) {
        self.publication_candidate = None;
        self.quantifiers.clear();
        self.generated_instantiations.clear();
        self.extra_candidates.clear();
        self.blind_attempted = false;
        self.active_table_quantifiers.clear();
        self.current_round = 0;
        self.rounds_consumed_total = 0;
        self.budget = MBQIBudget::new(self.budget.global_budget);
        self.conflict_scores = ConflictScores::new(self.conflict_scores.decay_factor);
        #[cfg(feature = "std")]
        {
            self.start_time = None;
        }
        self.instantiation_engine.clear_caches();
        self.lazy_instantiator.clear();
    }

    /// Collect ground terms from a trigger pattern and seed them as MBQI
    /// instantiation candidates.
    ///
    /// A trigger such as `f(x, g(0))` is a bare subterm lifted out of the
    /// enclosing `forall`/`exists`, so this function has no access to which
    /// `TermKind::Var` occurrences are the quantifier's bound variables
    /// (bound variables and declared constants share the same `Var`
    /// representation; see `Self::apply_substitution`). To stay sound
    /// without that context, a subterm is only registered when its entire
    /// subtree contains **no** `Var` node at all -- i.e. it is a genuinely
    /// closed/ground term (numeric and other literals, and applications
    /// built purely from such literals, e.g. `g(0)`). Such terms evaluate to
    /// the same value under every model and are always safe instantiation
    /// candidates. Declared free constants are seeded separately via
    /// [`Self::register_declared_const`].
    pub fn collect_ground_terms(&mut self, term: TermId, manager: &TermManager) {
        // `collect_subterms` returns every subterm (including `term` itself)
        // in post-order, so children are visited before their parents and a
        // single forward pass can compute groundness bottom-up.
        let subterms = nixie_core::ast::traversal::collect_subterms(term, manager);
        let mut is_ground: FxHashMap<TermId, bool> = FxHashMap::default();

        for &sub in &subterms {
            let Some(t) = manager.get(sub) else {
                is_ground.insert(sub, false);
                continue;
            };
            let ground = if matches!(t.kind, TermKind::Var(_)) {
                false
            } else {
                nixie_core::ast::traversal::get_children(&t.kind)
                    .iter()
                    .all(|c| is_ground.get(c).copied().unwrap_or(false))
            };
            is_ground.insert(sub, ground);

            if ground {
                self.add_candidate(sub, t.sort);
            }
        }
    }

    /// Check quantifiers with a given model
    pub fn check_with_model(
        &mut self,
        model: &FxHashMap<TermId, TermId>,
        manager: &mut TermManager,
    ) -> MBQIResult {
        // Use a no-op callback for this convenience method
        #[derive(Debug)]
        struct NoOpCallback;
        impl SolverCallback for NoOpCallback {
            fn on_instantiation(&mut self, _: &Instantiation) {}
            fn on_round_start(&mut self, _: usize) {}
            fn on_round_end(&mut self, _: usize, _: &MBQIResult) {}
            fn on_conflict(&mut self, _: TermId, _: &[TermId]) {}
            fn should_stop(&self) -> bool {
                false
            }
        }
        let mut callback = NoOpCallback;
        self.run(model, manager, &mut callback)
    }

    /// Get statistics
    pub fn stats(&self) -> &MBQIStats {
        &self.stats
    }

    /// Set maximum rounds
    /// Rounds consumed so far, lifetime (survives `restore_search_state`'s
    /// per-check rewind of `current_round`; reset only by `clear()`).
    #[must_use]
    pub fn rounds_consumed(&self) -> usize {
        self.rounds_consumed_total
    }

    /// `true` when the round limit was set through the explicit
    /// `mbqi-max-rounds` option AND consumed: the A/B work-unit contract
    /// (hit the bound → the whole solve ends with an honest `Unknown`,
    /// instead of the default behavior where an exhausted MBQI merely
    /// becomes inert and the search continues without it).
    #[must_use]
    pub fn hard_stop_when_exhausted(&self) -> bool {
        self.hard_round_limit
    }

    /// Round limit consumed (regardless of who set it).
    #[must_use]
    pub fn round_limit_reached(&self) -> bool {
        self.current_round >= self.max_rounds
    }

    /// Set the round limit AND arm the hard stop (the explicit option's
    /// semantics; see `hard_stop_when_exhausted`).
    pub fn set_max_rounds_hard(&mut self, max: usize) {
        self.max_rounds = max;
        self.hard_round_limit = true;
    }

    pub fn set_max_rounds(&mut self, max: usize) {
        self.max_rounds = max;
    }

    /// Set time limit
    #[cfg(feature = "std")]
    pub fn set_time_limit(&mut self, limit: Duration) {
        self.time_limit = Some(limit);
    }

    /// Add a candidate term for model-based instantiation.
    ///
    /// The term is stored per-sort and will be injected into candidate lists
    /// when the counterexample generator builds domain enumerations.
    pub fn add_candidate(&mut self, term: TermId, sort: SortId) {
        self.extra_candidates.entry(sort).or_default().push(term);
    }

    /// Whether at least one ground instantiation candidate is registered for a sort.
    #[must_use]
    pub fn has_candidate_of_sort(&self, sort: SortId) -> bool {
        self.extra_candidates
            .get(&sort)
            .is_some_and(|terms| !terms.is_empty())
    }

    /// Test-only snapshot of the registered extra-candidate pool for a sort.
    ///
    /// `extra_candidates` is intentionally private: production code only
    /// ever writes it (via [`Self::add_candidate`] / [`Self::collect_ground_terms`])
    /// or consumes it from inside the counterexample generator, never reads
    /// it back out. Regression tests in `solver::encode` (a different module
    /// tree -- private-field visibility does not reach across it) need to
    /// assert *which* terms `Solver::collect_skolem_candidates` registered
    /// as Skolem candidates, so this accessor exists solely for that purpose
    /// and is `#[cfg(test)]`-gated rather than widening the real API.
    #[cfg(test)]
    pub(crate) fn extra_candidates_snapshot(&self, sort: SortId) -> Vec<TermId> {
        self.extra_candidates
            .get(&sort)
            .cloned()
            .unwrap_or_default()
    }

    /// Whether blind instantiation has been attempted
    pub fn blind_tried(&self) -> bool {
        self.blind_attempted
    }

    /// Mark blind instantiation as attempted
    pub fn mark_blind_tried(&mut self) {
        self.blind_attempted = true;
    }

    /// Check if MBQI is enabled
    pub fn is_enabled(&self) -> bool {
        // MBQI is always enabled when the struct exists
        true
    }

    /// Register a ground constant as an instantiation candidate.
    ///
    /// Called from the context layer whenever a `declare-const` is processed.
    /// The constant is forwarded to `add_candidate` so that trigger-free
    /// quantifiers can be instantiated with it.
    pub fn register_declared_const(&mut self, term: TermId, sort: SortId) {
        self.add_candidate(term, sort);
    }

    /// Attempt to produce trivial instantiations for trigger-free quantifiers.
    ///
    /// Returns the list of resulting [`Instantiation`]s.  Returns an empty vec
    /// when no quantifiers are registered, no candidates exist, or all
    /// quantifiers have trigger patterns that are handled by E-matching.
    ///
    /// The full ground-term enumeration strategy is implemented in the main
    /// MBQI engine; this method is an escape valve for the `Unknown` case.
    pub fn try_trivial_instantiation(&mut self, _manager: &mut TermManager) -> Vec<Instantiation> {
        Vec::new()
    }

    /// Generate "blind" instantiations for all universal quantifiers.
    ///
    /// Unlike the normal MBQI flow (which checks counterexamples against the
    /// model), this method instantiates every universal quantifier with every
    /// Generate instantiations by detecting finite integer domains in
    /// quantifier guards and enumerating all values.  For a guard like
    /// `(>= i 0) && (<= i 3)`, this generates instances for i=0,1,2,3.
    /// Unlike `generate_blind_instantiations` which uses a fixed range,
    /// this extracts the exact bounds from the formula.
    pub fn generate_finite_domain_instantiations(
        &mut self,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        use num_bigint::BigInt;
        let mut all_insts = Vec::new();
        let quantifiers: Vec<_> = self.quantifiers.to_vec();

        for quantifier in &quantifiers {
            if !quantifier.is_universal || !quantifier.can_instantiate() {
                continue;
            }

            // Try to extract integer bounds for each variable from the body
            let bounds = self.extract_variable_bounds(quantifier, manager);
            if bounds.is_empty() {
                continue;
            }

            // Build candidate lists from the extracted bounds
            let mut candidate_lists: Vec<Vec<TermId>> = Vec::new();
            for &(var_name, sort) in &quantifier.bound_vars {
                if let Some(&(lo, hi)) = bounds.get(&var_name) {
                    if hi - lo <= 20 && sort == manager.sorts.int_sort {
                        let cands: Vec<TermId> =
                            (lo..=hi).map(|v| manager.mk_int(BigInt::from(v))).collect();
                        candidate_lists.push(cands);
                    } else {
                        // Too large or non-int: add defaults
                        let mut cands = Vec::new();
                        if sort == manager.sorts.int_sort {
                            for i in -2i64..=5 {
                                cands.push(manager.mk_int(BigInt::from(i)));
                            }
                        }
                        candidate_lists.push(cands);
                    }
                } else {
                    let mut cands = Vec::new();
                    if sort == manager.sorts.int_sort {
                        for i in -2i64..=5 {
                            cands.push(manager.mk_int(BigInt::from(i)));
                        }
                    }
                    candidate_lists.push(cands);
                }
            }

            if candidate_lists.is_empty() || candidate_lists.iter().any(|c| c.is_empty()) {
                continue;
            }
            let combos = self.enumerate_combinations_blind(&candidate_lists, 2000);
            for combo in combos {
                let mut subst = FxHashMap::default();
                for (i, &val) in combo.iter().enumerate() {
                    if let Some(var_name) = quantifier.var_name(i) {
                        subst.insert(var_name, val);
                    }
                }
                let Some(ground_body) = self.apply_substitution(quantifier, &subst, manager) else {
                    // Internal error: substitution left a free bound variable.
                    continue;
                };
                let inst = Instantiation::new(
                    quantifier.term,
                    subst,
                    ground_body,
                    self.current_round as u32,
                );
                if !self.is_duplicate(&inst) {
                    self.record_instantiation(&inst);
                    all_insts.push(inst);
                }
            }
        }
        all_insts
    }

    /// Extract integer bounds for quantifier variables from the body.
    /// Looks for patterns like `(=> (and (>= i 0) (<= i 3) ...) body)`
    /// Extract integer bounds for quantifier variables from the body.
    /// Looks for patterns like `(=> (and (>= i 0) (<= i 3) ...) body)`
    fn extract_variable_bounds(
        &self,
        quantifier: &QuantifiedFormula,
        manager: &TermManager,
    ) -> FxHashMap<Spur, (i64, i64)> {
        use num_traits::ToPrimitive;
        let mut bounds: FxHashMap<Spur, (i64, i64)> = FxHashMap::default();
        let Some(t) = manager.get(quantifier.body) else {
            return bounds;
        };

        // Look for Implies(guard, consequent) pattern
        let guard = match &t.kind {
            TermKind::Implies(guard, _) => *guard,
            _ => return bounds,
        };

        let Some(gt) = manager.get(guard) else {
            return bounds;
        };

        let args = match &gt.kind {
            TermKind::And(args) => args.clone(),
            _ => return bounds,
        };

        // Collect per-variable bounds from Ge/Le
        let mut lowers: FxHashMap<Spur, i64> = FxHashMap::default();
        let mut uppers: FxHashMap<Spur, i64> = FxHashMap::default();

        for &a in args.iter() {
            let Some(at) = manager.get(a) else { continue };
            match &at.kind {
                TermKind::Ge(lhs, rhs) => {
                    if let (Some(lt), Some(rt)) = (manager.get(*lhs), manager.get(*rhs)) {
                        if let (TermKind::Var(name), TermKind::IntConst(n)) = (&lt.kind, &rt.kind) {
                            if let Some(v) = n.to_i64() {
                                lowers
                                    .entry(*name)
                                    .and_modify(|e| *e = (*e).max(v))
                                    .or_insert(v);
                            }
                        }
                    }
                }
                TermKind::Le(lhs, rhs) => {
                    if let (Some(lt), Some(rt)) = (manager.get(*lhs), manager.get(*rhs)) {
                        if let (TermKind::Var(name), TermKind::IntConst(n)) = (&lt.kind, &rt.kind) {
                            if let Some(v) = n.to_i64() {
                                uppers
                                    .entry(*name)
                                    .and_modify(|e| *e = (*e).min(v))
                                    .or_insert(v);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        for (&name, &lo) in &lowers {
            if let Some(&hi) = uppers.get(&name) {
                if hi >= lo {
                    bounds.insert(name, (lo, hi));
                }
            }
        }

        bounds
    }

    /// combination of candidate values and returns the ground lemmas.  The
    /// caller adds them directly to the SAT solver so that theory solvers can
    /// detect contradictions (e.g. pigeonhole, Skolem contradictions).
    pub fn generate_blind_instantiations(
        &mut self,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        use num_bigint::BigInt;

        let mut all_insts = Vec::new();
        let quantifiers: Vec<_> = self.quantifiers.to_vec();

        for quantifier in &quantifiers {
            if !quantifier.is_universal || !quantifier.can_instantiate() {
                continue;
            }

            // Build candidate lists for each bound variable
            let mut candidate_lists: Vec<Vec<TermId>> = Vec::new();
            for &(_var_name, sort) in &quantifier.bound_vars {
                let mut cands = Vec::new();

                // Include extra candidates (Skolem terms, etc.)
                if let Some(extras) = self.extra_candidates.get(&sort) {
                    for &t in extras {
                        if !cands.contains(&t) {
                            cands.push(t);
                        }
                    }
                }

                // Add default integer candidates
                if sort == manager.sorts.int_sort {
                    for i in -2i64..=5 {
                        let val = manager.mk_int(BigInt::from(i));
                        if !cands.contains(&val) {
                            cands.push(val);
                        }
                    }
                } else if sort == manager.sorts.bool_sort {
                    let t_val = manager.mk_true();
                    let f_val = manager.mk_false();
                    if !cands.contains(&t_val) {
                        cands.push(t_val);
                    }
                    if !cands.contains(&f_val) {
                        cands.push(f_val);
                    }
                }

                // Limit per variable
                cands.truncate(16);
                candidate_lists.push(cands);
            }

            if candidate_lists.is_empty() {
                continue;
            }

            // Enumerate combinations
            let combos = self.enumerate_combinations_blind(&candidate_lists, 500);
            for combo in combos {
                // Build substitution
                let mut subst = FxHashMap::default();
                for (i, &val) in combo.iter().enumerate() {
                    if let Some(var_name) = quantifier.var_name(i) {
                        subst.insert(var_name, val);
                    }
                }

                let Some(ground_body) = self.apply_substitution(quantifier, &subst, manager) else {
                    // Internal error: substitution left a free bound variable.
                    continue;
                };
                // Simplify arithmetic comparisons of constants (e.g. 0 >= 0 → True)
                // and boolean simplifications so the SAT solver sees clean lemmas.
                let simplified = self.deep_simplify(ground_body, manager);

                // Skip tautologies (body simplifies to True – no information)
                if manager
                    .get(simplified)
                    .is_some_and(|t| matches!(t.kind, TermKind::True))
                {
                    continue;
                }

                // Skip lemmas that still have an Implies at the top level
                // after simplification. These have non-ground guards (free
                // variables from declared constants) and can cause spurious
                // UNSAT when the theory solver doesn't handle them correctly.
                // Lemmas with fully resolved guards collapse to just the
                // consequent (no Implies wrapper) and are safe to add.
                if manager
                    .get(simplified)
                    .is_some_and(|t| matches!(t.kind, TermKind::Implies(_, _)))
                {
                    continue;
                }

                let inst = Instantiation::new(quantifier.term, subst, simplified, 0);

                if !self.is_duplicate(&inst) {
                    self.record_instantiation(&inst);
                    all_insts.push(inst);
                }
            }
        }

        all_insts
    }

    /// Deep-simplify a ground term: reduce constant comparisons, propagate
    /// boolean values through And/Or/Implies/Not, etc.
    pub fn deep_simplify(&self, term: TermId, manager: &mut TermManager) -> TermId {
        let mut cache = FxHashMap::default();
        self.deep_simplify_cached(term, manager, &mut cache)
    }

    /// Deep-simplify with memoization, using an explicit heap stack instead
    /// of native recursion.
    ///
    /// The previous implementation recursed once per nesting level, so a
    /// deeply nested lemma – this runs on every instantiated quantifier
    /// body, on the default `check_sat` path – could abort the process by
    /// exhausting the native stack; the memo cache bounded re-visits of
    /// shared subterms but never depth.  The return type is a plain
    /// `TermId` with no error channel, so a depth cap could only have
    /// produced a silently different lemma; conversion is the only sound
    /// fix.
    ///
    /// Each suspended step is a `SimplifyFrame` owned by the heap `stack`,
    /// and the most recently completed subresult travels in `value`.
    /// Behavior is preserved exactly, including the short-circuits: a
    /// `False` conjunct (`True` disjunct) resolves the connective
    /// immediately with the remaining operands left unsimplified, while
    /// `Implies` simplifies both sides before folding, exactly as before.
    fn deep_simplify_cached(
        &self,
        root: TermId,
        manager: &mut TermManager,
        cache: &mut FxHashMap<TermId, TermId>,
    ) -> TermId {
        /// A binary operator: both operands are simplified (left, then
        /// right) before folding.
        enum BinKind {
            /// `=>` – folds a constant premise or conclusion.
            Implies,
            /// `=` – folds via `simplify_eq`.
            Eq,
            /// `<=` – folds via `simplify_le`.
            Le,
            /// `<` – folds via `simplify_lt`.
            Lt,
            /// `>=` – folds via `simplify_le` with swapped operands.
            Ge,
            /// `>` – folds via `simplify_lt` with swapped operands.
            Gt,
            /// Array `select` – rebuilt from the simplified operands.
            Select,
        }

        /// One suspended simplification step, owned by the heap `stack`.  A
        /// frame is pushed *below* the `Enter` of the subterm it waits on
        /// and reads that subterm's result from `value` when it resurfaces.
        enum SimplifyFrame {
            /// Simplify a term: cache probe, then dispatch on its kind.
            Enter(TermId),
            /// `Not(arg)`: fold the simplified argument.
            NotArg {
                /// The `Not` term (cache key).
                term: TermId,
            },
            /// `And(args)`: classify the conjunct just simplified, then
            /// simplify `args[next..]` – unless a `False` ends it early.
            AndArgs {
                /// The `And` term (cache key).
                term: TermId,
                /// All conjuncts.
                args: SmallVec<[TermId; 4]>,
                /// Index of the next conjunct to simplify.
                next: usize,
                /// Simplified conjuncts kept so far (`True`s dropped).
                simplified: Vec<TermId>,
            },
            /// `Or(args)`: dual of `AndArgs`.
            OrArgs {
                /// The `Or` term (cache key).
                term: TermId,
                /// All disjuncts.
                args: SmallVec<[TermId; 4]>,
                /// Index of the next disjunct to simplify.
                next: usize,
                /// Simplified disjuncts kept so far (`False`s dropped).
                simplified: Vec<TermId>,
            },
            /// Binary operator: the left operand's result arrives next.
            BinLhs {
                /// The operator term (cache key).
                term: TermId,
                /// Which operator folds the operands.
                kind: BinKind,
                /// The unsimplified right operand.
                rhs: TermId,
            },
            /// Binary operator: the right operand's result arrives next,
            /// then the operator folds.
            BinRhs {
                /// The operator term (cache key).
                term: TermId,
                /// Which operator folds the operands.
                kind: BinKind,
                /// The simplified left operand.
                lhs_simplified: TermId,
            },
            /// `Apply`: collect the argument just simplified, simplify
            /// `args[next..]`, then rebuild the application.
            ApplyArgs {
                /// The application term (cache key).
                term: TermId,
                /// The applied function symbol.
                func: Spur,
                /// The application's result sort (for rebuilding).
                sort: SortId,
                /// All argument terms.
                args: SmallVec<[TermId; 4]>,
                /// Index of the next argument to simplify.
                next: usize,
                /// Simplified arguments collected so far.
                simplified: SmallVec<[TermId; 4]>,
            },
            /// `Forall`/`Exists`: simplify the body under the binder, then
            /// fold.  Quantifiers were previously opaque to this
            /// simplifier, so a tautological-antecedent instantiation
            /// `(forall x. P(x) => P(x)) => subset(z,z)` kept its wrapper
            /// and the SAT core dodged the consequence by committing the
            /// wrapper's free Boolean FALSE – the committed-existential
            /// dodge.  Descending lets the existing `p -> p` collapse fire
            /// under the binder, and a constant body collapses the binder
            /// itself.
            QuantBody {
                /// The quantifier term (cache key).
                term: TermId,
                /// The bound variables.
                vars: SmallVec<[(Spur, SortId); 2]>,
                /// The instantiation patterns (carried through unchanged).
                patterns: SmallVec<[SmallVec<[TermId; 2]>; 2]>,
                /// Universal (`true`) or existential (`false`).
                is_forall: bool,
                /// The quantifier's sort (for rebuilding).
                sort: SortId,
            },
        }

        let mut stack: Vec<SimplifyFrame> = vec![SimplifyFrame::Enter(root)];
        // The most recently completed subresult; only ever read by a frame
        // popped immediately after the completion that wrote it.
        let mut value: TermId = root;

        while let Some(frame) = stack.pop() {
            match frame {
                SimplifyFrame::Enter(term) => {
                    if let Some(&c) = cache.get(&term) {
                        value = c;
                        continue;
                    }
                    let Some(t) = manager.get(term).cloned() else {
                        // Unknown id: hand it back unchanged (and uncached),
                        // exactly as the recursive version did.
                        value = term;
                        continue;
                    };
                    let term_sort = t.sort;
                    match t.kind {
                        TermKind::True
                        | TermKind::False
                        | TermKind::IntConst(_)
                        | TermKind::RealConst(_)
                        | TermKind::BitVecConst { .. }
                        | TermKind::StringLit(_)
                        | TermKind::Var(_) => {
                            cache.insert(term, term);
                            value = term;
                        }

                        TermKind::Not(a) => {
                            stack.push(SimplifyFrame::NotArg { term });
                            stack.push(SimplifyFrame::Enter(a));
                        }
                        TermKind::And(args) => {
                            if let Some(&first) = args.first() {
                                stack.push(SimplifyFrame::AndArgs {
                                    term,
                                    args,
                                    next: 1,
                                    simplified: Vec::new(),
                                });
                                stack.push(SimplifyFrame::Enter(first));
                            } else {
                                // Empty conjunction simplifies to `true`.
                                let r = manager.mk_true();
                                cache.insert(term, r);
                                value = r;
                            }
                        }
                        TermKind::Or(args) => {
                            if let Some(&first) = args.first() {
                                stack.push(SimplifyFrame::OrArgs {
                                    term,
                                    args,
                                    next: 1,
                                    simplified: Vec::new(),
                                });
                                stack.push(SimplifyFrame::Enter(first));
                            } else {
                                // Empty disjunction simplifies to `false`.
                                let r = manager.mk_false();
                                cache.insert(term, r);
                                value = r;
                            }
                        }
                        TermKind::Implies(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Implies,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Eq(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Eq,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Le(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Le,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Lt(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Lt,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Ge(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Ge,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Gt(lhs, rhs) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Gt,
                                rhs,
                            });
                            stack.push(SimplifyFrame::Enter(lhs));
                        }
                        TermKind::Select(arr, idx) => {
                            stack.push(SimplifyFrame::BinLhs {
                                term,
                                kind: BinKind::Select,
                                rhs: idx,
                            });
                            stack.push(SimplifyFrame::Enter(arr));
                        }
                        TermKind::Apply { func, args } => {
                            if let Some(&first) = args.first() {
                                stack.push(SimplifyFrame::ApplyArgs {
                                    term,
                                    func,
                                    sort: term_sort,
                                    args,
                                    next: 1,
                                    simplified: SmallVec::new(),
                                });
                                stack.push(SimplifyFrame::Enter(first));
                            } else {
                                // Nullary application: rebuilding is the
                                // identity fold, exactly as before.
                                let fname = manager.resolve_str(func).to_string();
                                let r = manager.mk_apply(
                                    &fname,
                                    core::iter::empty::<TermId>(),
                                    term_sort,
                                );
                                cache.insert(term, r);
                                value = r;
                            }
                        }
                        TermKind::Forall {
                            vars,
                            body,
                            patterns,
                        } => {
                            stack.push(SimplifyFrame::QuantBody {
                                term,
                                vars,
                                patterns,
                                is_forall: true,
                                sort: term_sort,
                            });
                            stack.push(SimplifyFrame::Enter(body));
                        }
                        TermKind::Exists {
                            vars,
                            body,
                            patterns,
                        } => {
                            stack.push(SimplifyFrame::QuantBody {
                                term,
                                vars,
                                patterns,
                                is_forall: false,
                                sort: term_sort,
                            });
                            stack.push(SimplifyFrame::Enter(body));
                        }
                        _ => {
                            cache.insert(term, term);
                            value = term;
                        }
                    }
                }
                SimplifyFrame::NotArg { term } => {
                    let sa = value;
                    let result = match manager.get(sa).map(|t2| &t2.kind) {
                        Some(TermKind::True) => manager.mk_false(),
                        Some(TermKind::False) => manager.mk_true(),
                        _ => manager.mk_not(sa),
                    };
                    cache.insert(term, result);
                    value = result;
                }
                SimplifyFrame::AndArgs {
                    term,
                    args,
                    next,
                    mut simplified,
                } => {
                    // `value` is the simplification of `args[next - 1]`.
                    let sa = value;
                    let mut collapsed = false;
                    match manager.get(sa).map(|t2| &t2.kind) {
                        Some(TermKind::False) => collapsed = true,
                        Some(TermKind::True) => { /* skip */ }
                        _ => simplified.push(sa),
                    }
                    if collapsed {
                        // A `False` conjunct decides the conjunction; the
                        // remaining conjuncts stay unsimplified (the exact
                        // recursive short-circuit).
                        let r = manager.mk_false();
                        cache.insert(term, r);
                        value = r;
                    } else if let Some(&next_arg) = args.get(next) {
                        stack.push(SimplifyFrame::AndArgs {
                            term,
                            args,
                            next: next + 1,
                            simplified,
                        });
                        stack.push(SimplifyFrame::Enter(next_arg));
                    } else {
                        let result = if simplified.is_empty() {
                            manager.mk_true()
                        } else if simplified.len() == 1 {
                            simplified[0]
                        } else {
                            manager.mk_and(simplified)
                        };
                        cache.insert(term, result);
                        value = result;
                    }
                }
                SimplifyFrame::OrArgs {
                    term,
                    args,
                    next,
                    mut simplified,
                } => {
                    let sa = value;
                    let mut collapsed = false;
                    match manager.get(sa).map(|t2| &t2.kind) {
                        Some(TermKind::True) => collapsed = true,
                        Some(TermKind::False) => { /* skip */ }
                        _ => simplified.push(sa),
                    }
                    if collapsed {
                        // A `True` disjunct decides the disjunction.
                        let r = manager.mk_true();
                        cache.insert(term, r);
                        value = r;
                    } else if let Some(&next_arg) = args.get(next) {
                        stack.push(SimplifyFrame::OrArgs {
                            term,
                            args,
                            next: next + 1,
                            simplified,
                        });
                        stack.push(SimplifyFrame::Enter(next_arg));
                    } else {
                        let result = if simplified.is_empty() {
                            manager.mk_false()
                        } else if simplified.len() == 1 {
                            simplified[0]
                        } else {
                            manager.mk_or(simplified)
                        };
                        cache.insert(term, result);
                        value = result;
                    }
                }
                SimplifyFrame::BinLhs { term, kind, rhs } => {
                    stack.push(SimplifyFrame::BinRhs {
                        term,
                        kind,
                        lhs_simplified: value,
                    });
                    stack.push(SimplifyFrame::Enter(rhs));
                }
                SimplifyFrame::BinRhs {
                    term,
                    kind,
                    lhs_simplified,
                } => {
                    let sl = lhs_simplified;
                    let sr = value;
                    let result = match kind {
                        BinKind::Implies => match manager.get(sl).map(|t2| &t2.kind) {
                            Some(TermKind::False) => manager.mk_true(),
                            Some(TermKind::True) => sr,
                            _ => match manager.get(sr).map(|t2| &t2.kind) {
                                Some(TermKind::True) => manager.mk_true(),
                                // `p -> p` is a tautology – syntactic
                                // identity after simplification.  This is
                                // the reflexive-implication shape the set
                                // axioms instantiate into (`A3[z,z]`'s
                                // antecedent `member(x,z) => member(x,z)`);
                                // collapsing it turns the instance into the
                                // unit `subset(z,z)`, forcing the diagonal
                                // pin the SAT core otherwise dodges by
                                // committing the wrapper Boolean false.
                                _ if sl == sr => manager.mk_true(),
                                _ => manager.mk_implies(sl, sr),
                            },
                        },
                        BinKind::Eq => self.simplify_eq(sl, sr, manager),
                        BinKind::Le => self.simplify_le(sl, sr, manager),
                        BinKind::Lt => self.simplify_lt(sl, sr, manager),
                        // a >= b ≡ b <= a
                        BinKind::Ge => self.simplify_le(sr, sl, manager),
                        // a > b ≡ b < a
                        BinKind::Gt => self.simplify_lt(sr, sl, manager),
                        BinKind::Select => manager.mk_select(sl, sr),
                    };
                    cache.insert(term, result);
                    value = result;
                }
                SimplifyFrame::ApplyArgs {
                    term,
                    func,
                    sort,
                    args,
                    next,
                    mut simplified,
                } => {
                    simplified.push(value);
                    if let Some(&next_arg) = args.get(next) {
                        stack.push(SimplifyFrame::ApplyArgs {
                            term,
                            func,
                            sort,
                            args,
                            next: next + 1,
                            simplified,
                        });
                        stack.push(SimplifyFrame::Enter(next_arg));
                    } else {
                        let fname = manager.resolve_str(func).to_string();
                        let result = manager.mk_apply(&fname, simplified, sort);
                        cache.insert(term, result);
                        value = result;
                    }
                }
                SimplifyFrame::QuantBody {
                    term,
                    vars,
                    patterns,
                    is_forall,
                    sort,
                } => {
                    let sb = value;
                    let result = match manager.get(sb).map(|t2| &t2.kind) {
                        // A constant body makes the binder that constant:
                        // `forall x. true -> true`, `forall x. false ->
                        // false`, and dually for `exists`.  Sound because
                        // every SMT-LIB sort is non-empty (the empty-domain
                        // counterexamples – `forall` vacuously true,
                        // `exists` vacuously false – cannot arise).  This
                        // is what turns
                        // `(forall x. P(x) => P(x)) => subset(z,z)` into
                        // the forcing unit `subset(z,z)` at emission: the
                        // `p -> p` collapse under the binder yields
                        // `forall x. true`, which now folds away.
                        Some(TermKind::True) | Some(TermKind::False) => sb,
                        _ => {
                            let kind = if is_forall {
                                TermKind::Forall {
                                    vars,
                                    body: sb,
                                    patterns,
                                }
                            } else {
                                TermKind::Exists {
                                    vars,
                                    body: sb,
                                    patterns,
                                }
                            };
                            manager.intern_term(kind, sort)
                        }
                    };
                    cache.insert(term, result);
                    value = result;
                }
            }
        }
        value
    }

    /// Simplify `lhs = rhs` when both are integer constants
    fn simplify_eq(&self, lhs: TermId, rhs: TermId, manager: &mut TermManager) -> TermId {
        if lhs == rhs {
            return manager.mk_true();
        }
        let l = manager.get(lhs).cloned();
        let r = manager.get(rhs).cloned();
        if let (Some(lt), Some(rt)) = (l, r) {
            if let (TermKind::IntConst(a), TermKind::IntConst(b)) = (&lt.kind, &rt.kind) {
                return if a == b {
                    manager.mk_true()
                } else {
                    manager.mk_false()
                };
            }
        }
        manager.mk_eq(lhs, rhs)
    }

    /// Simplify `lhs <= rhs` when both are integer constants
    fn simplify_le(&self, lhs: TermId, rhs: TermId, manager: &mut TermManager) -> TermId {
        let l = manager.get(lhs).cloned();
        let r = manager.get(rhs).cloned();
        if let (Some(lt), Some(rt)) = (l, r) {
            if let (TermKind::IntConst(a), TermKind::IntConst(b)) = (&lt.kind, &rt.kind) {
                return if a <= b {
                    manager.mk_true()
                } else {
                    manager.mk_false()
                };
            }
        }
        manager.mk_le(lhs, rhs)
    }

    /// Simplify `lhs < rhs` when both are integer constants
    fn simplify_lt(&self, lhs: TermId, rhs: TermId, manager: &mut TermManager) -> TermId {
        let l = manager.get(lhs).cloned();
        let r = manager.get(rhs).cloned();
        if let (Some(lt), Some(rt)) = (l, r) {
            if let (TermKind::IntConst(a), TermKind::IntConst(b)) = (&lt.kind, &rt.kind) {
                return if a < b {
                    manager.mk_true()
                } else {
                    manager.mk_false()
                };
            }
        }
        manager.mk_lt(lhs, rhs)
    }

    /// Enumerate all combinations up to a maximum total count.
    fn enumerate_combinations_blind(
        &self,
        candidates: &[Vec<TermId>],
        max_total: usize,
    ) -> Vec<Vec<TermId>> {
        if candidates.is_empty() {
            return vec![vec![]];
        }

        let mut results = Vec::new();
        let mut indices = vec![0usize; candidates.len()];

        loop {
            let combo: Vec<TermId> = indices
                .iter()
                .enumerate()
                .filter_map(|(i, &idx)| candidates.get(i).and_then(|c| c.get(idx).copied()))
                .collect();

            if combo.len() == candidates.len() {
                results.push(combo);
            }

            if results.len() >= max_total {
                break;
            }

            // Increment indices (odometer style)
            let mut carry = true;
            for (i, idx) in indices.iter_mut().enumerate() {
                if carry {
                    *idx += 1;
                    let limit = candidates.get(i).map_or(1, |c| c.len());
                    if *idx >= limit {
                        *idx = 0;
                    } else {
                        carry = false;
                    }
                }
            }

            if carry {
                break;
            }
        }

        results
    }
}

impl Default for MBQIIntegration {
    fn default() -> Self {
        Self::new()
    }
}

/// Key for instantiation deduplication
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct InstantiationKey {
    quantifier: TermId,
    binding: Vec<(nixie_core::interner::Spur, TermId)>,
}

impl From<&Instantiation> for InstantiationKey {
    fn from(inst: &Instantiation) -> Self {
        let mut binding: Vec<_> = inst.substitution.iter().map(|(&k, &v)| (k, v)).collect();
        binding.sort_by_key(|(k, _)| *k);
        Self {
            quantifier: inst.quantifier,
            binding,
        }
    }
}

/// Default callback implementation (no-op)
#[derive(Debug)]
pub struct DefaultCallback {
    stop_requested: bool,
}

impl DefaultCallback {
    pub fn new() -> Self {
        Self {
            stop_requested: false,
        }
    }

    pub fn request_stop(&mut self) {
        self.stop_requested = true;
    }
}

impl Default for DefaultCallback {
    fn default() -> Self {
        Self::new()
    }
}

impl SolverCallback for DefaultCallback {
    fn on_instantiation(&mut self, _inst: &Instantiation) {}
    fn on_conflict(&mut self, _quantifier: TermId, _reason: &[TermId]) {}
    fn on_round_start(&mut self, _round: usize) {}
    fn on_round_end(&mut self, _round: usize, _result: &MBQIResult) {}
    fn should_stop(&self) -> bool {
        self.stop_requested
    }
}

// Split into its own file purely to keep this file under the workspace's
// 2000-line-per-file ceiling; as a child module it still sees this module's
// private items.
#[cfg(test)]
mod tests;
