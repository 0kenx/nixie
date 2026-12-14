//! The CDCL core's state, by concern (ADR 0029, ADR 0030).
//!
//! `Solver` keeps the search's hot state at its top level – the clause
//! database, the trail, the watches, the branching heuristics, the
//! statistics – and stores everything a pass, a schedule or a proof keeps
//! between calls as a component here, under the name of its concern. A
//! field joins the component that owns it, never the parent; a component
//! that grows past forty fields is two components.

use super::*;

/// Measurement and differential-test probes of the propagation kernels.
#[derive(Debug)]
pub(crate) struct Probes {
    #[cfg(test)]
    pub(super) propagate_legacy_oracle: bool,
    /// Read-only observations; never consulted by search or propagation.
    #[cfg(feature = "bcp-groups")]
    pub(crate) watch_group_stats: Option<Box<crate::watch_groups::Collector>>,
    #[cfg(feature = "bcp-regions")]
    pub(crate) region_stats: Option<Box<crate::region_stats::Collector>>,
    #[cfg(feature = "clause-traffic")]
    pub(crate) clause_traffic: Option<Box<crate::clause_traffic::Collector>>,
    /// Frozen-at-construction snapshot of the process-wide scan gates
    /// (`NIXIE_CWRITE` trace target, AVX2 block-prefilter switch) so the
    /// watch-list scan prologue reads a plain field instead of two
    /// `OnceLock`s per scan (`list_kernel::ScanProbes`; scan #3 item #7).
    pub(super) scan_probes: crate::solver::propagate::list_kernel::ScanProbes,
    /// Compare the compact round index with the original database lookups.
    #[cfg(test)]
    pub(super) subsume_database_oracle: bool,
}

/// What bounds or interrupts a solve, and the per-solver overrides of process knobs.
#[derive(Debug)]
pub(crate) struct Control {
    /// Optional per-call propagation step limit for preprocessing passes
    /// (lucky/probing/vivify). When set, `propagate` stops and sets
    /// `propagate_aborted` once the limit is reached, so a single doomed
    /// cascade can't run unbounded (it was a ~7s slowdown on Urquhart). `None`
    /// (the default, used by the real search) means no limit.
    pub(super) propagate_step_limit: Option<u64>,
    /// Set by `propagate` when it bailed early due to `propagate_step_limit`.
    pub(super) propagate_aborted: bool,
    pub(super) interrupt: Option<Arc<AtomicBool>>,
    /// The flag a poll hook is read under when the caller attached none of
    /// their own; nothing raises it. `Some` only while it *is* the attached
    /// flag, so that detaching the hook takes back exactly this one and
    /// never a caller's.
    pub(super) own_flag: Option<Arc<AtomicBool>>,
    /// Optional conflict budget. When `Some(n)`, the search loop returns
    /// [`SolverResult::Unknown`] once `n` conflicts have been reached instead of
    /// running unbounded. `None` (the default) means no conflict limit. This is
    /// the resource budget consulted by the CDCL loop and drives, e.g.,
    /// `nixie-cli --timeout`-style bounded solving.
    pub(super) max_conflicts: Option<u64>,
    /// Cumulative decision ceiling; reset preserves the configured limit.
    pub(super) max_decisions: Option<u64>,
    /// Explicit caller deadline; never used as a search heuristic.
    pub(super) deadline: Option<nixie_time::Instant>,
    pub(super) deadline_poll_countdown: u16,
    /// The caller's poll hook ([`Solver::set_poll`]); `None` unless one is
    /// attached. Read under `interrupt`'s branch, so a search with neither
    /// pays for neither.
    pub(super) poll: Option<SearchPoll>,
    /// Counts the polls down to the next call of the hook, as
    /// `deadline_poll_countdown` does for the clock.
    pub(super) poll_countdown: u16,
}

/// Conflict analysis: the learnt clause under construction, its marks, minimization and shrinking.
#[derive(Debug)]
pub(crate) struct Analysis {
    /// OTFS (`NIXIE_OTFS`): the current analysis's newly-marked literals,
    /// collected so an on-the-fly strengthening can restart the analysis and
    /// un-mark exactly what this pass created. Reused across conflicts
    /// (cleared at `analyze` start while armed; empty otherwise).
    pub(super) otfs_analyzed: SmallVec<[Lit; 64]>,
    /// Learnt clause for conflict analysis
    pub(super) learnt: SmallVec<[Lit; 32]>,
    /// Seen flags for conflict analysis
    pub(crate) seen: Vec<bool>,
    /// Level marks for LBD computation
    pub(super) level_marks: Vec<u32>,
    /// Current mark counter for LBD computation
    pub(super) lbd_mark: u32,
    /// cadical `Clause::used`: recency-of-use stamp per learned clause id
    /// (`max_used` = 31 set on every analysis bump, decremented once per
    /// reduction round; glue-tiered retention reads it). Indexed by
    /// `ClauseId::index()`.
    pub(super) cadical_used: Vec<u8>,

    /// kissat `statistics.used[mode].glue[glue]` – per-mode used-by-glue
    /// histogram feeding the dynamic tier bounds of `kissat_tier_limits`
    /// (`NIXIE_KISSAT_REDUCE`; glue clamped to 31).
    pub(super) kissat_used_hist: [[u64; 32]; 2],
    /// Chronological backtracking helper
    pub(super) chrono_backtrack: ChronoBacktrack,
    /// Clause activity bump increment (for MapleSAT-style clause bumping)
    pub(super) clause_bump_increment: f64,
    /// Per-decision-level count of literals marked `seen` during the current
    /// conflict analysis (cadical `Level::seen.count`). Feeds Don Knuth's
    /// `seen.count < 2` gate in clause minimization.
    pub(super) seen_level_count: Vec<u32>,
    /// Shrink-study accumulator (NIXIE_SHRINK_TRACE=1):
    /// (analyzes, learnt_lits, singleton_blocks, multi_blocks,
    ///  multi_block_lits, walk_success, walk_fail, fallback_saved).
    pub(super) shrink_trace: (u64, u64, u64, u64, u64, u64, u64, u64),
    /// Position-indexed summary of `MF_SHRINKABLE` for the shrink block
    /// scan (`solver/conflict.rs`): one [`ShrinkChunk`] per 64 trail
    /// positions, epoch-stamped per block so stale entries read as empty
    /// without a clearing pass. Capacity retained across conflicts.
    pub(super) shrink_summary: Vec<ShrinkChunk>,
    /// Monotone block counter stamping [`Solver::shrink_summary`].
    pub(super) shrink_epoch: u64,
    /// Epoch of the current block's active summary, or `None` while the
    /// block's scan is still probe-only (see `solver/conflict.rs`:
    /// activation is lazy, so dense blocks never pay for the summary).
    pub(super) shrink_active_epoch: Option<u64>,
    /// Shrink-study failure-reason counters (NIXIE_SHRINK_TRACE=1).
    pub(super) shrink_fail_low: u64,
    pub(super) shrink_fail_above: u64,
    pub(super) mini_reject_no_reason: u64,
    pub(super) mini_reject_poison: u64,
    pub(super) mini_reject_conflict_level: u64,
    pub(super) mini_reject_knuth: u64,
    pub(super) mini_reject_early_abort: u64,
    /// Per-decision-level smallest trail index among `seen` literals of the
    /// current analysis (cadical `Level::seen.trail`, reset to `u32::MAX`).
    /// Feeds the `v.trail <= l.seen.trail` early abort in minimization.
    pub(super) seen_level_trail: Vec<u32>,
    /// Decision levels that contributed a `seen` literal to the current
    /// analysis (cadical `levels`), so the two vectors above are reset in
    /// O(contributing levels), not O(num levels).
    pub(crate) seen_levels: Vec<u32>,
    /// Glue of the last completed 1-UIP analysis **walk**: the number of
    /// distinct decision levels touched by the whole resolution walk
    /// (`seen_levels.len() - 1`, cadical `const int glue = levels.size() - 1`
    /// in `analyze`).  This is *not* the LBD of the stored clause: cadical
    /// feeds this walk statistic into the restart EMAs
    /// (`UPDATE_AVERAGE (averages.current.glue.fast/slow, glue)`), while the
    /// clause's own literal-level glue is a separate quantity there (tier
    /// assignment and `recompute_glue`).  The two differ wildly in
    /// distribution – the walk glue is larger and far noisier, which is
    /// exactly what makes the focused Glucose restart condition cross its
    /// margin early and often (cadical's first restart fires around conflict
    /// 73 on `stable-300`; feeding the smoother clause LBD instead starved
    /// our restarts until conflict ~1100 and locked the search into tall
    /// sparse-trail equilibria).
    pub(super) analysis_walk_glue: u32,
    /// Previous conflict's `analysis_walk_glue` – the lagged value the
    /// `NIXIE_GLUE_NULL` matched null feeds into the restart EMAs (same
    /// distribution, same timing, no current-conflict information).
    pub(super) analysis_walk_glue_prev: u32,
    /// The genuine conflict level of the analysis in progress (the highest
    /// decision level among the conflict clause's literals, which under
    /// chronological backtracking can sit below `decision_level()`).
    /// Minimization must reject literals at this level (cadical
    /// `v.level == level`), not at `decision_level()`.
    pub(super) current_conflict_level: u32,
    /// Per-conflict cache of expanded `Reason::Theory` antecedent tails for
    /// clause minimization and shrinking (issue #177).  Populated lazily only
    /// when a `Reason::Theory` literal is encountered and cleared in
    /// `clear_minimize_flags` only when non-empty.
    pub(super) mini_theory_cache: Vec<SmallVec<[Lit; 8]>>,
    /// Maps a variable whose `Reason::Theory` tail is cached in
    /// [`Self::mini_theory_cache`] to its slot index for the current conflict.
    pub(super) mini_theory_index: FxHashMap<Var, u32>,
    /// On-demand explanations resolved during the current conflict that qualify
    /// for Local-tier BCP caching once analysis finishes (issue #146).
    pub(super) resolved_lazy_reasons: Vec<(Lit, SmallVec<[Lit; 8]>)>,
}

/// The LRAT proof's clause identifiers and the antecedent chains under construction.
#[derive(Debug)]
pub(crate) struct LratIds {
    /// Level-0 units forced by `add_clause`'s effective-unit path during
    /// parsing, waiting for their LRAT flush at solve entry (emitting them
    /// mid-parse would allocate derived ids inside the original-clause
    /// prefix and desynchronize every later original's id – see the
    /// ForceUnitAtLevelZero sites). Each entry is `(forced literal, forcing
    /// clause)`.
    pub(super) pending_parse_unit_flushes: Vec<(crate::literal::Lit, ClauseId)>,
    /// True once drat_emit_empty has concluded the proof with the empty
    /// clause. Guards against double finalization (a second UNSAT solve
    /// emitting a second empty clause). Ported from v0.3.2's
    /// `lrat_unsat_finalized`.
    pub(super) lrat_finalized: bool,
    /// Monotonic clause-id counter (`clause_id` in upstream). Original clauses
    /// draw ids `1..K` in file order; derived clauses draw the rest. Maintained
    /// only while a proof is active.
    pub(crate) clause_id: i64,
    /// Per-stored-clause LRAT id, indexed by `ClauseId.index()` (`c->id` in
    /// upstream). `0` = unassigned/none. Grown only while `lrat` is on.
    pub(super) clause_lrat_id: Vec<i64>,
    /// Per-literal unit-clause id table (`unit_clauses_idx` in upstream),
    /// indexed by `Lit::index()` (`2·var + sign`). Holds the LRAT id of the
    /// (original or derived) unit clause fixing that literal true. Grown only
    /// while `lrat` is on.
    pub(super) unit_clauses_idx: Vec<i64>,
    /// LRAT RUP-chain scratch (`lrat_chain` in upstream): reason-clause ids
    /// collected during 1-UIP analysis, in trail-walk order, reversed at the
    /// end. Always present (empty when no proof).
    pub(super) lrat_chain: Vec<i64>,
    /// Unit-clause id chain collected during analysis (`unit_chain`):
    /// level-0 literals resolved out of reason clauses. Appended to
    /// `lrat_chain` before the final reversal.
    pub(super) unit_chain: Vec<i64>,
    /// Minimization chain scratch (`mini_chain` / `minimize_chain`): per
    /// Minimization chain scratch (`mini_chain` / `minimize_chain`): per
    /// minimized-away literal's reason sub-chain.
    pub(super) mini_chain: Vec<i64>,
    /// Level-0 literals marked `seen` during analysis, for cleanup
    /// (`unit_analyzed` in upstream).
    pub(super) unit_analyzed: Vec<i32>,
    /// Packed per-literal minimization flags (`Flags` in upstream), indexed by
    /// `Lit::index()`. Bit layout: [`MF_KEEP`]|[`MF_POISON`]|[`MF_REMOVABLE`]|
    /// [`MF_ADDED`]|[`MF_SEEN`]. Grown only while `lrat` is on.
    pub(super) lrat_flags: Vec<u8>,
    /// Literals marked during minimization, for flag cleanup (`minimized`).
    pub(super) lrat_minimized: Vec<i32>,
}

/// The date a relevancy deferral is memoised under (see
/// [`Phases::relevancy_irrel_epoch`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct RelevancyStamp {
    pub(super) base: u64,
    pub(super) pos: u64,
    pub(super) neg: u64,
}

/// Saved, best and target phases, rephasing and the SAT-caching schedule.
#[derive(Debug)]
pub(crate) struct Phases {
    /// Prefer these variables before VSIDS (highest priority first). Cleared
    /// when empty; used for finite-domain table-index equalities.
    pub(super) domain_priority: Vec<Var>,
    /// Which branching strategy supplied the last decision variable. See
    /// [`BranchSource`]; set inside [`Solver::pick_branch_var`], read by the
    /// optional decision tracer.
    pub(super) last_branch_source: BranchSource,
    /// Relevancy (`NIXIE_SAT_RELEVANCY=1`): the date at which each variable
    /// was last found to have no unsatisfied clause (`u64::MAX`: never) –
    /// the search epoch (the trail's backtrack count plus the clause
    /// database's and the binary graph's ever-added counts) and the clock of
    /// the last watch placed on either of its lists.  Within one epoch an
    /// assignment satisfies clauses and never unsatisfies one, and a clause
    /// is added only with a new epoch; what an assignment does change is
    /// which literals a clause is watched by – a falsified watch moves onto
    /// an unassigned literal, and that literal's variable is relevant from
    /// then on.
    pub(super) relevancy_irrel_epoch: Vec<RelevancyStamp>,
    /// Variables found irrelevant and popped off the VSIDS heap: out of the
    /// heap until a rescan at a drained heap finds one of theirs unsatisfied.
    pub(super) relevancy_deferred: Vec<Var>,
    /// Variables a propagator constrains without clauses (the FSM and CP
    /// registrations, `Solver::keep_relevant`): relevancy leaves them alone.
    pub(super) relevancy_always: Vec<bool>,
    /// Whether a variable was ever in a clause (every literal of each clause
    /// at its attach, both polarities of a binary).  A variable in none is
    /// an atom the solver minted for the search to decide – an interface
    /// equality, an arrangement split – and relevancy decides it as before.
    pub(super) relevancy_occurs: Vec<bool>,
    /// The equality atoms (`Solver::note_trichotomy`) whose trichotomy
    /// clause `(= a b) ∨ (< a b) ∨ (> a b)` and exclusion clauses
    /// `(¬eq ∨ ¬lt)`, `(¬eq ∨ ¬gt)` are in the database, with their two
    /// strict atoms.  Under relevancy those clauses make their literals
    /// relevant by the equality's value alone: the strict atoms only once it
    /// is false (then one of them must be decided), the equality never
    /// through them (the trichotomy is a tautology).
    pub(super) trichotomy_eq: Vec<Option<(Var, Var)>>,
    /// Phase saving: last polarity assigned to each variable
    /// (cadical `phases.saved`).
    pub(super) phase: Vec<bool>,
    /// Theory-supplied deterministic initial phases.  Unlike ordinary saved
    /// phases these are not randomized or globally inverted; they are used for
    /// atoms where a theory can provide a mutually coherent candidate model
    /// (for example, an acyclic orientation of arithmetic disequalities).
    /// They remain decision preferences only: clauses may propagate the
    /// opposite value and conflict analysis remains unchanged.  Takes
    /// precedence over target and saved phases exactly like cadical's
    /// `phases.forced` (see `decision_polarity`).
    pub(super) deterministic_phase: Vec<Option<bool>>,
    /// Best partial assignment ever seen (cadical `phases.best`): the saved
    /// phases copied at the moment the trail's largest conflict-free prefix
    /// (`no_conflict_until`) exceeded every earlier one (`best_assigned`).
    /// Restored by the `best` rephase strategy.
    pub(super) best_phase: Vec<bool>,
    /// Target phases (cadical `phases.target`): like `best_phase` but
    /// re-established from scratch after every rephase – the phase snapshot
    /// the decision heuristic prefers while in stable mode
    /// (cadical `decide_phase(idx, target)`).
    pub(super) target_phase: Vec<bool>,
    /// Sticky SAT-phase assignment (Z3 `m_best_phase` under `PS_SAT_CACHING`).
    pub(super) sat_caching_phase: Vec<bool>,
    /// Whether the two-phase search is currently in Z3's SAT state.
    pub(super) sat_caching_sat_phase: bool,
    /// Conflicts spent in the current SAT/UNSAT period (`m_phase_counter`).
    pub(super) sat_caching_phase_counter: u64,
    /// Conflict threshold that ends the current period (`m_search_next_toggle`).
    pub(super) sat_caching_next_toggle: u64,
    /// Growing UNSAT-period budget (`m_search_unsat_conflicts`).
    pub(super) sat_caching_unsat_budget: u64,
    /// Growing SAT-period budget (`m_search_sat_conflicts`).
    pub(super) sat_caching_sat_budget: u64,
    /// Longest prefix recorded in the current SAT period (`m_best_phase_size`).
    pub(super) sat_caching_best_size: usize,
    /// Slow EMA of conflict-free prefix length during UNSAT periods.
    pub(super) sat_caching_trail_avg: f64,
    /// Size of the conflict-free trail prefix recorded in `target_phase`
    /// (cadical `target_assigned`; reset to 0 after each rephase).
    pub(super) target_assigned: usize,
    /// Size of the conflict-free trail prefix recorded in `best_phase`
    /// (cadical `best_assigned`; reset to 0 when the last rephase was a
    /// `best` rephase and a conflict has happened since).
    pub(super) best_assigned: usize,
    /// Largest trail prefix that propagated without conflict
    /// (cadical `no_conflict_until`): updated by `propagate` – set to the full
    /// trail on a clean fixpoint, to the prefix before the current decision
    /// level on a conflict – and clamped by every backtrack. Read by
    /// [`Solver::update_target_and_best`].
    pub(super) no_conflict_until: usize,
    /// Type of the most recent rephase (cadical `rephased` char). Cleared by
    /// `update_target_and_best` once a conflict has occurred since it was
    /// set, which is also what re-arms target/best recording.
    pub(super) rephased: Option<RephaseKind>,
    /// Conflict count at the most recent rephase (cadical
    /// `last.rephase.conflicts`).
    pub(super) last_rephase_conflicts: u64,
    /// Next conflict count at which to rephase (cadical `lim.rephase`).
    pub(super) lim_rephase: u64,
    /// Per-mode rephase round counters `[focused, stable]` (cadical
    /// `lim.rephased[stable]`); reset at every solve start like cadical's
    /// `init_search_limits`.
    pub(super) rephase_rounds: [u64; 2],
    /// Search ticks at the last walk (cadical `last.walk.ticks`); the walk
    /// effort budget is a per-mille fraction of the ticks accumulated since.
    pub(super) last_walk_ticks: u64,
    /// PRNG state (xorshift64)
    pub(super) rng_state: u64,
    /// Seed [`Self::rng_state`] was initialized from (set via
    /// [`Solver::set_rng_seed`]); `reset()` restores the same stream so
    /// per-seed trajectories stay reproducible across repeated solves.
    pub(super) rng_seed: u64,
    /// Whether the last rephase round was a debug no-op (see
    /// `NIXIE_REPHASE_OFF`): the post-rephase restart-consistency check must
    /// be skipped then, since no root backtrack ran.
    pub(super) rephase_skipped: bool,
}

/// Restarts and mode switching: glue averages, stabilization and the tiered schedule.
#[derive(Debug)]
pub(crate) struct Restarts {
    /// Current restart threshold
    pub(super) restart_threshold: u64,
    /// Luby sequence index for restarts
    pub(super) luby_index: u64,
    /// cadical-style stable/focused mode flag. Focused (false) = frequent
    /// restarts (aggressive search); stable (true) = rare restarts + rephase
    /// (deep exploration). Alternated on a growing schedule.
    pub(super) stable: bool,
    /// Stabilization phase counter (drives the quadratic switch-interval
    /// growth).
    pub(super) stabphases: u64,
    /// Per-mode glue averages (current/saved), swapped on stable/focused
    /// transitions (cadical `swap_averages`).
    pub(super) glue_current: GlueAverages,
    /// Conflict index at the last restart (any mode) – the denominator of
    /// the current restart gap (T1 stall trigger; see `learn.rs`).
    pub(super) last_restart_conflict: u64,
    /// EMA (window 8) of observed restart gaps in conflicts. cadical's
    /// focused Glucose trigger restarts on glue *degradation* only; when the
    /// glue stream is uniform-huge (worker_550/qwh class, avg LBD 241–517)
    /// the fast EMA never crosses 1.10× slow and focused restarts stop
    /// firing entirely (measured 19 restarts per 25.5k conflicts vs
    /// cadical's 226 – the 2026-09-07 tier-1 diagnosis). This EMA feeds the
    /// opt-in stall trigger (`NIXIE_RESTART_STALL=<multiplier>`), never the
    /// default path.
    pub(super) restart_gap_ema: f64,
    /// Focused-margin null arm (`NIXIE_FOCUSED_MARGIN_NULL=1`): pass
    /// counter for the every-k-th-fire null (`NIXIE_FOCUSED_FIRE_EVERY`,
    /// default 20). The v1 scrambled-reference form (a glue ring + xorshift
    /// draw) was measured magnitude-broken and removed; see
    /// `2026-09-11-drought-gate-calibration.md` round 6.
    pub(super) glue_null_pos: usize,
    /// Dec/conf-adaptive margin arm state (`NIXIE_FOCUSED_ADAPTIVE=1`):
    /// EMA of decisions-per-conflict and the decisions watermark it is
    /// updated from. Default path never touches these.
    pub(super) dec_conf_ema: f64,
    pub(super) dec_conf_last_decisions: u64,
    /// Matched-null machinery for the T1 stall trigger
    /// (`NIXIE_RESTART_STALL_NULL=1`): a ring of recent restart gaps and a
    /// second EMA fed from *pseudo-randomly reordered* ring entries. Same
    /// gap magnitudes, same window – the alignment between the current gap
    /// and the threshold carries no stall information. Only touched when
    /// the null is armed (the PRNG draw would otherwise perturb other
    /// seeded consumers and break default-off trajectory identity).
    pub(super) restart_gap_ring: [f64; 8],
    pub(super) restart_gap_ema_null: f64,
    pub(super) glue_saved: GlueAverages,
    /// Knuth reluctant-doubling (Luby) restart trigger for stable mode.
    pub(crate) reluctant: Reluctant,
    /// Per-mode tick (propagation) accumulators (cadical `stats.ticks.search`).
    pub(super) ticks_focused: u64,
    pub(super) ticks_stable: u64,
    /// cadical `lim.restart`: next conflict count at which to check the
    /// focused-mode Glucose restart condition.
    pub(super) lim_restart: u64,
    /// Tiered-schedule arm state (`NIXIE_TIERED`, pre-registered in
    /// `agent/memory/studies/2026-09-12-tiered-schedule-port.md`):
    /// completed mode switches (drives the `1e3 x count x log10(count+9)^4`
    /// focused-phase growth, `count = switches/2`).
    pub(super) tiered_switched: u64,
    /// Conflict limit of the current focused phase (kissat `lim.mode.conflicts`).
    pub(super) tiered_lim_conflicts: u64,
    /// Tick limit of the current stable phase, on the summed
    /// focused+stable tick counter (kissat `lim.mode.ticks`).
    pub(super) tiered_lim_ticks: u64,
    /// Summed ticks at the current phase's entry (measures each phase's
    /// consumed ticks; the focused phase's delta becomes the next stable
    /// phase's budget - kissat `update_mode_limit`).
    pub(super) tiered_phase_entry_ticks: u64,
    /// Min-gap before the focused Glucose condition may be evaluated again
    /// (kissat `lim.restart`, re-armed after every focused restart and on
    /// switch-to-focused; grows as `max(1, log10(restarts+9))`).
    pub(super) tiered_focused_restart_limit: u64,
    /// The null arm's per-phase policy coin (only read when
    /// `NIXIE_TIERED_NULL` is armed, so the default path never draws).
    pub(super) tiered_policy_stable: bool,
    /// cadical `lim.stabilize` expressed in ticks of the upcoming mode.
    pub(super) lim_stabilize: u64,
    /// Faithful-stabilize port (`NIXIE_STAB_FAITHFUL`, study in
    /// `agent/memory/studies/`): cadical `inc.stabilize` – the tick length of the
    /// first focused phase, measured at its end; 0 until then. Later phase
    /// lengths are `stab_inc x stabphases^2`.
    pub(super) stab_inc: u64,
    /// Tick counter of the current mode captured at its last stabilization
    /// switch (cadical `last.stabilize.ticks`, taken per mode).
    pub(super) stab_last_ticks: u64,
    /// Scratch for the shuffled-phase-length null (`NIXIE_STAB_NULL`): the
    /// not-yet-consumed quadratic sequence values.
    pub(super) stab_null_pending: Vec<u64>,
    /// For Glucose-style restarts: average LBD of recent conflicts
    pub(super) recent_lbd_sum: u64,
    /// Number of conflicts contributing to recent_lbd_sum
    pub(super) recent_lbd_count: u64,
    /// Fast EMA of learned-clause LBD (short window) for Glucose restarts.
    /// Restart when this exceeds the slow EMA – clause quality is degrading.
    pub(super) lbd_ema_fast: f64,
    /// Slow EMA of learned-clause LBD (long window) for Glucose restarts.
    pub(super) lbd_ema_slow: f64,
    /// Global average LBD for local restarts
    pub(super) global_lbd_sum: u64,
    /// Number of conflicts contributing to global LBD
    pub(super) global_lbd_count: u64,
    /// Conflicts since last local restart
    pub(super) conflicts_since_local_restart: u64,
}

/// Learned-clause database reduction.
#[derive(Debug)]
pub(crate) struct Reduction {
    /// Learned clause IDs for deletion
    pub(super) learned_clause_ids: Vec<ClauseId>,
    /// Number of conflicts since last clause deletion
    pub(super) conflicts_since_deletion: u64,
    /// Level-0 trail length at the last [`Solver::sweep_root_fixed_clauses`]
    /// (cadical `last.collect.fixed`): the sweep only runs when new root
    /// facts appeared since the previous one.
    pub(super) last_sweep_fixed: usize,
    /// cadical-reduce port (`NIXIE_CADICAL_REDUCE`, study in
    /// `agent/memory/studies/`): conflict count at which the next cadical-style
    /// reduction fires (cadical `lim.reduce`; first at `reduceinit` = 300).
    pub(super) cadical_reduce_next: u64,
    /// Completed cadical-style reductions (cadical `stats.reductions`;
    /// feeds the growing `delta = reduceint * sqrt(conflicts)` schedule).
    pub(super) cadical_reductions: u64,
    /// Memory optimizer with size-class pools for clause allocation
    pub(super) memory_optimizer: MemoryOptimizer,
}

/// The in-processing schedule, its budgets and diagnostics, probing and transitive reduction.
#[derive(Debug)]
pub(crate) struct Inprocessing {
    /// Subsume-residue classification (`NIXIE_LOG_ELIM`): clause-id
    /// watermark set at elimination-round start; inter-round subsume
    /// removals/shrinks at or above it are *fresh* (round-created
    /// resolvents), below it *old* (pre-round originals).  0 = inactive.
    pub(super) diag_fresh_from: u64,
    pub(super) diag_sub_old: usize,
    pub(super) diag_sub_fresh: usize,
    /// Conflicts since last inprocessing
    pub(super) conflicts_since_inprocessing: u64,

    /// Per-pass deltas of the most recent `inprocess()` round
    /// (`[els, units, shrunk, subsumed, transred-removed, transred-failed,
    /// vivify-shortened, vivify-subsumed]`),
    /// written only when `NIXIE_INPROC_TRACE` is on.  Purely diagnostic –
    /// never read by search logic (2026-09-04 gating follow-up telemetry).
    /// Slots 6-7 were added 2026-09-12 for the inprocessing-amplitude
    /// diagnosis: vivify's shortenings were previously invisible (they tick
    /// no `SolverStats` counter), which made per-pass yield comparison
    /// against cadical's `vivified`/`vivifysubs` statistics impossible.
    pub(super) inproc_diag: [u64; 8],

    /// Per-pass cost attribution of the most recent `inprocess()` round
    /// (`[els_props, purelit_subsume_props, vivify_props, transred_props]`),
    /// written only when `NIXIE_INPROC_TRACE` is on.  Diagnostic only.
    pub(super) inproc_diag_props: [u64; 5],
    /// Per-pass WALL attribution of the most recent `inprocess()` round
    /// (microseconds; `[els, bva, pure+sub, vivify, transred]`),
    /// trace-gated.  Diagnostic only.
    pub(super) inproc_diag_wall: [u64; 5],

    /// Completed mid-search `inprocess()` rounds (the effort-schedule
    /// study's round counter; drives the cadical `log10(rounds + 9)` interval
    /// growth under `NIXIE_INPROC_SCHED`).
    pub(super) inproc_rounds_done: u64,

    /// `stats.propagations` at the end of the last mid-search round.  The
    /// search-work window for the next round's effort-relative budgets is
    /// `stats.propagations - this mark`; round-internal propagation sits
    /// between a round's entry and its end-mark, so windows contain only
    /// search-side (and walk-side) propagation.
    pub(super) inproc_search_props_mark: u64,

    /// Ring of the two most recent true search-work windows
    /// (`[w(r-2), w(r-1)]` before round `r`).  The lag-2 matched null
    /// (`NIXIE_INPROC_SCHED_NULL`) budgets round `r` from `ring[0]`: the
    /// same window multiset, severed from the round it reacts to.
    pub(super) inproc_window_ring: [u64; 2],

    /// Total propagation spent inside mid-search rounds.  Keeps the
    /// subsume budget's reference (`cumulative search propagations`)
    /// uncontaminated by round-internal propagation.
    pub(super) inproc_round_props_total: u64,

    /// This round's effort-relative budgets (0-window = legacy absolute
    /// budgets; set by the round site under `NIXIE_INPROC_SCHED`).
    pub(super) inproc_budgets: InprocBudgets,
    /// Per-clause transred metadata, indexed by dense `ClauseId` (ids are
    /// never reused, so these vectors cannot go stale):
    /// `clause_transred_checked[i]` – binary already examined by a
    /// transitive-reduction round (cadical `Clause::transred`); reset
    /// wholesale once every candidate has been checked.
    /// `clause_hyper[i]` – produced by hyper-binary resolution (cadical
    /// `Clause::hyper`); transred skips these as candidates (they arrive in
    /// bulk, are mostly reduced away, and were non-transitive at creation).
    pub(super) clause_transred_checked: Vec<bool>,
    pub(super) clause_hyper: Vec<bool>,
    /// `propfixed` memoization for failed-literal probing (cadical
    /// `propfixed`): per-literal count of level-0 assignments at the moment
    /// that literal last propagated without conflict. Re-probing is skipped
    /// while no new level-0 facts have appeared. -1 = never probed.
    pub(super) probe_propfixed: Vec<i64>,
    /// Probe rounds completed (cadical `stats.probingphases`), driving the
    /// `25 × interval × log10(rounds+9)` re-arm schedule.
    pub(super) elim_probes_done: u64,
    /// Conflict threshold for the next probe round (cadical `lim.inprobe`).
    pub(super) lim_inprobe: u64,
    /// Whether `lim_inprobe` has been derived from the input formula size
    /// (once per solver instance; cadical keeps its initial limit on
    /// incremental solves).
    pub(super) lim_inprobe_inited: bool,
    /// Level-0 trail size after the last probe round (re-arm evidence).
    pub(super) last_probe_units: usize,
}

/// Subsumption, equivalence, factoring and sweeping: their dirty sets, scratch and schedules.
#[derive(Debug)]
pub(crate) struct Simplifiers {
    /// Completed subsume rounds (the periodic full-scan clock of
    /// `NIXIE_SUBSUME2_FULLK`).
    pub(super) subsume_rounds_done: u64,
    /// cadical `flags(lit).subsume`: literals touched by clause
    /// additions/strengthenings since the last subsume round (the dirty
    /// set driving `NIXIE_SUBSUME2` scheduling; see `solver/subsume.rs`).
    /// Conservative: marking a superset only adds candidates.
    pub(super) subsume_dirty: Vec<bool>,
    /// Marked literal codes, for O(marked) clearing at round end.
    pub(super) subsume_dirty_list: Vec<u32>,
    /// Reused scratch for `subsume_round` (2026-09-07 amortization: the
    /// per-round `vec![SmallVec::new(); 2·num_vars]` occurrence array was a
    /// ~90 MB alloc/free per round on big-DB instances – the dominant round
    /// wall cost).  Contents are cleared per round; capacity persists.
    pub(super) subsume_scratch: SubsumeScratch,
    /// Reused ELS/Tarjan scratch (2026-09-17 amortization: the per-round
    /// `vec![-1; 2·V]` / `vec![0; 2·V]` / `vec![false; 2·V]` allocations
    /// were the `extend_with`+`memset` hotspot in inprocessing-heavy
    /// profiles – b21 attributed ~2.5 % of whole-run time to their fills
    /// alone).  `index` is epoch-stamped (no fill); `on_stack` is balanced
    /// set/reset by construction; `lowlink` is written before first read;
    /// only `sub` keeps its semantic identity fill per round.
    pub(super) equiv_scratch: EquivScratch,
    /// Monotonic round stamp for `equiv_scratch`'s epoch arrays.
    pub(super) equiv_epoch: u32,
    /// Reused scratch of `pop` / `forget_learned_since`'s batched clause
    /// retraction (`retract_clauses`): the retracted ids' mark array and
    /// the dedup of their trigger literals.  Marks and flags are clear
    /// between uses.
    pub(super) retract_scratch: RetractScratch,

    /// kissat `flags(lit).factor` (set wherever `kissat_mark_added_literal`
    /// runs – our `mark_subsume_lit` sites): literal codes whose clause set
    /// changed since they were last factored.  Drives the chain factor's
    /// candidate gating (`solver/factor.rs`).
    pub(super) factor_dirty: Vec<bool>,
    /// Cumulative count of factor-dirty marks ever set (kissat
    /// `literals_factor`; incremented on each 0→1 bit flip).
    pub(super) factor_marked_total: u64,
    /// `factor_marked_total` at the last COMPLETED factor pass (kissat
    /// `limits.factor.marked`): while equal, the pass is skipped.
    pub(super) factor_marked_watermark: u64,

    /// Untried sweep candidates retained from the previous sweep round
    /// (kissat `solver->sweep_schedule`): variables that were scheduled
    /// but never reached before the tick budget died.
    pub(super) sweep_schedule: Vec<u32>,
    /// Per-variable "needs sweeping" flag (kissat `flags[idx].sweep`):
    /// marks the scheduled-but-unswept set that an incomplete round
    /// leaves behind; the next round prioritizes exactly these.
    pub(super) sweep_incomplete_flags: Vec<bool>,
    /// Whether the last sweep round ended incomplete (kissat
    /// `solver->sweep_incomplete`).
    pub(super) sweep_incomplete: bool,
    /// Completed sweeps (kissat `stats.sweep_completed`): grows the
    /// per-round environment limits (`sweepvars`/`sweepclauses` <<
    /// completed, `sweepdepth` + completed, each capped).
    pub(super) sweep_completed: u32,
    /// Sticky: a real theory has driven at least one solve of this
    /// instance. Gates the sweep off for the solver's life (see
    /// `sweep_allowed`).
    pub(super) theory_ever_attached: bool,
    /// The pre-search sweep slot has fired for this instance (kissat
    /// `probe_initially` is once-per-formula; embedded incremental
    /// solvers re-enter `solve` hundreds of times and must not re-sweep).
    pub(super) sweep_presearch_done: bool,
    /// Sweep yield-delay feedback (kissat `delays.sweep`): rounds left to
    /// skip before the sweep may fire again.
    pub(super) sweep_delay_count: u32,
    /// Current sweep delay interval (kissat `delay.current`): grows by 1
    /// per unproductive round, halves per productive one.
    pub(super) sweep_delay_current: u32,
}

/// What eliminated or substituted variables need to rebuild a model: the extension stack and its marks.
#[derive(Debug)]
pub(crate) struct Reconstruction {
    /// Freeze set (cdclt-gates-audit enabling slice): SAT variables whose
    /// assignments the theory callback observes.  Destructive preprocessing
    /// (BVE elimination, ELS folding, pure-literal elimination) skips frozen
    /// variables, which lets those passes run under a REAL theory when the
    /// caller has frozen the theory-mapped set – the transforms then only
    /// touch Boolean-structure (Tseitin/gate) variables the theory never
    /// sees.  Frozen forever once frozen: the set only ever shrinks what the
    /// passes may do, so retaining entries past a hypothetical un-mapping is
    /// the conservative direction.
    pub(super) frozen_vars: FxHashSet<Var>,
    /// Whether [`Solver::freeze_theory_vars`] has been called – the
    /// precondition that relaxes the `real_theory_attached` gates.
    pub(super) theory_vars_frozen: bool,
    /// Model-reconstruction stack for pure literals eliminated during
    /// inprocessing. Pure-literal elimination deletes clauses that are only
    /// satisfiable *if* the pure literal is fixed to its polarity; the search
    /// itself may assign the variable the opposite phase, so each recorded
    /// literal is forced to `true` in the reconstructed model (see
    /// [`Solver::save_model`]). At most one polarity per variable is recorded.
    pub(super) pure_literal_reconstruction: Vec<Lit>,
    /// The original clauses pure-literal elimination retired, per recorded
    /// pin (`pure_literal_reconstruction` and this table are pushed in
    /// lockstep; one entry per pin). A clause retired for several pure
    /// literals is listed under each of them (over-resurrection on any one
    /// voiding is sound; under-resurrection is not).
    ///
    /// [`Solver::void_elimination_promises`] re-asserts these clauses as
    /// live originals the moment a later `add_clause` mentions the pin's
    /// opposite polarity – see that method for why the pin alone is then no
    /// longer a sound model reconstruction.
    pub(super) pure_deleted_clauses: Vec<(Lit, Vec<SmallVec<[Lit; 8]>>)>,
    /// Variables whose extension-stack obligations were voided because a
    /// later `add_clause` reintroduced them: their retired clauses have been
    /// resurrected as live originals, so [`Solver::save_model`]'s backward
    /// walk must no longer toggle their witnesses (a toggle could now
    /// falsify one of the reintroduced live clauses – the walk's repair
    /// direction was chosen against the *retired* obligation set only).
    pub(super) ext_rementioned: FxHashSet<Var>,
    /// One-shot latch: once equivalent-literal substitution has rewritten the
    /// clause database we must not run it again (a second pass would operate on
    /// already-substituted clauses and, for incremental callers, on top of
    /// assumptions/blocking clauses expressed in the original variable space).
    pub(super) did_equiv_subst: bool,
    /// Whether `equiv_substitution` has been identity-initialized (one-time;
    /// subsequent substitution rounds compose onto it).
    pub(super) equiv_subst_inited: bool,
    /// Model-reconstruction map for equivalent-literal substitution
    /// (`equiv.rs`): `equiv_substitution[v]` is the representative literal
    /// whose value variable `v` should inherit in the model. For a variable
    /// that was *not* eliminated this is `Lit::pos(v)` (identity). For an
    /// eliminated variable it is a literal of a different variable.
    pub(super) equiv_substitution: Vec<Lit>,
    /// Model-reconstruction data for BVE-eliminated variables. Indexed by
    /// variable; `bve_def[v]` holds the non-`v` literals of every clause that
    /// contained `v` *positively* at elimination time. **Marker only since
    /// the 2026-09-13 extension-stack port** (`var_eliminated`, the VMTF
    /// branching skip): the actual model reconstruction walks
    /// [`Solver::ext_stack`], because the recorded positive side is
    /// *incomplete* as an obligation set – clauses of `v` retired earlier by
    /// other variables' eliminations, or strengthened away mid-scan, never
    /// enter it, and a side-rule over a partial obligation set reconstructs
    /// values that falsify retired clauses (the summle_X4053 false-model
    /// class: 63 falsified original clauses, root-caused 2026-09-13).
    pub(super) bve_def: Vec<Vec<SmallVec<[Lit; 4]>>>,
    /// Elimination order of BVE-eliminated variables (kept for diagnostics;
    /// reconstruction itself is order-driven through [`Solver::ext_stack`]).
    pub(super) bve_order: Vec<Var>,
    /// Extension stack (cadical `External::extension`, Sörensson/IJCAR'12):
    /// flat sequence of entries `[witness, clause literals..., SENTINEL]`
    /// pushed for **every clause retired at a variable's elimination**, in
    /// retirement order, with the witness being the pivot literal the clause
    /// contains (±pivot per side). `save_model` walks it backward and
    /// **toggles** the witness of any entry falsified under the current
    /// partial model – a demand-driven repair that needs no per-variable
    /// side bookkeeping and stays correct when obligations cross variables
    /// (clause of `x` retired by `y`'s elimination, empty-side eliminations,
    /// mid-scan strengthenings).
    pub(super) ext_stack: Vec<u32>,
    /// Inprocessing-elimination state (cadical `elim.cpp` port, see
    /// `solver/eliminate.rs`). `elim_mark[i]`: variable `i` occurred in a
    /// removed or shrunken original clause since the last elimination phase
    /// and is scheduled as a candidate (cadical `flags.elim`).
    pub(super) elim_mark: Vec<bool>,
    /// Number of set bits in `elim_mark` (cadical `stats.mark.elim`).
    pub(super) elim_mark_count: usize,
    /// Conflict threshold for the next elimination phase (cadical `lim.elim`).
    pub(super) lim_elim: u64,
    /// Set when the elimination bound saturated and a phase completed with
    /// nothing eliminated: stop scheduling phases.
    pub(super) elim_finished: bool,
    /// Originals live when the pre-search ELS fold (`NIXIE_ELS_PRESEARCH`)
    /// started – the denominator of the fold-collapse ratio.  0 when the
    /// arm never ran.
    pub(super) fold_orig_at_entry: usize,
    /// Originals retired by the pre-search ELS fixpoint (fold plus its
    /// subsumption) – the numerator of the fold-collapse ratio that gates
    /// the BVE-after-fold skip policy (`NIXIE_FOLD_BVE_SKIP`, see
    /// `try_scheduled_elimination`).
    pub(super) fold_retired: usize,
    /// Variables eliminated by the inprocessing eliminator (`eliminate.rs`).
    /// Distinct from `bve_def` non-emptiness: a variable can be eliminated
    /// with an empty positive-side snapshot (all its positive clauses were
    /// retired as satisfied before elimination), and it must still count as
    /// eliminated for decision/propagation purposes.
    pub(super) elim_var_flag: Vec<bool>,
}

/// Assertion scopes' and attached theories' bookkeeping.
#[derive(Debug)]
pub(crate) struct Incremental {
    /// Permanent units and their proof originals, replayed after assertion pop.
    pub(super) root_units: Vec<(Lit, i64)>,
    /// Set once `push()` is called.  Retracted clauses stay live in the database
    /// after `pop()` (watch lists are cleaned lazily), so the fully-falsified
    /// scan in `trail_falsifies_live_clause` cannot distinguish a genuinely
    /// broken trail from ordinary incremental bookkeeping; the check is disabled
    /// for the rest of this solver's life once incremental mode is entered.
    pub(super) ever_pushed: bool,
    /// Bulk-load deferral latch (see [`Solver::begin_deferred_big`]):
    /// while set, `attach_watchers` suppresses BIG edge insertion for
    /// binaries (phantom tick counts still bump – they are re-derived by
    /// the flush's rebuild anyway) and the caller MUST end the bulk load
    /// with [`Solver::finish_deferred_big`], which materializes the whole
    /// graph in one exact-size CSR build. The DIMACS parser wraps its
    /// clause loop in this pair.
    pub(super) deferred_big_attach: bool,
    /// Long-watch bulk-load deferral latch (commit-B's slice 6): while set,
    /// `attach_watchers` registers nothing for 3+-literal clauses –
    /// [`Solver::finish_deferred_watches`] materializes every watcher in one
    /// counting-sort CSR build from the arena (`add_clause` stores its
    /// selected pair at `lits[0..2]`, so the rebuild re-derives exactly the
    /// pairs the incremental attaches would have registered).  Only ever set
    /// in commit-B mode (`NIXIE_CSR_B=1`), where incremental attach means a
    /// per-literal overflow allocation storm on 9M-variable loads; the
    /// `Vec` world keeps its incremental attach (bit-identical default).
    pub(super) deferred_watch_attach: bool,

    /// In-search XOR propagation state (`solver/xor.rs`; `NIXIE_XORSEARCH`).
    /// `None` on the default path – one `is_some` check per hooked call.
    pub(super) xor_search: Option<Box<self::xor::XorSearch>>,
    /// A real (non no-op) theory callback is attached to the running search.
    /// Set for the duration of [`Solver::solve_with_theory`] when the
    /// callback reports [`TheoryCallback::is_real_theory`]; gates the
    /// pure-literal pass of [`Solver::inprocess`] (see the trait method's
    /// soundness note).
    pub(super) real_theory_attached: bool,
    /// True while a `solve_with_assumptions` call is in flight: destructive
    /// inprocessing (elimination) must not fold variables out of the search
    /// then (cadical freezes assumed variables instead).
    pub(super) assumptions_active: bool,
    /// Lazy explanations for theory-propagated assignments: for each variable
    /// assigned via [`Solver::assign_theory_propagation`], the antecedent
    /// literal tail a materialized reason clause would have carried (every
    /// literal FALSE on the trail at assignment time). Consulted by conflict
    /// analysis and clause minimization to resolve *through* a theory
    /// propagation without materializing its explanation as a clause – z3's
    /// `th_propagate`/`explain` design. Only populated while
    /// [`Solver::theory_lazy_reasons_enabled`] (a proof run materializes
    /// reason clauses instead, because the proof needs them in the database).
    ///
    /// Entries are written immediately before the trail assignment and are
    /// therefore exactly as current as the assignment they justify; an entry
    /// whose variable has been unassigned is dead (nothing consults it, since
    /// `Reason::Theory` is only observable while assigned) and is simply
    /// overwritten by the next theory propagation of that variable. Bounded by
    /// the variable count.
    pub(super) theory_prop_reasons: FxHashMap<Var, SmallVec<[Lit; 8]>>,
    /// Materialized theory-reason clauses so far this solve.  Drives the
    /// one-way lazy switch ([`Solver::theory_lazy_reasons_enabled`]).
    pub(super) theory_reason_clauses: u64,
}
