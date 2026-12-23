//! `Solver`: the config half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

/// Polls between two calls of the poll hook ([`Solver::set_poll`]): the
/// deadline's throttle, so a clock read and a hook never crowd the loop.
const SEARCH_POLL_PERIOD: u16 = 255;

impl Solver {
    /// Attach a cooperative interrupt flag.
    ///
    /// While solving, the CDCL loop periodically checks this flag; if another
    /// thread sets it to `true`, the current `solve*` call abandons the search
    /// and returns [`SolverResult::Unknown`]. Combined with
    /// [`Solver::set_max_conflicts`], this lets callers bound solving by both
    /// wall-clock time (via an external timer that sets the flag) and work.
    pub fn set_interrupt(&mut self, flag: Arc<AtomicBool>) {
        self.control.interrupt = Some(flag);
        self.control.own_flag = None;
    }

    /// Detach the interrupt flag: the search reads none until one is
    /// attached again. A poll hook keeps a flag of the engine's own to be
    /// read under ([`Solver::set_poll`]).
    pub fn clear_interrupt(&mut self) {
        self.control.interrupt = None;
        self.control.own_flag = None;
        if self.control.poll.is_some() {
            self.attach_own_flag();
        }
    }

    /// Attach a poll hook (`None` detaches it).
    ///
    /// While the CDCL loop runs it calls the hook with its counters and
    /// decision level – on the very first poll, then at most once per 256
    /// polls, the throttle the deadline uses, so a hook that does real work
    /// costs the search nothing measurable. A hook that returns `true` ends
    /// the search with [`SolverResult::Unknown`], as a raised interrupt flag
    /// does, and a hook may block: a caller that waits inside it holds the
    /// search still until it returns.
    ///
    /// The loop is the only caller. The pre-search passes are not polled:
    /// a hook asked to wait before the search starts does so at the loop's
    /// first poll, and one asked while a pass is running at its next.
    ///
    /// The loop reads the hook where it reads an interrupt flag, so a search
    /// with neither spends nothing on either. A hook attached with no flag of
    /// the caller's therefore gets one of the engine's own, which nothing
    /// raises.
    pub fn set_poll(&mut self, poll: Option<SearchPoll>) {
        let had_own_flag = self.reading_own_flag();
        self.control.poll = poll;
        self.control.poll_countdown = 0;
        if self.control.poll.is_some() {
            if self.control.interrupt.is_none() {
                self.attach_own_flag();
            }
        } else if had_own_flag {
            // Detached, and the flag was only ever there to be read under the
            // hook: the search goes back to reading neither.
            self.control.interrupt = None;
            self.control.own_flag = None;
        }
    }

    /// Call the poll hook if this poll is one it is called on.
    ///
    /// Out of line on purpose: it is reached from the CDCL loop's one call
    /// of [`Solver::should_stop_search`], and keeping its body – a
    /// [`SearchProgress`] built and a call made through the hook – out of
    /// that inlined function leaves the check the loop runs on every
    /// iteration as it was without a hook. Called at most once per 256
    /// polls, the call itself costs nothing worth inlining away.
    #[inline(never)]
    fn poll_due(&mut self) -> bool {
        if self.control.poll_countdown != 0 {
            self.control.poll_countdown -= 1;
            return false;
        }
        self.control.poll_countdown = SEARCH_POLL_PERIOD;
        let Some(poll) = self.control.poll.as_ref() else {
            return false;
        };
        let progress = SearchProgress {
            stats: &self.stats,
            decision_level: self.trail.decision_level(),
        };
        poll.call(&progress)
    }

    /// Put one of the engine's own flags under a poll hook: the loop reads
    /// the hook where it reads a flag, and the caller attached none.
    fn attach_own_flag(&mut self) {
        let flag = Arc::new(AtomicBool::new(false));
        self.control.own_flag = Some(Arc::clone(&flag));
        self.control.interrupt = Some(flag);
    }

    /// Whether the flag the search reads is one of the engine's own.
    fn reading_own_flag(&self) -> bool {
        self.control
            .own_flag
            .as_ref()
            .zip(self.control.interrupt.as_ref())
            .is_some_and(|(own, flag)| Arc::ptr_eq(own, flag))
    }

    /// Set the conflict budget (`None` clears it). When set, the CDCL search
    /// loop returns [`SolverResult::Unknown`] once the budget is reached.
    pub fn set_max_conflicts(&mut self, max_conflicts: Option<u64>) {
        self.control.max_conflicts = max_conflicts;
    }

    /// The analyze-time OTFS arm (`NIXIE_OTFS`), set on this solver: the
    /// switch is a field of the configuration ([`SatKnobs::otfs`]), so
    /// paired on/off runs inside one process are two solvers.
    #[doc(hidden)]
    pub fn set_otfs(&mut self, on: bool) {
        self.config.knobs.otfs = on;
    }

    /// The AND-gate elimination arm (`NIXIE_AND_GATES`), set on this solver.
    #[doc(hidden)]
    #[cfg(test)]
    pub(crate) fn set_and_gates(&mut self, on: bool) {
        self.config.knobs.and_gates = on;
    }

    /// The eager-subsumption arm (`NIXIE_EAGER_SUB`), set on this solver.
    #[doc(hidden)]
    #[cfg(test)]
    pub(crate) fn set_eager_sub(&mut self, on: bool) {
        self.config.knobs.eager_sub = on;
    }

    /// Set the decision budget (`None` clears it). When set, the CDCL search
    /// loop returns [`SolverResult::Unknown`] once the budget is reached.
    ///
    /// Same cumulative-counter caveat as [`Solver::set_max_conflicts`]: the
    /// budget is compared against [`SolverStats::decisions`].
    pub fn set_max_decisions(&mut self, max_decisions: Option<u64>) {
        self.control.max_decisions = max_decisions;
    }

    /// Set a wall-clock deadline for the search (`None` clears it).
    ///
    /// Polled from `should_stop_search`, at most once per
    /// 256 polls so the hot loop does not read the clock
    /// on every iteration; the throttle is reset here so a freshly-set deadline
    /// is checked on the very first poll. When the deadline has passed, the
    /// search returns [`SolverResult::Unknown`].
    ///
    /// Deliberately **not** `cfg`-gated on `std`: `nixie_time::Instant` exists on
    /// every target. Where no clock exists (`wasm32-unknown-unknown`, or a
    /// `--no-default-features` build) the clock is frozen at t = 0, so the
    /// deadline never fires and this is a documented no-op – such callers
    /// should bound the search with [`Solver::set_max_conflicts`] /
    /// [`Solver::set_max_decisions`] instead. See the `nixie_time` crate docs.
    pub fn set_deadline(&mut self, deadline: Option<nixie_time::Instant>) {
        self.control.deadline = deadline;
        self.control.deadline_poll_countdown = 0;
    }

    /// The absolute decision ceiling of the active query, if bounded.
    #[must_use]
    pub fn max_decisions(&self) -> Option<u64> {
        self.control.max_decisions
    }

    /// The current conflict budget ([`Self::set_max_conflicts`]); `None`
    /// means unlimited.  Portfolio drivers use it to compose per-arm caps
    /// with a caller-supplied global budget.
    #[must_use]
    pub fn max_conflicts(&self) -> Option<u64> {
        self.control.max_conflicts
    }

    /// Update the search-schedule fields on a **live** solver (the portfolio
    /// driver's diversity levers).
    ///
    /// `restart_strategy`, `enable_inprocessing` and `inprocessing_interval`
    /// are read live by the restart and inprocessing schedules
    /// (`Solver::restart`, `Solver::handle_clause_deletion_and_restart`) –
    /// not baked at construction – so re-setting them between solves changes
    /// the next solve's search behaviour. This closes the gap where a caller
    /// replacing a configuration through a higher layer (SMT
    /// `set_solver_config`, portfolio strategies) got these fields stored
    /// but never consumed, because this engine had already been built.
    ///
    /// Construction-time state is deliberately untouched: chronological-
    /// backtracking thresholds, the initial stabilization schedule and the
    /// eliminator's limits are seeded into helper structures by
    /// [`Solver::with_config`], and re-setting those mid-flight would desync
    /// their bookkeeping.
    pub fn update_search_config(
        &mut self,
        restart_strategy: RestartStrategy,
        enable_inprocessing: bool,
        inprocessing_interval: u64,
    ) {
        self.config.restart_strategy = restart_strategy;
        self.config.enable_inprocessing = enable_inprocessing;
        self.config.inprocessing_interval = inprocessing_interval;
    }

    /// Read-only view of the live solver configuration.
    #[must_use]
    pub fn config(&self) -> &SolverConfig {
        &self.config
    }

    /// Set the preferred (default) decision phase for a variable.
    ///
    /// Used by theory-combination axiomatization (the z3-style "triangle"
    /// axioms `(t1=t2) ⟺ (t1≤t2 ∧ t1≥t2)`): biasing the equality atom toward
    /// `true` (`try_true_first`) makes CDCL prefer merging shared terms, so the
    /// arithmetic solver's consistency check (`check`) – not fragile reason
    /// extraction – drives theory combination.
    pub fn set_preferred_phase(&mut self, var: Var, phase: bool) {
        let idx = var.index();
        if idx < self.phases.phase.len() {
            self.phases.phase[idx] = phase;
        }
        if idx < self.phases.best_phase.len() {
            self.phases.best_phase[idx] = phase;
        }
        if idx < self.phases.target_phase.len() {
            self.phases.target_phase[idx] = phase;
        }
    }

    /// Batch-bump a set of variables in every active branching structure.
    pub fn bump_decision_hint(&mut self, vars: &[Var]) {
        if vars.is_empty() {
            return;
        }
        self.vsids.bump_batch(vars);
        if self.config.use_chb_branching {
            self.chb.bump_batch(vars);
        }
        if self.config.use_vmtf {
            for &v in vars {
                self.vmtf.bump(v, |v| self.trail.is_assigned(v));
            }
        }
    }

    /// Set a theory-derived deterministic decision phase for `var`.
    ///
    /// This is stronger than [`Self::set_preferred_phase`] only as a search
    /// heuristic: random polarity and global rephasing do not replace it.
    /// It does not assign the variable or constrain the Boolean problem.
    pub fn set_deterministic_phase(&mut self, var: Var, phase: bool) {
        if let Some(slot) = self.phases.deterministic_phase.get_mut(var.index()) {
            *slot = Some(phase);
        }
        self.set_preferred_phase(var, phase);
    }

    /// Choose a decision polarity, honoring a coherent theory posture before
    /// the generic randomized phase-saving heuristic.
    /// cadical `decide_phase (idx, target)`: forced (theory-deterministic)
    /// phase first, then the target phase while it is active (stable mode
    /// under the default `target = 1`, always under `target = 2`), then the
    /// saved phase.  The random-polarity perturbation is an Nixie extension
    /// applied on top of the cadical source polarity, exactly where it used
    /// to apply to the saved phase alone.
    pub(crate) fn decision_polarity(&mut self, var: Var) -> bool {
        if let Some(phase) = self
            .phases
            .deterministic_phase
            .get(var.index())
            .copied()
            .flatten()
        {
            return phase;
        }
        if self.config.sat_caching != 0
            && self.phases.sat_caching_sat_phase
            && let Some(&phase) = self.phases.sat_caching_phase.get(var.index())
        {
            return if self.config.sat_caching == 2 {
                !phase
            } else {
                phase
            };
        }
        let source = if self.target_phase_active() {
            self.phases.target_phase.get(var.index()).copied()
        } else {
            None
        };
        let rand_p = if self.restarts.stable {
            self.config
                .random_polarity_prob_stable
                .unwrap_or(self.config.random_polarity_prob)
        } else {
            self.config.random_polarity_prob
        };
        if self.rand_bool(rand_p) {
            self.rand_bool(0.5)
        } else {
            source
                .or_else(|| self.phases.phase.get(var.index()).copied())
                .unwrap_or(false)
        }
    }

    /// cadical `const bool target = (opts.target > 1 || (stable && opts.target))`.
    pub(crate) fn target_phase_active(&self) -> bool {
        self.config.target > 1 || (self.restarts.stable && self.config.target == 1)
    }

    /// Raise VSIDS activity so `var` is decided early.
    ///
    /// Used after finite-domain case-splits on table indices: once those
    /// equalities are fixed, lookup tables unit-propagate and the remaining
    /// arithmetic is nearly determined.
    pub fn bump_var_activity(&mut self, var: Var, times: u32) {
        if !self.vsids.contains(var) {
            self.vsids.insert(var);
        }
        for _ in 0..times {
            self.vsids.bump(var);
        }
    }

    /// Variables to decide before VSIDS (highest priority first).
    ///
    /// Finite-domain table-index equalities: O(|priority|) per decision instead
    /// of scanning all unassigned vars via external branching.
    pub fn set_domain_priority(&mut self, vars: Vec<Var>) {
        self.phases.domain_priority = vars;
    }

    /// Returns `true` when the search must stop early: the conflict budget has
    /// been reached, a caller deadline expired, an interrupt was raised, or
    /// the poll hook asked for it.
    #[inline]
    pub(crate) fn should_stop_search(&mut self) -> bool {
        if let Some(max) = self.control.max_conflicts
            && self.stats.conflicts >= max
        {
            return true;
        }
        if let Some(max) = self.control.max_decisions
            && self.stats.decisions >= max
        {
            return true;
        }
        if let Some(flag) = self.control.interrupt.as_deref() {
            if flag.load(Ordering::Relaxed) {
                return true;
            }
            // The hook is read under the flag's branch, and only there: a
            // search with no flag and no hook never looks for either.
            if self.control.poll.is_some() && self.poll_due() {
                return true;
            }
        }
        if let Some(deadline) = self.control.deadline {
            if self.control.deadline_poll_countdown == 0 {
                self.control.deadline_poll_countdown = 255;
                if nixie_time::Instant::now() >= deadline {
                    return true;
                }
            } else {
                self.control.deadline_poll_countdown -= 1;
            }
        }
        false
    }

    /// Create a new variable
    pub fn new_var(&mut self) -> Var {
        assert!(
            self.num_vars <= Var::MAX_INDEX as usize,
            "SAT variable limit exceeded"
        );
        let var = Var::new(self.num_vars as u32);
        self.num_vars += 1;
        self.trail.resize(self.num_vars);
        self.watches.resize(self.num_vars);
        self.binary_graph.resize(self.num_vars);
        self.vsids.insert(var);
        self.chb.insert(var);
        self.vmtf.resize(self.num_vars);
        self.lrb.resize(self.num_vars);
        self.grow_var_tables();
        var
    }

    /// Slack-grow the Solver-owned per-var/per-literal state tables to
    /// cover `num_vars` (the [`WatchLists::resize`] rationale, applied to
    /// the rest of `new_var`'s tables): every reader of these arrays is
    /// either bounds-guarded (absent slot reads as the default) or
    /// indexes a semantically-existing var, and `len >= num_vars` holds
    /// at every point, so views taken anywhere stay in bounds.  The
    /// per-var call is then usually one bounds check per table; the
    /// zero-writes arrive as rare sequential bursts instead of ~15
    /// scattered single elements per created var (addendum 32's
    /// `new_var` cache-miss storm).
    pub(crate) fn grow_var_tables(&mut self) {
        const VAR_TABLE_SLACK: usize = 64;
        let n = self.num_vars + VAR_TABLE_SLACK;
        if self.analysis.seen.len() < n {
            self.analysis.seen.resize(n, false);
        }
        if self.model.len() < n {
            self.model.resize(n, LBool::Undef);
        }
        if self.phases.phase.len() < n {
            self.phases.phase.resize(n, false); // Default phase: negative
        }
        if self.phases.deterministic_phase.len() < n {
            self.phases.deterministic_phase.resize(n, None);
        }
        if self.phases.best_phase.len() < n {
            self.phases.best_phase.resize(n, false);
        }
        if self.phases.target_phase.len() < n {
            self.phases.target_phase.resize(n, false);
        }
        if self.phases.sat_caching_phase.len() < n {
            self.phases.sat_caching_phase.resize(n, false);
        }
        // Enough for decision levels (bounded by num_vars).
        if self.analysis.level_marks.len() < n {
            self.analysis.level_marks.resize(n, 0);
        }
        // Per-decision-level `seen` statistics (cadical `Level::seen`).
        if self.analysis.seen_level_count.len() < n {
            self.analysis.seen_level_count.resize(n, 0);
            self.analysis.seen_level_trail.resize(n, u32::MAX);
        }
        // `lrat_flags`: KEEP/POISON/REMOVABLE minimization flags (see
        // `conflict.rs`), used by BOTH minimizers – with the table empty
        // the plain minimizer degenerates to keeping every literal.
        // `unit_clauses_idx` only while an LRAT tracer is connected.
        // Both per-LITERAL (x2).
        if self.lrat && self.lrat_ids.unit_clauses_idx.len() < 2 * n {
            self.lrat_ids.unit_clauses_idx.resize(2 * n, 0);
        }
        if self.lrat_ids.lrat_flags.len() < 2 * n {
            self.lrat_ids.lrat_flags.resize(2 * n, 0);
        }
        // Elimination state (candidates marked lazily; pre-search marks
        // everything).
        if self.recon.elim_mark.len() < n {
            self.recon.elim_mark.resize(n, false);
        }
        if self.recon.elim_var_flag.len() < n {
            self.recon.elim_var_flag.resize(n, false);
        }
        if self.inproc.probe_propfixed.len() < 2 * n {
            self.inproc.probe_propfixed.resize(2 * n, -1);
        }
    }

    /// Export the current SAT problem (every live clause plus every level-0
    /// trail literal as a unit clause) in DIMACS int-literal encoding
    /// (1-based, sign = polarity), together with the variable count. Used to
    /// hand the problem to an external SAT backend.
    pub fn export_problem_dimacs(&self) -> (usize, Vec<Vec<i32>>) {
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        // Level-0 trail literals are the unconditional assertions; an external
        // solver needs them as unit clauses.
        for lit in self.trail.assignments() {
            if self.trail.level(lit.var()) == 0 {
                clauses.push(vec![lit.to_dimacs()]);
            }
        }
        for id in self.clauses.iter_ids() {
            let Some(c) = self.clauses.get(id) else {
                continue;
            };
            if c.deleted {
                continue;
            }
            clauses.push(c.lits.iter().map(|l| l.to_dimacs()).collect());
        }
        (self.num_vars, clauses)
    }

    /// Create `n` new variables in one call (bulk `new_var`).
    ///
    /// Same final state as `n` sequential [`Self::new_var`] calls – every
    /// per-variable/per-literal table is grown once to the final size with
    /// the same fill values, then the two heap structures (`vsids`, `chb`)
    /// get the same per-var insertions in the same order (all-equal
    /// activities make each insertion O(1), so the loop is cheap) – but
    /// without the per-call `resize` traffic.  Sequential growth of ~25
    /// tables one variable at a time measured 18.6 s of wall on a
    /// 9.4M-variable DIMACS header (2 µs/var: amortized-doubling reallocs
    /// and their page-fault storms dominate huge-formula load); the bulk
    /// form is one resize per table.  Trajectories are bit-identical: no
    /// value any pass can observe differs (the tables' contents are the
    /// fills `new_var` itself writes, and the heap insertion order is
    /// unchanged).
    pub fn new_vars_bulk(&mut self, n: usize) {
        if n == 0 {
            return;
        }
        let old = self.num_vars;
        assert!(
            n <= (Var::MAX_INDEX as usize + 1).saturating_sub(old),
            "SAT variable limit exceeded"
        );
        let target = old + n;
        self.num_vars = target;
        self.trail.resize(target);
        self.watches.resize(target);
        self.binary_graph.resize(target);
        self.vmtf.resize(target);
        self.lrb.resize(target);
        // num_vars was already set to `target` above, so this covers the
        // whole batch in one slack step.
        self.grow_var_tables();
        for i in old..target {
            let var = Var::new(i as u32);
            self.vsids.insert(var);
            self.chb.insert(var);
        }
    }

    /// Ensure we have at least n variables
    pub fn ensure_vars(&mut self, n: usize) {
        while self.num_vars < n {
            self.new_var();
        }
    }

    /// Study knob (doc-hidden measurement API): arm or disarm the
    /// equivalence-substitution pass after construction – the ELS-gate
    /// study decides its per-instance gate after parse
    /// (`agent/memory/studies/2026-09-06-els-gate-density-study.md`). Not a public
    /// configuration surface.
    #[doc(hidden)]
    pub fn set_enable_equiv_substitution(&mut self, on: bool) {
        self.config.enable_equiv_substitution = on;
    }

    /// Force pure-VSIDS branching with no stable/focused schedule (legacy
    /// posture used by the difference-logic routing; see
    /// `route_branching_from_features`).
    pub fn set_branching_vsids(&mut self) {
        self.config.use_vmtf = false;
        self.config.use_lrb_branching = false;
        self.config.use_chb_branching = false;
        self.config.enable_stabilize = false;
    }

    /// Set the PRNG seed for the decision/polarity/rephase random stream.
    ///
    /// Resets `rng_state` to the new seed so it takes effect immediately
    /// (not just after the next `reset()`); `reset()` then keeps
    /// restoring *this* seed, so per-seed trajectories stay reproducible
    /// across repeated solves.  This is the knob the benchmarking
    /// discipline (agent/memory/guides/benchmarking.md §power) needs for seed
    /// replication: without it, every CLI measurement is a single
    /// trajectory sample.  The seed a solver starts with is its
    /// configuration's ([`crate::SatKnobs::rng_seed`], the `NIXIE_SAT_SEED` row,
    /// applied by [`Solver::with_config`]); this sets it afterwards, on a
    /// solver already built.
    pub fn set_rng_seed(&mut self, seed: u64) {
        self.phases.rng_seed = seed;
        self.phases.rng_state = seed;
    }
}

#[cfg(test)]
mod tests;
