//! The core-guided MaxSAT engine behind `nixie --maxsat`: OLL with the RC2
//! refinements (issue #175).
//!
//! One incremental SAT solver holds the hard clauses and, for every soft
//! clause, a *selector*: an assumption literal whose falsity means "this
//! soft clause may be violated". The engine solves under the selectors;
//! an unsatisfiable answer comes with a core (a set of selectors that cannot
//! all hold), and each core
//!
//! * raises the lower bound by the core's smallest weight `m`,
//! * takes `m` off every member's weight (weight splitting), and
//! * adds a totalizer over the members' violations, whose output
//!   "at least 2 of them are violated" becomes a new selector of weight `m`
//!   (and, when that selector is itself in a later core, "at least 3", …).
//!
//! The reformulation is exact – for every assignment `x` of the instance's
//! variables, with the totalizer outputs set to the true counts, the
//! original cost of `x` is `lower_bound + Σ weight(s)·[s is violated]` – so
//! a model that satisfies every selector of positive weight has cost equal
//! to the lower bound and is optimal (Morgado, Dodaro & Marques-Silva,
//! "Core-guided MaxSAT with soft cardinality constraints", CP 2014;
//! Ignatiev, Morgado & Marques-Silva, "RC2: an efficient MaxSAT solver",
//! JSAT 11, 2019; z3 `opt/maxcore.cpp` `max_resolve_rc2`).
//!
//! The RC2 refinements, each behind its own switch ([`Rc2Options`] and the
//! two [`super::MaxSatConfig`] flags):
//!
//! * **stratification** – assume only the selectors whose weight is in the
//!   current band, descending a band each time the band is satisfiable;
//! * **hardening** – a selector whose weight exceeds `upper − lower` holds in
//!   every optimal solution and becomes a unit clause;
//! * **core trimming** – re-solve under the core until it stops shrinking;
//! * **core minimization** – deletion-based, each probe under a conflict
//!   budget, lightest member first;
//! * **core exhaustion** – after a core of `k` members, raise its new
//!   bound while "at most `b` violated" is refuted on its own;
//! * **an initial model** – the hard clauses solved alone, under a conflict
//!   budget, before the first core: the first upper bound.
//!
//! Every call goes through `solve_with_assumptions`, which never runs the
//! SAT core's destructive inprocessing, so a variable the engine mentions
//! after a call (a totalizer over earlier selectors, a hardened selector) is
//! never one that elimination removed.
//!
//! Weights are scaled to integers by the least common multiple of their
//! denominators and held as `u128`; an instance whose scaled weights do not
//! fit (or whose total overflows) is handed back to the caller.

use nixie_sat::{LBool, Lit, Solver as SatSolver, SolverResult, Var};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::totalizer::Totalizer;

/// The RC2 engine's switches (stratification and core minimization are
/// [`super::MaxSatConfig::stratified`] and
/// [`super::MaxSatConfig::core_minimization`]). Every one defaults to on;
/// each is a separate refinement of the plain OLL loop and can be measured
/// on its own.
#[derive(Debug, Clone)]
pub struct Rc2Options {
    /// Turn a selector heavier than `upper − lower` into a unit clause.
    pub harden: bool,
    /// Re-solve under a core up to this many times while it shrinks.
    pub trim: u32,
    /// Conflict budget of one minimization probe.
    pub minimize_budget: u64,
    /// Raise a fresh totalizer's bound while it is refuted on its own.
    pub exhaust: bool,
    /// Conflict budget of one exhaustion probe.
    pub exhaust_budget: u64,
    /// Conflict budget of one solve of the hard clauses alone before the
    /// core loop (0: none). Its model is the first upper bound: an early
    /// `sat <cost>` answer and the gap hardening needs.
    pub initial_model_budget: u64,
    /// Re-check every core with a fresh solver (it must be unsatisfiable
    /// with every clause added so far). For tests and benchmark audits.
    pub verify_cores: bool,
}

impl Default for Rc2Options {
    fn default() -> Self {
        Self {
            harden: true,
            trim: 5,
            minimize_budget: 1000,
            exhaust: true,
            exhaust_budget: 1000,
            initial_model_budget: 10_000,
            verify_cores: false,
        }
    }
}

/// What the engine proved.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum OllOutcome {
    /// `best` has cost equal to the lower bound.
    Optimal,
    /// The budget ended with a model (`best`) but without the proof.
    Satisfiable,
    /// The hard clauses are unsatisfiable.
    Unsatisfiable,
    /// The budget ended before any model.
    Unknown,
}

/// The engine's counters, folded into [`super::MaxSatStats`] by the caller.
#[derive(Debug, Clone, Default)]
pub(super) struct OllStats {
    pub sat_calls: u32,
    pub cores: u32,
    pub total_core_size: u32,
    pub cores_minimized: u32,
    pub core_lits_removed: u32,
    pub selectors: u32,
    pub totalizers: u32,
    pub hardened: u32,
    pub exhausted: u32,
    pub conflicts: u64,
}

/// A selector: an assumption literal and what violating it means.
#[derive(Debug, Clone, Copy)]
enum SelKind {
    /// Violating it violates soft input clause(s).
    Soft,
    /// `¬out_{bound+1}` of totalizer `tot`: violating it means more than
    /// `bound` of that totalizer's inputs are violated.
    Sum { tot: usize, bound: usize },
}

#[derive(Debug, Clone, Copy)]
struct Selector {
    lit: Lit,
    weight: u128,
    kind: SelKind,
    /// Asserted as a unit clause: never assumed again.
    hard: bool,
}

/// One soft input clause, scaled: kept to price models in the instance's
/// own terms.
#[derive(Debug, Clone)]
pub(super) struct ScaledSoft {
    pub lits: SmallVec<[Lit; 4]>,
    pub weight: u128,
}

/// The engine's answer.
#[derive(Debug, Clone)]
pub(super) struct OllAnswer {
    pub outcome: OllOutcome,
    /// Proven lower bound (scaled).
    pub lower: u128,
    /// Best model found and its cost (scaled).
    pub best: Option<(u128, Vec<LBool>)>,
    pub stats: OllStats,
}

/// The switches the engine runs with.
#[derive(Debug, Clone)]
pub(super) struct OllRun {
    pub opts: Rc2Options,
    pub stratify: bool,
    pub minimize: bool,
    pub max_iterations: u32,
    pub sat_seed: Option<u64>,
    pub deadline: Option<nixie_time::Instant>,
    pub interrupt: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}

pub(super) struct OllEngine<'a> {
    sat: SatSolver,
    opts: &'a Rc2Options,
    stratify: bool,
    minimize: bool,
    max_iterations: u32,
    deadline: Option<nixie_time::Instant>,
    interrupt: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    hard: &'a [SmallVec<[Lit; 4]>],
    softs: &'a [ScaledSoft],
    next_var: u32,
    selectors: Vec<Selector>,
    slot_of: FxHashMap<Lit, usize>,
    totalizers: Vec<Totalizer>,
    /// Cost no model can avoid: empty soft clauses.
    constant: u128,
    lower: u128,
    best: Option<(u128, Vec<LBool>)>,
    stats: OllStats,
    /// Every clause given to `sat`, when cores are re-checked.
    log: Option<Vec<Vec<Lit>>>,
}

impl<'a> OllEngine<'a> {
    pub(super) fn new(
        hard: &'a [SmallVec<[Lit; 4]>],
        softs: &'a [ScaledSoft],
        run: &'a OllRun,
    ) -> Self {
        let mut sat = SatSolver::new();
        if let Some(seed) = run.sat_seed {
            sat.set_rng_seed(seed);
        }
        sat.set_deadline(run.deadline);
        if let Some(flag) = &run.interrupt {
            sat.set_interrupt(std::sync::Arc::clone(flag));
        }
        let mut next_var = 0u32;
        for lit in hard
            .iter()
            .flatten()
            .chain(softs.iter().flat_map(|s| s.lits.iter()))
        {
            next_var = next_var.max(lit.var().0 + 1);
        }
        // Every instance variable gets a value in the model, including one
        // that only a skipped (tautological or zero-weight) soft clause names.
        sat.new_vars_bulk(next_var as usize);
        Self {
            sat,
            opts: &run.opts,
            stratify: run.stratify,
            minimize: run.minimize,
            max_iterations: run.max_iterations,
            deadline: run.deadline,
            interrupt: run.interrupt.clone(),
            hard,
            softs,
            next_var,
            selectors: Vec::new(),
            slot_of: FxHashMap::default(),
            totalizers: Vec::new(),
            constant: 0,
            lower: 0,
            best: None,
            stats: OllStats::default(),
            log: run.opts.verify_cores.then(Vec::new),
        }
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        if let Some(log) = &mut self.log {
            log.push(lits.to_vec());
        }
        self.sat.add_clause(lits.iter().copied());
    }

    fn fresh_var(&mut self) -> Var {
        let v = Var(self.next_var);
        self.next_var += 1;
        v
    }

    /// Register `weight` on selector `lit` (merging with an existing one).
    fn add_selector(&mut self, lit: Lit, weight: u128, kind: SelKind) {
        if let Some(&slot) = self.slot_of.get(&lit) {
            self.selectors[slot].weight += weight;
            return;
        }
        self.slot_of.insert(lit, self.selectors.len());
        self.selectors.push(Selector {
            lit,
            weight,
            kind,
            hard: false,
        });
        self.stats.selectors += 1;
    }

    fn sat_call(&mut self, assumptions: &[Lit]) -> (SolverResult, Option<Vec<Lit>>) {
        // The SAT core polls the clock once per 256 search steps, so each
        // call past the deadline would still run a while; the engine makes
        // several (probes, exhaustion, the main loop) before it returns.
        let interrupted = self
            .interrupt
            .as_ref()
            .is_some_and(|f| f.load(std::sync::atomic::Ordering::Relaxed));
        if interrupted
            || self
                .deadline
                .is_some_and(|d| nixie_time::Instant::now() >= d)
        {
            return (SolverResult::Unknown, None);
        }
        self.stats.sat_calls += 1;
        self.sat.solve_with_assumptions(assumptions)
    }

    /// A budgeted call: `None` budget is unlimited.
    fn sat_call_budget(
        &mut self,
        assumptions: &[Lit],
        budget: u64,
    ) -> (SolverResult, Option<Vec<Lit>>) {
        let start = self.sat.stats().conflicts;
        self.sat
            .set_max_conflicts(Some(start.saturating_add(budget)));
        let r = self.sat_call(assumptions);
        self.sat.set_max_conflicts(None);
        r
    }

    /// Price `model` in the instance's terms.
    fn model_cost(&self, model: &[LBool]) -> u128 {
        let holds = |lit: Lit| {
            model.get(lit.var().index()).is_some_and(|v| {
                if lit.is_pos() {
                    v.is_true()
                } else {
                    v.is_false()
                }
            })
        };
        // Empty soft clauses are among `softs` (never satisfied), so the
        // constant is counted here, not added on top.
        let mut cost = 0;
        for soft in self.softs {
            if !soft.lits.iter().any(|&l| holds(l)) {
                cost += soft.weight;
            }
        }
        cost
    }

    fn model_satisfies_hard(&self, model: &[LBool]) -> bool {
        let holds = |lit: Lit| {
            model.get(lit.var().index()).is_some_and(|v| {
                if lit.is_pos() {
                    v.is_true()
                } else {
                    v.is_false()
                }
            })
        };
        self.hard.iter().all(|c| c.iter().any(|&l| holds(l)))
    }

    /// Selectors still in the objective: positive weight, not hardened.
    fn live(&self) -> impl Iterator<Item = &Selector> + '_ {
        self.selectors.iter().filter(|s| !s.hard && s.weight > 0)
    }

    /// The threshold of the band below `current` (every live selector of
    /// weight ≥ the returned value is assumed). Bands are factor-2 wide
    /// from the heaviest weight under `current`, so an instance with
    /// thousands of distinct weights still descends in a few steps.
    fn next_threshold(&self, current: u128) -> Option<u128> {
        let below = self
            .live()
            .map(|s| s.weight)
            .filter(|&w| w < current)
            .max()?;
        if !self.stratify {
            return self.live().map(|s| s.weight).min();
        }
        self.live()
            .map(|s| s.weight)
            .filter(|&w| w <= below && w.saturating_mul(2) > below)
            .min()
    }

    fn assumptions(&self, threshold: u128) -> Vec<Lit> {
        let mut idx: Vec<usize> = (0..self.selectors.len())
            .filter(|&i| {
                let s = &self.selectors[i];
                !s.hard && s.weight > 0 && s.weight >= threshold
            })
            .collect();
        // Heaviest first (z3 `sort_assumptions`); ties by creation order.
        idx.sort_by(|&a, &b| {
            self.selectors[b]
                .weight
                .cmp(&self.selectors[a].weight)
                .then(a.cmp(&b))
        });
        idx.into_iter().map(|i| self.selectors[i].lit).collect()
    }

    /// Install the hard clauses and one selector per soft clause.
    fn encode(&mut self) {
        for clause in self.hard {
            let lits: SmallVec<[Lit; 8]> = clause.iter().copied().collect();
            self.add_clause(&lits);
        }
        for i in 0..self.softs.len() {
            let soft = &self.softs[i];
            if soft.weight == 0 {
                continue;
            }
            let tautology = soft
                .lits
                .iter()
                .any(|&l| soft.lits.iter().any(|&m| m == l.negate()));
            if tautology {
                continue;
            }
            match soft.lits.as_slice() {
                [] => self.constant += soft.weight,
                [lit] => {
                    let (lit, w) = (*lit, soft.weight);
                    self.add_selector(lit, w, SelKind::Soft);
                }
                lits => {
                    let mut clause: SmallVec<[Lit; 8]> = lits.iter().copied().collect();
                    let w = soft.weight;
                    let s = self.fresh_var();
                    clause.push(Lit::neg(s));
                    self.add_clause(&clause);
                    self.add_selector(Lit::pos(s), w, SelKind::Soft);
                }
            }
        }
        self.lower = self.constant;
    }

    /// Debug/audit: a core must be unsatisfiable with every clause so far.
    fn verify_core(&self, core: &[Lit]) {
        let Some(log) = &self.log else { return };
        let mut fresh = SatSolver::new();
        for c in log {
            fresh.add_clause(c.iter().copied());
        }
        let (r, _) = fresh.solve_with_assumptions(core);
        assert_eq!(
            r,
            SolverResult::Unsat,
            "MaxSAT core is not unsatisfiable with the clause set: {core:?}"
        );
    }

    /// Shrink `core` by re-solving under it (trim) and by deletion
    /// (minimize). Every step keeps an unsatisfiable subset.
    fn reduce_core(&mut self, mut core: Vec<Lit>) -> Result<Vec<Lit>, String> {
        let before = core.len();
        for _ in 0..self.opts.trim {
            if core.len() <= 1 {
                break;
            }
            match self.sat_call(&core) {
                (SolverResult::Unsat, Some(c)) if c.len() < core.len() => core = c,
                _ => break,
            }
        }
        if self.minimize && core.len() > 1 {
            // Lightest first: dropping a light member keeps the core's
            // minimum weight – the lower-bound step – as high as possible.
            core.sort_by_key(|l| self.selectors[self.slot_of[l]].weight);
            let mut i = 0;
            while i < core.len() && core.len() > 1 {
                let probe: Vec<Lit> = core
                    .iter()
                    .enumerate()
                    .filter(|&(j, _)| j != i)
                    .map(|(_, &l)| l)
                    .collect();
                match self.sat_call_budget(&probe, self.opts.minimize_budget) {
                    (SolverResult::Sat, _) => {
                        // A model anyway: it may lower the upper bound.
                        self.record_model();
                        i += 1;
                    }
                    (SolverResult::Unsat, Some(c)) => {
                        // The returned core is a subset of the probe; keep
                        // the probe's order.
                        let keep: rustc_hash::FxHashSet<Lit> = c.into_iter().collect();
                        core = probe.into_iter().filter(|l| keep.contains(l)).collect();
                        if core.is_empty() {
                            break;
                        }
                    }
                    _ => i += 1,
                }
            }
            self.stats.cores_minimized += 1;
        }
        self.stats.core_lits_removed += (before - core.len()) as u32;
        Ok(core)
    }

    /// Extend totalizer `tot` to "at least `k`" and return that output.
    fn totalizer_output(&mut self, tot: usize, k: usize) -> Option<Lit> {
        let t = &mut self.totalizers[tot];
        t.advance_next_var(self.next_var);
        let out = t.ensure_bound(k);
        let clauses = t.take_clauses();
        self.next_var = self.next_var.max(t.next_var());
        for c in clauses {
            self.add_clause(&c.lits);
        }
        out
    }

    /// Account for one core (already reduced).
    fn process_core(&mut self, core: &[Lit]) -> Result<(), String> {
        self.stats.cores += 1;
        self.stats.total_core_size += core.len() as u32;
        let slots: Vec<usize> = core.iter().map(|l| self.slot_of[l]).collect();
        let minw = slots
            .iter()
            .map(|&i| self.selectors[i].weight)
            .min()
            .unwrap_or(0);
        self.lower += minw;
        for &i in &slots {
            self.selectors[i].weight -= minw;
            if let SelKind::Sum { tot, bound } = self.selectors[i].kind {
                // More than `bound` violated is now paid; the next count up
                // is a new selector of the split-off weight.
                if let Some(out) = self.totalizer_output(tot, bound + 2) {
                    self.add_selector(
                        out.negate(),
                        minw,
                        SelKind::Sum {
                            tot,
                            bound: bound + 1,
                        },
                    );
                }
            }
        }
        if let [only] = core {
            // Its own refutation: the selector is false in every model.
            self.add_clause(&[only.negate()]);
            let slot = self.slot_of[only];
            self.selectors[slot].hard = true;
            return Ok(());
        }
        let violations: Vec<Lit> = core.iter().map(|l| l.negate()).collect();
        let tot = self.totalizers.len();
        self.totalizers
            .push(Totalizer::new(&violations, self.next_var));
        self.stats.totalizers += 1;
        let mut bound = 1usize;
        let Some(mut out) = self.totalizer_output(tot, 2) else {
            return Ok(());
        };
        if self.opts.exhaust {
            loop {
                let (r, _) = self.sat_call_budget(&[out.negate()], self.opts.exhaust_budget);
                if r == SolverResult::Sat {
                    self.record_model();
                }
                if r != SolverResult::Unsat {
                    break;
                }
                // "At most `bound` violated" is refuted outright.
                self.add_clause(&[out]);
                self.lower += minw;
                self.stats.exhausted += 1;
                bound += 1;
                match self.totalizer_output(tot, bound + 1) {
                    Some(o) => out = o,
                    None => return Ok(()),
                }
            }
        }
        self.add_selector(out.negate(), minw, SelKind::Sum { tot, bound });
        Ok(())
    }

    /// Keep the solver's current model if it is the cheapest so far.
    ///
    /// Priced against the soft clauses only (a probe can return a model
    /// hundreds of times on one core); the model finally reported is checked
    /// against the hard clauses once, in [`Self::run`].
    fn record_model(&mut self) {
        let model = self.sat.model();
        let cost = self.model_cost(model);
        if self.best.as_ref().is_none_or(|(c, _)| cost < *c) {
            self.best = Some((cost, model.to_vec()));
        }
    }

    /// Record a model; harden what the new gap allows.
    fn on_model(&mut self) {
        self.record_model();
        if self.opts.harden {
            let ub = self.best.as_ref().map_or(u128::MAX, |(c, _)| *c);
            let gap = ub.saturating_sub(self.lower);
            let mut units = Vec::new();
            for s in &mut self.selectors {
                if !s.hard && s.weight > gap {
                    s.hard = true;
                    units.push(s.lit);
                }
            }
            self.stats.hardened += units.len() as u32;
            for u in units {
                self.add_clause(&[u]);
            }
        }
    }

    fn answer(&self, outcome: OllOutcome) -> OllAnswer {
        let mut stats = self.stats.clone();
        stats.conflicts = self.sat.stats().conflicts;
        OllAnswer {
            outcome,
            lower: self.lower,
            best: self.best.clone(),
            stats,
        }
    }

    fn out_of_budget(&self) -> OllAnswer {
        if self.best.is_some() {
            self.answer(OllOutcome::Satisfiable)
        } else {
            self.answer(OllOutcome::Unknown)
        }
    }

    pub(super) fn run(mut self) -> Result<OllAnswer, String> {
        let answer = self.search()?;
        if let Some((_, model)) = &answer.best
            && !self.model_satisfies_hard(model)
        {
            return Err("MaxSAT: SAT model violates a hard clause".into());
        }
        Ok(answer)
    }

    fn search(&mut self) -> Result<OllAnswer, String> {
        self.encode();
        if self.opts.initial_model_budget > 0 {
            match self.sat_call_budget(&[], self.opts.initial_model_budget) {
                (SolverResult::Sat, _) => self.on_model(),
                (SolverResult::Unsat, _) => return Ok(self.answer(OllOutcome::Unsatisfiable)),
                (SolverResult::Unknown, _) => {}
            }
        }
        let mut threshold = match self.live().map(|s| s.weight).max() {
            Some(top) if self.stratify => self
                .live()
                .map(|s| s.weight)
                .filter(|&w| w.saturating_mul(2) > top)
                .min()
                .unwrap_or(top),
            Some(_) => self.live().map(|s| s.weight).min().unwrap_or(0),
            None => 0,
        };
        for _ in 0..self.max_iterations {
            if let Some((ub, _)) = &self.best
                && *ub == self.lower
            {
                return Ok(self.answer(OllOutcome::Optimal));
            }
            let assumptions = self.assumptions(threshold);
            match self.sat_call(&assumptions) {
                (SolverResult::Sat, _) => {
                    self.on_model();
                    match self.next_threshold(threshold) {
                        Some(t) => threshold = t,
                        None => {
                            // Every live selector holds: the model's cost is
                            // the lower bound.
                            // (`on_model` just recorded one, so `best` is set.)
                            let ub = self.best.as_ref().map_or(u128::MAX, |(c, _)| *c);
                            if ub != self.lower {
                                debug_assert!(
                                    false,
                                    "OLL: model cost {ub} under all selectors != lower bound {}",
                                    self.lower
                                );
                                return Ok(self.answer(OllOutcome::Satisfiable));
                            }
                            return Ok(self.answer(OllOutcome::Optimal));
                        }
                    }
                }
                (SolverResult::Unsat, Some(core)) if core.is_empty() => {
                    if self.best.is_some() {
                        return Err("MaxSAT: clause set refuted after a model was found".into());
                    }
                    return Ok(self.answer(OllOutcome::Unsatisfiable));
                }
                (SolverResult::Unsat, Some(core)) => {
                    self.verify_core(&core);
                    let core = self.reduce_core(core)?;
                    if core.is_empty() {
                        // Minimization reached the empty core: the clause
                        // set itself is refuted.
                        if self.best.is_some() {
                            return Err("MaxSAT: clause set refuted after a model was found".into());
                        }
                        return Ok(self.answer(OllOutcome::Unsatisfiable));
                    }
                    self.verify_core(&core);
                    self.process_core(&core)?;
                }
                (SolverResult::Unsat, None) => {
                    return Err("MaxSAT: unsatisfiable answer without a core".into());
                }
                (SolverResult::Unknown, _) => return Ok(self.out_of_budget()),
            }
        }
        Ok(self.out_of_budget())
    }
}

#[cfg(test)]
mod tests;
