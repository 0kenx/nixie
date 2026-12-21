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
//! The levels are introduced lazily: "at least 3" exists only once "at least
//! 2" has been in a core, and its weight grows as the level below is split.
//! So for an assignment `x` (totalizer outputs at the true counts) the live
//! selectors charge `lower_bound + Σ weight(s)·[s is violated]`, which is
//! at most the cost of `x` – the exact cost charges each sum selector
//! "at least `i`" of weight `w` for every level above it as well,
//! `w·(count − i + 1)` ([`OllEngine::linear_search`] uses that form). The
//! two agree when every selector holds: a model that satisfies every
//! selector of positive weight has cost equal to the lower bound and is
//! optimal (Morgado, Dodaro & Marques-Silva,
//! "Core-guided MaxSAT with soft cardinality constraints", CP 2014;
//! Ignatiev, Morgado & Marques-Silva, "RC2: an efficient MaxSAT solver",
//! JSAT 11, 2019; z3 `opt/maxcore.cpp` `max_resolve_rc2`).
//!
//! The RC2 refinements, each behind its own switch ([`Rc2Options`] and the
//! two [`super::MaxSatConfig`] flags):
//!
//! * **soft-clause grouping** – the soft clauses that reduce to one clause
//!   (sorted, without repeats, tautologies dropped) take one selector of
//!   their summed weight, so a repeated clause is one core member where it
//!   was one per copy;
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
//!   budget, before the first core: the first upper bound;
//! * **at-most-one detection** – before the first core, unit propagation
//!   from each soft selector finds the pairs that exclude each other; a
//!   clique of `k` such selectors is an at-most-one constraint, so `k − 1`
//!   of its members are violated in every model. The clique is paid for at
//!   once and replaced by one selector, "one member holds" (RC2's
//!   `adapt_am1`). On a maximum-clique or independent-set encoding the
//!   cores this saves are most of the search;
//! * **weight-aware core extraction** (off by default) – a core's weight is
//!   paid at once but its totalizer waits for the next satisfiable call:
//!   members whose weight reached zero leave the assumptions, so the next
//!   cores avoid them, and every waiting core is relaxed together (Berg &
//!   Järvisalo, "Weight-aware core extraction in SAT-based MaxSAT
//!   solving", CP 2017);
//! * **core-boosted linear search** (off by default) – after a conflict
//!   budget, the core phase stops and a solution-improving search takes
//!   over on the reformulated objective: the live selectors' violations,
//!   bounded below `upper − lower` by a generalized totalizer ([`gte`]);
//!   each model lowers the bound, and the first refutation proves the best
//!   model optimal (Berg, Demirović & Stuckey, "Core-boosted linear search
//!   for incomplete MaxSAT", CPAIOR 2019).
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

mod gte;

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
    /// Find at-most-one constraints among the soft selectors before the
    /// first core.
    pub am1: bool,
    /// Delay each core's totalizer to the next satisfiable call (WCE).
    pub wce: bool,
    /// Switch to linear search once the SAT core has spent this many
    /// conflicts (and a model exists); `None`: never.
    pub lsu_after: Option<u64>,
    /// The largest generalized totalizer the linear search builds; past it
    /// the core phase simply continues.
    pub lsu_max_clauses: usize,
    /// Work limit of the at-most-one detection: the total number of
    /// literals its propagations may derive. Detection stops, keeping what
    /// it found, when the next probe would exceed it.
    pub am1_budget: u64,
    /// Re-check every core with a fresh solver (it must be unsatisfiable
    /// with every clause added so far). For tests and benchmark audits.
    pub verify_cores: bool,
    /// One selector per distinct soft clause, of the summed weight, in
    /// place of one per soft clause (`OllEngine::encode`).
    pub group_softs: bool,
}

impl Default for Rc2Options {
    fn default() -> Self {
        Self {
            group_softs: true,
            harden: true,
            trim: 5,
            minimize_budget: 1000,
            exhaust: true,
            exhaust_budget: 1000,
            initial_model_budget: 10_000,
            am1: true,
            wce: true,
            lsu_after: None,
            lsu_max_clauses: 1_000_000,
            am1_budget: 50_000_000,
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
    /// At-most-one constraints found and the selectors they replaced.
    pub am1s: u32,
    pub am1_selectors: u32,
    /// Linear-search phase: started (0/1), its clauses, its models.
    pub lsu_started: u32,
    pub lsu_clauses: u32,
    pub lsu_models: u32,
    pub conflicts: u64,
}

/// A selector: an assumption literal and what violating it means.
#[derive(Debug, Clone, Copy)]
enum SelKind {
    /// Violating it violates soft input clause(s) (or, for the selector of
    /// an at-most-one group, means no member holds).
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
    /// Asserted *false* (a one-member core): violated in every model.
    refuted: bool,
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
    /// Cores paid for but not yet relaxed (WCE), with their weight.
    pending: Vec<(Vec<Lit>, u128)>,
    /// The linear-search phase was tried (it is tried once).
    lsu_tried: bool,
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
            pending: Vec::new(),
            lsu_tried: false,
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
        nixie_base::stack_guard!();
        if let Some(&slot) = self.slot_of.get(&lit) {
            if self.selectors[slot].refuted {
                // Violated in every model: the weight is paid at once, and
                // a sum's next level takes it, as for a one-member core.
                self.lower += weight;
                if let SelKind::Sum { tot, bound } = self.selectors[slot].kind
                    && let Some(out) = self.totalizer_output(tot, bound + 2)
                {
                    self.add_selector(
                        out.negate(),
                        weight,
                        SelKind::Sum {
                            tot,
                            bound: bound + 1,
                        },
                    );
                }
                return;
            }
            self.selectors[slot].weight += weight;
            return;
        }
        self.slot_of.insert(lit, self.selectors.len());
        self.selectors.push(Selector {
            lit,
            weight,
            kind,
            hard: false,
            refuted: false,
        });
        self.stats.selectors += 1;
    }

    /// The interrupt flag is set or the deadline has passed.
    fn out_of_time(&self) -> bool {
        self.interrupt
            .as_ref()
            .is_some_and(|f| f.load(std::sync::atomic::Ordering::Relaxed))
            || self
                .deadline
                .is_some_and(|d| nixie_time::Instant::now() >= d)
    }

    fn sat_call(&mut self, assumptions: &[Lit]) -> (SolverResult, Option<Vec<Lit>>) {
        // The SAT core polls the clock once per 256 search steps, so each
        // call past the deadline would still run a while; the engine makes
        // several (probes, exhaustion, the main loop) before it returns.
        if self.out_of_time() {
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

    /// Install the hard clauses and one selector per distinct soft clause.
    ///
    /// Two soft clauses that reduce to the same clause – the same literals
    /// once each is sorted, without repeats and without a literal whose
    /// negation it also holds – are violated by exactly the same models, so
    /// together they cost the sum of their weights and take one selector of
    /// that weight.  Splitting the weight over several selectors is the same
    /// objective, but each selector is a core member of its own: n copies of
    /// one clause cost n cores where one would do (512 copies of four
    /// clauses: 3,073 SAT calls and 512 cores, against 7 and 1 merged).  The
    /// reduced clause is the key only: each group is installed with the
    /// literals of its first occurrence as written, in that order, so an
    /// instance without a repeated clause gets the clauses it always got and
    /// the same search.  Models are still priced over `softs` as given
    /// ([`Self::model_cost`]).
    fn encode(&mut self) {
        for clause in self.hard {
            let lits: SmallVec<[Lit; 8]> = clause.iter().copied().collect();
            self.add_clause(&lits);
        }
        if !self.opts.group_softs {
            self.encode_each_soft_clause();
            return;
        }
        // The clause of the first occurrence, and the summed weight.
        let mut groups: Vec<(SmallVec<[Lit; 4]>, u128)> = Vec::new();
        let mut group_of: FxHashMap<SmallVec<[Lit; 4]>, usize> = FxHashMap::default();
        for soft in self.softs {
            if soft.weight == 0 {
                continue;
            }
            let Some(key) = canonical_clause(&soft.lits) else {
                // A tautology: satisfied by every model, it costs nothing.
                continue;
            };
            if key.is_empty() {
                self.constant += soft.weight;
                continue;
            }
            match group_of.get(&key) {
                // The sum of every soft weight fits `u128` (the caller sent
                // an instance whose total does not fit elsewhere), so this
                // cannot overflow; a sum that did would stand as a clause of
                // its own, as every clause did before the groups.
                Some(&g) => match groups[g].1.checked_add(soft.weight) {
                    Some(weight) => groups[g].1 = weight,
                    None => {
                        group_of.insert(key, groups.len());
                        groups.push((soft.lits.clone(), soft.weight));
                    }
                },
                None => {
                    group_of.insert(key, groups.len());
                    groups.push((soft.lits.clone(), soft.weight));
                }
            }
        }
        for (lits, w) in groups {
            match lits.as_slice() {
                [lit] => self.add_selector(*lit, w, SelKind::Soft),
                lits => {
                    let mut clause: SmallVec<[Lit; 8]> = lits.iter().copied().collect();
                    let s = self.fresh_var();
                    clause.push(Lit::neg(s));
                    self.add_clause(&clause);
                    self.add_selector(Lit::pos(s), w, SelKind::Soft);
                }
            }
        }
        self.lower = self.constant;
    }

    /// One selector per soft clause as written, no two merged: the engine
    /// with [`Rc2Options::group_softs`] off.
    fn encode_each_soft_clause(&mut self) {
        for soft in self.softs {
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
            self.selectors[slot].refuted = true;
            return Ok(());
        }
        if self.opts.wce {
            self.pending.push((core.to_vec(), minw));
            return Ok(());
        }
        self.relax_core(core, minw);
        Ok(())
    }

    /// The totalizer of a paid core: "more than one member violated" (or
    /// more, after exhaustion) becomes a selector of the core's weight.
    fn relax_core(&mut self, core: &[Lit], minw: u128) {
        let violations: Vec<Lit> = core.iter().map(|l| l.negate()).collect();
        let tot = self.totalizers.len();
        self.totalizers
            .push(Totalizer::new(&violations, self.next_var));
        self.stats.totalizers += 1;
        let mut bound = 1usize;
        let Some(mut out) = self.totalizer_output(tot, 2) else {
            return;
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
                    None => return,
                }
            }
        }
        self.add_selector(out.negate(), minw, SelKind::Sum { tot, bound });
    }

    /// RC2's `adapt_am1`: find cliques of soft selectors that exclude each
    /// other pairwise under unit propagation, and pay for each at once.
    ///
    /// A selector whose propagation conflicts is a core on its own. The
    /// greedy clique search takes the selector with the most exclusions,
    /// then its neighbours by descending degree while each still excludes
    /// every member chosen so far, removes the clique from the graph and
    /// repeats.
    fn detect_am1(&mut self) -> Result<(), String> {
        let slots: Vec<usize> = (0..self.selectors.len())
            .filter(|&i| {
                let s = &self.selectors[i];
                !s.hard && s.weight > 0 && matches!(s.kind, SelKind::Soft)
            })
            .collect();
        if slots.len() < 2 {
            return Ok(());
        }
        let pos: FxHashMap<Lit, usize> = slots
            .iter()
            .enumerate()
            .map(|(k, &i)| (self.selectors[i].lit, k))
            .collect();
        let mut adj: Vec<rustc_hash::FxHashSet<usize>> =
            vec![rustc_hash::FxHashSet::default(); slots.len()];
        // `x` and `¬x` both soft: excluded without propagation (the probe's
        // list holds only what its decision implies, not the decision).
        for (k, &i) in slots.iter().enumerate() {
            if let Some(&j) = pos.get(&self.selectors[i].lit.negate()) {
                adj[k].insert(j);
            }
        }
        let mut refuted = Vec::new();
        let mut work = 0u64;
        for (k, &i) in slots.iter().enumerate() {
            if work >= self.opts.am1_budget || self.out_of_time() {
                break;
            }
            match self.sat.implied_literals(self.selectors[i].lit) {
                None => refuted.push(i),
                Some(implied) => {
                    work += implied.len() as u64 + 1;
                    for l in implied {
                        if let Some(&j) = pos.get(&l.negate())
                            && j != k
                        {
                            adj[k].insert(j);
                            adj[j].insert(k);
                        }
                    }
                }
            }
        }
        for &i in &refuted {
            let lit = self.selectors[i].lit;
            self.process_core(&[lit])?;
            let k = pos[&lit];
            for j in std::mem::take(&mut adj[k]) {
                adj[j].remove(&k);
            }
        }
        // Degrees only fall, so a max-heap with stale entries skipped on
        // pop finds the most-connected selector without rescanning.
        let mut heap: std::collections::BinaryHeap<(usize, std::cmp::Reverse<usize>)> = adj
            .iter()
            .enumerate()
            .filter(|(_, a)| !a.is_empty())
            .map(|(k, a)| (a.len(), std::cmp::Reverse(k)))
            .collect();
        while let Some((deg, std::cmp::Reverse(top))) = heap.pop() {
            if deg == 0 || deg != adj[top].len() {
                continue;
            }
            let mut nbrs: Vec<usize> = adj[top].iter().copied().collect();
            nbrs.sort_by_key(|&k| (std::cmp::Reverse(adj[k].len()), k));
            let mut clique = vec![top];
            for n in nbrs {
                if clique[1..].iter().all(|&m| adj[n].contains(&m)) {
                    clique.push(n);
                }
            }
            for &k in &clique {
                for j in std::mem::take(&mut adj[k]) {
                    if adj[j].remove(&k) && !adj[j].is_empty() {
                        heap.push((adj[j].len(), std::cmp::Reverse(j)));
                    }
                }
            }
            let members: Vec<usize> = clique.iter().map(|&k| slots[k]).collect();
            self.process_am1(&members);
        }
        Ok(())
    }

    /// Pay for an at-most-one group: `k − 1` members are violated in every
    /// model, at the group's smallest weight `m` each; the members keep
    /// their weight above `m`, and a new selector of weight `m` stands for
    /// "some member holds" – the one violation more when none does.
    fn process_am1(&mut self, members: &[usize]) {
        let minw = members
            .iter()
            .map(|&i| self.selectors[i].weight)
            .min()
            .unwrap_or(0);
        let k = members.len() as u128;
        self.lower += (k - 1) * minw;
        let mut clause: Vec<Lit> = Vec::with_capacity(members.len() + 1);
        for &i in members {
            self.selectors[i].weight -= minw;
            clause.push(self.selectors[i].lit);
        }
        let b = self.fresh_var();
        clause.push(Lit::neg(b));
        self.add_clause(&clause);
        self.add_selector(Lit::pos(b), minw, SelKind::Soft);
        self.stats.am1s += 1;
        self.stats.am1_selectors += members.len() as u32;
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

    /// Core-boosted linear search: bound the reformulated objective below
    /// the gap and tighten it with each model. `None` when it does not
    /// start (no model yet, or the encoding is past its limit): the core
    /// phase continues.
    ///
    /// Sound and complete for the same reason the core phase is: for every
    /// assignment, with the totalizer outputs at the true counts, the cost
    /// is `lower + Σ w(s)·[s violated]`, and in any model it is at most
    /// that. So "the sum is below `upper − lower`" is satisfiable exactly
    /// when a cheaper model exists.
    fn linear_search(&mut self) -> Option<OllAnswer> {
        self.lsu_tried = true;
        // Exactness needs every paid core relaxed.
        for (core, minw) in std::mem::take(&mut self.pending) {
            self.relax_core(&core, minw);
        }
        let ub = self.best.as_ref()?.0;
        if ub <= self.lower {
            return Some(self.answer(OllOutcome::Optimal));
        }
        let live = self.exact_objective()?;
        // Common factor out: unit-weight instances become a plain totalizer.
        let g = live.iter().fold(0u128, |g, &(_, w)| gcd(g, w)).max(1);
        let inputs: Vec<(Lit, u128)> = live.iter().map(|&(l, w)| (l, w / g)).collect();
        // A sum of at least `⌈gap / g⌉` units is a cost of at least `upper`.
        let cap = (ub - self.lower).div_ceil(g);
        let mut next_var = self.next_var;
        let enc = gte::build(&inputs, cap, self.opts.lsu_max_clauses, &mut next_var)?;
        self.next_var = next_var;
        self.stats.lsu_started = 1;
        self.stats.lsu_clauses = enc.clauses.len() as u32;
        for c in &enc.clauses {
            self.add_clause(c);
        }
        loop {
            let ub = self.best.as_ref().map_or(u128::MAX, |(c, _)| *c);
            if ub <= self.lower {
                return Some(self.answer(OllOutcome::Optimal));
            }
            let k = (ub - self.lower).div_ceil(g);
            // The root outputs are ordered (a larger sum implies every
            // smaller output), so the least output of value ≥ `k` false
            // forbids every sum of at least `k`.
            let assumptions: Vec<Lit> = enc
                .outputs
                .iter()
                .find(|&&(v, _)| v >= k)
                .map(|&(_, o)| o.negate())
                .into_iter()
                .collect();
            match self.sat_call(&assumptions) {
                (SolverResult::Sat, _) => {
                    self.stats.lsu_models += 1;
                    #[cfg(debug_assertions)]
                    {
                        // The objective bounds the model's cost from above,
                        // so the model is cheaper than `ub`.
                        let model = self.sat.model();
                        let holds = |l: Lit| {
                            model.get(l.var().index()).is_some_and(|v| {
                                if l.is_pos() {
                                    v.is_true()
                                } else {
                                    v.is_false()
                                }
                            })
                        };
                        let charged: u128 = live
                            .iter()
                            .filter(|&&(l, _)| holds(l))
                            .map(|&(_, w)| w)
                            .sum();
                        let cost = self.model_cost(model);
                        debug_assert!(
                            cost <= self.lower + charged && cost < ub,
                            "linear search: cost {cost}, lower {} + charged {charged}, upper {ub}",
                            self.lower
                        );
                    }
                    self.on_model();
                }
                (SolverResult::Unsat, _) => {
                    // No model is cheaper than the best one.
                    self.lower = ub;
                    return Some(self.answer(OllOutcome::Optimal));
                }
                (SolverResult::Unknown, _) => return Some(self.out_of_budget()),
            }
        }
    }

    /// The reformulated objective in exact form, as weighted literals whose
    /// truth is charged: a soft selector's violation at its weight, and for
    /// a sum selector "at most `b` of totalizer `t` violated" of weight `w`
    /// every output "at least `j`", `j > b`, at `w` – the levels the core
    /// phase has not introduced yet. Each totalizer is extended to its full
    /// size for it. `None` when that would exceed the clause limit.
    fn exact_objective(&mut self) -> Option<Vec<(Lit, u128)>> {
        let mut levels: Vec<(usize, usize, u128)> = Vec::new();
        let mut soft: Vec<(Lit, u128)> = Vec::new();
        for s in self.selectors.iter().filter(|s| !s.hard && s.weight > 0) {
            match s.kind {
                SelKind::Soft => soft.push((s.lit.negate(), s.weight)),
                SelKind::Sum { tot, bound } => levels.push((tot, bound, s.weight)),
            }
        }
        // A hardened level caps its totalizer: the outputs above it are
        // false, and need not be encoded. (A refuted level is the opposite:
        // asserted violated, no cap.)
        let mut cap: FxHashMap<usize, usize> = FxHashMap::default();
        for s in self.selectors.iter().filter(|s| s.hard && !s.refuted) {
            if let SelKind::Sum { tot, bound } = s.kind {
                let c = cap.entry(tot).or_insert(usize::MAX);
                *c = (*c).min(bound);
            }
        }
        let top = |t: usize, this: &Self| {
            this.totalizers[t]
                .size()
                .min(cap.get(&t).copied().unwrap_or(usize::MAX))
        };
        // A full totalizer over `n` inputs has about `n²/2` clauses.
        let mut tots: Vec<usize> = levels.iter().map(|&(t, _, _)| t).collect();
        tots.sort_unstable();
        tots.dedup();
        let estimate: usize = tots
            .iter()
            .map(|&t| top(t, self).saturating_mul(top(t, self)) / 2)
            .fold(0usize, usize::saturating_add);
        if estimate > self.opts.lsu_max_clauses {
            return None;
        }
        let mut weight: FxHashMap<Lit, u128> = FxHashMap::default();
        for (l, w) in soft {
            *weight.entry(l).or_insert(0) += w;
        }
        for (tot, bound, w) in levels {
            for j in bound + 1..=top(tot, self) {
                if let Some(out) = self.totalizer_output(tot, j) {
                    *weight.entry(out).or_insert(0) += w;
                }
            }
        }
        let mut out: Vec<(Lit, u128)> = weight.into_iter().collect();
        out.sort_unstable_by_key(|&(l, _)| l.to_dimacs());
        Some(out)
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
        if self.opts.am1 {
            self.detect_am1()?;
        }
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
            if let Some(after) = self.opts.lsu_after
                && !self.lsu_tried
                && self.best.is_some()
                && self.sat.stats().conflicts >= after
                && let Some(answer) = self.linear_search()
            {
                return Ok(answer);
            }
            let assumptions = self.assumptions(threshold);
            match self.sat_call(&assumptions) {
                (SolverResult::Sat, _) => {
                    self.on_model();
                    if !self.pending.is_empty() {
                        // WCE: the model satisfies every selector still
                        // assumed; relax the waiting cores and re-solve at
                        // the same band.
                        for (core, minw) in std::mem::take(&mut self.pending) {
                            self.relax_core(&core, minw);
                        }
                        continue;
                    }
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

/// The key two clauses share when they are the same clause: `lits` sorted
/// by variable, a positive literal before its negation, without repeats –
/// or `None` when the clause is a tautology (it holds one of both
/// polarities).
fn canonical_clause(lits: &[Lit]) -> Option<SmallVec<[Lit; 4]>> {
    let mut out: SmallVec<[Lit; 4]> = lits.iter().copied().collect();
    out.sort_by_key(|l| (l.var().0, l.is_neg()));
    out.dedup();
    if out.windows(2).any(|w| w[0] == w[1].negate()) {
        return None;
    }
    Some(out)
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

#[cfg(test)]
mod tests;
