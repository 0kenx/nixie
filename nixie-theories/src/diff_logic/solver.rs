//! Difference Logic Theory Solver
//!
//! Implements efficient reasoning about difference constraints of the form:
//! - x - y ≤ c (non-strict)
//! - x - y < c (strict, converted to x - y ≤ c - 1 over the integers)
//!
//! # Engines
//!
//! Two engines sit behind this facade, mirroring Z3's split in
//! `smt/smt_setup.cpp`:
//!
//! * **Dense core** ([`DenseDlCore`], Z3 `theory_dense_diff_logic`): an
//!   incremental all-pairs shortest-path closure over integer weights with
//!   occurrence-list theory propagation and immediate negative-cycle
//!   conflicts. Installed for **integer** difference logic (QF_IDL) whenever
//!   every weight fits the exact i64 envelope; this is the engine Z3 uses
//!   for dense problems (`st.is_dense()`), and here it also serves sparse
//!   integer problems (the closure update only touches reachable cells, so
//!   it degrades gracefully).
//! * **Sparse engine** (this module's `ConstraintGraph` + SPFA, Z3
//!   `theory_diff_logic`): a constraint graph with seeded incremental
//!   Bellman-Ford checks – O(affected nodes) per added edge – over exact
//!   `Rational64` weights. Used for **real** difference logic (QF_RDL) and
//!   as the integer fallback when a weight or the node budget exceeds the
//!   dense core's exactness envelope.
//!
//! # Algorithm (sparse engine)
//!
//! Constraint graph: variables are nodes; constraint `x - y ≤ c` becomes the
//! edge `(y → x)` with weight `c`. Satisfiability via (multi-source,
//! virtual-source-equivalent) SPFA: UNSAT iff a negative cycle exists; model
//! = shortest distances.
//!
//! # References
//!
//! - Cotton, S. & Maler, O. (2006). Fast and Flexible Difference Constraint
//!   Propagation
//! - Nieuwenhuis, R. & Oliveras, A. (2005). DPLL(T) with Exhaustive Theory
//!   Propagation
//! - de Moura, L. (2008). `smt/theory_dense_diff_logic.*` (Z3)

use super::bellman_ford::{BellmanFord, BellmanFordResult, NegativeCycle, Spfa};
use super::dense_core::{DL_MAX_ABS_WEIGHT, DenseDlCore, DlPropagation};
use super::graph::{ConstraintGraph, ConstraintType, DiffConstraint, DiffVar};
use crate::prelude::*;
use nixie_core::ast::TermId;
use num_rational::Rational64;

/// Configuration for the difference logic solver
#[derive(Debug, Clone)]
pub struct DiffLogicConfig {
    /// Use SPFA instead of standard Bellman-Ford
    pub use_spfa: bool,
    /// Enable theory propagation on the dense core
    pub propagate: bool,
    /// Maximum propagation rounds per call
    pub max_propagation_rounds: usize,
}

impl Default for DiffLogicConfig {
    fn default() -> Self {
        Self {
            use_spfa: true,
            propagate: true,
            max_propagation_rounds: 10,
        }
    }
}

/// Statistics for the difference logic solver
#[derive(Debug, Clone, Default)]
pub struct DiffLogicStats {
    /// Number of constraints added
    pub constraints_added: usize,
    /// Number of propagations
    pub propagations: usize,
    /// Number of conflicts detected
    pub conflicts: usize,
    /// Number of consistency checks
    pub checks: usize,
    /// Number of model queries
    pub model_queries: usize,
}

/// Result of a difference logic operation
#[derive(Debug, Clone)]
pub enum DiffLogicResult {
    /// Operation succeeded
    Ok,
    /// Conflict detected with explanation
    Conflict(Vec<TermId>),
    /// Theory propagation (implied constraint)
    Propagation {
        /// The implied constraint
        implied: TermId,
        /// Reason for the implication
        reason: Vec<TermId>,
    },
}

/// Outcome of an incremental edge add (see [`DiffLogicSolver::add_leq_check`]).
enum IncAdd {
    /// Immediate self-conflict (x == y, c < 0).
    Conflict(Vec<TermId>),
    /// Edge added for `x − y ≤ w` (w already integer-tightened); the payload
    /// carries both endpoints and the effective weight for the incremental
    /// cycle test (see `DiffLogicSolver::check_incremental_from`).
    Ok((DiffVar, DiffVar, Rational64)),
    /// Distances are stale or a new variable appeared – fall back to a full
    /// [`DiffLogicSolver::check`].
    FullCheck,
}

/// Result of a single-source shortest-path run: per-node distance and
/// predecessor edge (see `DiffLogicSolver::sssp_from`).
#[cfg(test)]
pub(crate) type SsspResult = (Vec<Option<Rational64>>, Vec<Option<usize>>);

/// Difference Logic Theory Solver
///
/// Handles constraints of the form x - y ≤ c (or x - y < c). See the module
/// documentation for the two engines and their routing.
#[derive(Debug)]
pub struct DiffLogicSolver {
    /// Configuration
    config: DiffLogicConfig,
    /// Sparse constraint graph (always present; the active engine unless the
    /// dense core took over).
    graph: ConstraintGraph,
    /// Dense integer core. `Some` from construction on integer solvers (see
    /// [`DiffLogicSolver::with_config`] for why it must exist before the first
    /// decision level); the active engine while exact.
    dense: Option<DenseDlCore>,
    /// Dense-core node interning: term → dense node id.
    dense_terms: FxHashMap<TermId, u32>,
    /// Whether the dense core had to be disabled (weight/node budget
    /// exceeded); it then stays as a sound partial propagator only.
    dense_degraded: bool,
    /// The dense node of the constant zero. The closure's assignment
    /// ([`DenseDlCore::value`]) is a feasible potential up to one shift
    /// for every node alike, and the zero is where the shift is pinned: an
    /// atom `x ≤ c` is the edge `zero → x` of weight `c`, so a model is the
    /// potential **relative to the zero node**. `None` until the caller
    /// names it (no constant in the problem: any shift is a model).
    dense_zero: Option<u32>,
    /// Bellman-Ford solver (fallback full checks)
    bf: BellmanFord,
    /// SPFA solver
    spfa: Spfa,
    /// Current distances of the sparse engine, indexed by node id.
    distances: Vec<Option<Rational64>>,
    /// Whether sparse distances are up-to-date
    distances_valid: bool,
    /// Statistics
    stats: DiffLogicStats,
    /// Decision level stack (constraint-count marks)
    level_stack: Vec<usize>,
    /// Current decision level
    current_level: u32,
    /// Pending constraints to process
    pending: Vec<usize>,
    /// Term to constraint mapping
    term_to_constraint: HashMap<TermId, Vec<usize>>,
}

impl DiffLogicSolver {
    /// Create a new solver with default configuration
    pub fn new(is_integer: bool) -> Self {
        Self::with_config(is_integer, DiffLogicConfig::default())
    }

    /// Create a new solver with custom configuration
    ///
    /// An integer solver installs its dense core **eagerly** (Z3 creates the
    /// `theory_dense_diff_logic` object at setup time, before any decision
    /// level exists).  The core's scope marks must cover every decision level
    /// from 0 on: they are created only by [`DenseDlCore::push`], so a lazily
    /// created core would carry no marks for the levels that preceded its
    /// first use, and the first backtrack past that point would exhaust the
    /// marks and hit `pop`'s no-mark early return – permanently stranding
    /// every edge asserted below the oldest mark as an unexplained phantom
    /// constraint (observed as unexplainable dense conflicts that broke the
    /// pure-DL route on the DTP/queens/qlock/gryzzles families).
    pub fn with_config(is_integer: bool, config: DiffLogicConfig) -> Self {
        Self {
            graph: ConstraintGraph::new(is_integer),
            dense: is_integer.then(DenseDlCore::new),
            dense_terms: FxHashMap::default(),
            dense_degraded: false,
            dense_zero: None,
            bf: BellmanFord::new(),
            spfa: Spfa::new(),
            distances: Vec::new(),
            distances_valid: false,
            stats: DiffLogicStats::default(),
            level_stack: vec![0],
            current_level: 0,
            pending: Vec::new(),
            term_to_constraint: HashMap::new(),
            config,
        }
    }

    /// Get the configuration
    pub fn config(&self) -> &DiffLogicConfig {
        &self.config
    }

    /// Get statistics
    pub fn stats(&self) -> &DiffLogicStats {
        &self.stats
    }

    /// Reset statistics
    pub fn reset_stats(&mut self) {
        self.stats = DiffLogicStats::default();
    }

    // ======== dense-core routing ========

    /// Whether the dense core is installed (active or degraded). Integer
    /// solvers install it eagerly at construction (see
    /// [`DiffLogicSolver::with_config`]); real solvers never do.
    #[cfg(test)]
    pub(crate) fn dense_active(&self) -> bool {
        self.dense.is_some()
    }

    /// Whether the dense core is installed and still exact (not degraded).
    pub fn dense_exact(&self) -> bool {
        self.dense.is_some() && !self.dense_degraded
    }

    /// Mutable access to the dense core. Installed eagerly at construction
    /// for integer solvers (see [`Self::with_config`]); `None` only for real
    /// solvers or after [`Self::dense_disable`].
    pub fn dense(&mut self) -> Option<&mut DenseDlCore> {
        self.dense.as_mut()
    }

    /// Intern `term` as a dense-core node.
    pub fn dense_intern_term(&mut self, term: TermId) -> Option<u32> {
        if let Some(&id) = self.dense_terms.get(&term) {
            return Some(id);
        }
        let core = self.dense()?;
        if !core.has_node_budget() {
            self.dense_degraded = true;
            return None;
        }
        let id = core.intern_node();
        self.dense_terms.insert(term, id);
        Some(id)
    }

    /// Whether `k` fits the dense core's exact integer envelope.
    pub(crate) fn dense_weight_ok(k: i64) -> bool {
        k.unsigned_abs() <= DL_MAX_ABS_WEIGHT as u64
    }

    /// Disable the dense core after the fact (used when an atom's weight
    /// exceeds the envelope; the core keeps its already-derived facts – they
    /// remain sound implications of the asserted subset – but the caller
    /// stops feeding new edges and defers completeness to the simplex).
    pub fn dense_disable(&mut self) {
        self.dense_degraded = true;
    }

    /// Take the dense core's queued propagations.
    pub fn dense_take_propagations(&mut self) -> Vec<DlPropagation> {
        match &mut self.dense {
            Some(core) => core.take_propagations(),
            None => Vec::new(),
        }
    }

    /// Name the dense node that stands for the constant zero
    /// (see [`Self::dense_value`]).
    pub fn dense_set_zero_node(&mut self, node: u32) {
        self.dense_zero = Some(node);
    }

    /// Model value of a dense-interned term under the closure's feasible
    /// assignment (see [`DenseDlCore::value`]), **relative to the zero
    /// node**.
    ///
    /// The potential is one feasible assignment among the many that differ
    /// by a single shift; published raw, the shift is whatever puts the
    /// least reachable node at zero. `(= x 0) /\ (= y (+ x 1)) /\ z < 0`
    /// has `zero = 1, x = 1, y = 2, z = 0` as its raw potential – feasible
    /// for every edge, and a wrong model for a solver that reads `x`, `y`
    /// and `z` from it and the constant from itself (issue #201: `y = 2`
    /// published, the certificate refusing the model). Subtracting the
    /// zero node's own potential pins the shift where the constants are.
    ///
    /// `None` for a degraded core: one atom it never saw (too wide a
    /// weight, too many nodes) may pin a node otherwise, and the simplex
    /// that took over is the model's source.
    pub fn dense_value(&self, term: TermId) -> Option<i64> {
        if self.dense_degraded {
            return None;
        }
        let id = self.dense_terms.get(&term).copied()?;
        let core = self.dense.as_ref()?;
        let raw = core.value(id);
        Some(match self.dense_zero {
            Some(zero) => raw - core.value(zero),
            None => raw,
        })
    }

    /// Model value of a sparse-graph term under the last full multi-source
    /// distances – a feasible potential: every edge `u → v` of weight `w`
    /// satisfies `d(v) ≤ d(u) + w`, so `value = d` satisfies every asserted
    /// difference constraint.  Requires a [`Self::check`] (or a
    /// `distances_valid` state) no older than the last add/pop; the pure
    /// route's final-check backstop runs exactly that.  `None` when the term
    /// is not in the sparse graph or the distances are stale.
    pub fn sparse_value_of(&self, term: TermId) -> Option<Rational64> {
        if !self.distances_valid {
            return None;
        }
        let var = self.graph.get_var(term)?;
        self.distances.get(var.id() as usize).copied().flatten()
    }

    /// Whether `weight` (as an exact rational) is an i64 integer in the
    /// dense envelope; the exact `i64` when it is.
    pub fn dense_fit(weight: &Rational64) -> Option<i64> {
        if !weight.is_integer() {
            return None;
        }
        let n = *weight.numer();
        if Self::dense_weight_ok(n) {
            Some(n)
        } else {
            None
        }
    }

    // ======== sparse engine (also the public add API) ========

    /// Register a variable (term).
    pub fn register_var(&mut self, term: TermId) -> DiffVar {
        self.distances_valid = false;
        self.graph.get_or_create_var(term)
    }

    /// Add a constraint x - y ≤ c
    pub fn add_leq(
        &mut self,
        x: TermId,
        y: TermId,
        c: Rational64,
        origin: TermId,
    ) -> DiffLogicResult {
        self.add_constraint_internal(x, y, c, ConstraintType::LeqConst, origin)
    }

    /// Add a constraint x - y < c
    pub fn add_lt(
        &mut self,
        x: TermId,
        y: TermId,
        c: Rational64,
        origin: TermId,
    ) -> DiffLogicResult {
        self.add_constraint_internal(x, y, c, ConstraintType::LtConst, origin)
    }

    /// Internal method to add a constraint
    fn add_constraint_internal(
        &mut self,
        x_term: TermId,
        y_term: TermId,
        c: Rational64,
        constraint_type: ConstraintType,
        origin: TermId,
    ) -> DiffLogicResult {
        self.stats.constraints_added += 1;
        self.distances_valid = false;

        let x = self.graph.get_or_create_var(x_term);
        let y = self.graph.get_or_create_var(y_term);

        let mut constraint = match constraint_type {
            ConstraintType::LeqConst => DiffConstraint::new_leq(x, y, c, origin),
            ConstraintType::LtConst => DiffConstraint::new_lt(x, y, c, origin),
        };
        constraint.level = self.current_level;
        constraint.asserted = true;

        let idx = self.graph.add_constraint(constraint);
        self.term_to_constraint.entry(origin).or_default().push(idx);
        self.pending.push(idx);

        // Quick check: x == y and c < 0 is an immediate conflict.
        if x == y && c < Rational64::from_integer(0) {
            self.stats.conflicts += 1;
            return DiffLogicResult::Conflict(vec![origin]);
        }

        DiffLogicResult::Ok
    }

    /// Check consistency of the current sparse constraints.
    pub fn check(&mut self) -> DiffLogicResult {
        self.stats.checks += 1;

        let result = if self.config.use_spfa {
            self.spfa.run(&self.graph)
        } else {
            self.bf.run(&self.graph)
        };

        match result {
            BellmanFordResult::Distances(dists) => {
                self.distances = dists;
                self.distances_valid = true;
                DiffLogicResult::Ok
            }
            BellmanFordResult::NegativeCycle(cycle) => {
                self.stats.conflicts += 1;
                let conflict = self.cycle_to_conflict(&cycle);
                DiffLogicResult::Conflict(conflict)
            }
        }
    }

    /// Convert a negative cycle to a conflict clause.
    fn cycle_to_conflict(&self, cycle: &NegativeCycle) -> Vec<TermId> {
        cycle
            .constraint_indices()
            .iter()
            .filter_map(|&idx| self.graph.get_constraint(idx).map(|c| c.origin))
            .collect()
    }

    /// Add a constraint edge WITHOUT invalidating the cached distances, and
    /// report whether an incremental check is usable.
    fn add_constraint_inc(
        &mut self,
        x_term: TermId,
        y_term: TermId,
        c: Rational64,
        constraint_type: ConstraintType,
        origin: TermId,
    ) -> IncAdd {
        self.stats.constraints_added += 1;
        let x = self.graph.get_or_create_var(x_term);
        let y = self.graph.get_or_create_var(y_term);
        // A brand-new variable has no cached distance: must recompute fully.
        let new_var = (x.id() as usize) >= self.distances.len()
            || (y.id() as usize) >= self.distances.len()
            || self.distances[x.id() as usize].is_none()
            || self.distances[y.id() as usize].is_none();
        let mut constraint = match constraint_type {
            ConstraintType::LeqConst => DiffConstraint::new_leq(x, y, c, origin),
            ConstraintType::LtConst => DiffConstraint::new_lt(x, y, c, origin),
        };
        constraint.level = self.current_level;
        constraint.asserted = true;
        if x == y && c < Rational64::from_integer(0) {
            self.stats.conflicts += 1;
            self.distances_valid = false;
            return IncAdd::Conflict(vec![origin]);
        }
        let effective = constraint.effective_bound(self.graph.is_integer());
        let idx = self.graph.add_constraint(constraint);
        self.term_to_constraint.entry(origin).or_default().push(idx);
        self.pending.push(idx);
        if new_var || !self.distances_valid {
            self.distances_valid = false;
            return IncAdd::FullCheck;
        }
        IncAdd::Ok((x, y, effective))
    }

    /// Sound incremental negative-cycle test for the edge just added for
    /// `x − y ≤ w` (edge `y → x`).  Every negative cycle newly created by
    /// the edge passes through it, so a fresh single-source SPFA from `y`
    /// over the asserted edges is the complete test (previous states were
    /// cycle-free by induction): a cycle exists iff one is reachable from
    /// `y`.  O(affected nodes) per added edge.
    ///
    /// Soundness of the seeded test (the potential argument): the cached
    /// multi-source distances `d̂` – from the last [`Self::check`] or seeded
    /// run; every edge they cover is still asserted, since pops invalidate
    /// and adds only extend – are shortest-path potentials, so any path
    /// over the OLD edges obeys `d(x → y) ≥ d̂(y) − d̂(x)` (sum the
    /// potential inequality `d̂(v) ≤ d̂(u) + w(u,v)` along the path).  A
    /// cycle through the new edge `y → x` needs an old `x → y` path with
    /// `d(x→y) + w < 0`, which forces `d̂(y) + w < d̂(x)` – i.e. relaxing
    /// the new edge IMPROVES `x`.  So a seeded run that relaxes nothing
    /// through the new edge proves no cycle exists ("absorption" is a
    /// certificate, not a miss), and when it does relax, the propagated
    /// fixpoint keeps `d̂` a valid potential set for the extended graph
    /// (every decrease propagates through out-edges, restoring the
    /// inequality).  A detected negative cycle (a node enqueued |V|+1
    /// times) is explained from the seeded run's own parent forest: the
    /// loop of parent edges above the flagged node, weighed – `Spfa::seed_from`
    /// says why that loop always closes, and it costs a walk of at most
    /// 2|V| + 2 parent edges.  A full multi-source SPFA on a graph that holds
    /// a negative cycle relaxes until the detector trips, |V| · |E| steps; it
    /// stays only as the fallback for a forest that closed no negative walk,
    /// and weighs what it returns the same way.
    ///
    /// (An earlier revision replaced this with a fresh single-source SPFA
    /// per added edge on the belief that absorption could hide a cycle –
    /// the argument above shows it cannot; the observed false-SAT on
    /// `qlock-4-10-11.base` was the `ConstraintGraph::push` rollback-mark
    /// bug, fixed separately.  The per-add SPFA never refreshed the cached
    /// potentials, cost O(affected) per edge, and turned that instance into
    /// a timeout.)
    fn check_incremental_from(&mut self, x: DiffVar, y: DiffVar, w: Rational64) -> DiffLogicResult {
        let _ = (x, w); // the seeded run below embodies the filter+propagation
        if y.is_source() {
            return DiffLogicResult::Ok;
        }
        let n = self.graph.num_vars() as usize;
        if self.distances.len() < n {
            self.distances.resize(n, None);
        }
        let Some(flagged) = ({
            let graph = &self.graph;
            let distances = &mut self.distances;
            self.spfa.seed_from(graph, distances, y)
        }) else {
            return DiffLogicResult::Ok;
        };
        // The labels the seeded run left are no potential: some fell without
        // bound around the cycle.
        self.distances_valid = false;
        if let Some(cycle) = self.spfa.parent_cycle(&self.graph, flagged) {
            self.stats.conflicts += 1;
            return DiffLogicResult::Conflict(self.cycle_to_conflict(&cycle));
        }
        // The forest closed no negative walk: the full run explains, and
        // weighs what it returns as the seeded run does.
        self.check()
    }

    /// Add `x - y ≤ c` and incrementally check for a negative cycle
    /// (seeded SPFA, O(affected)). See `check_incremental_from`.
    pub fn add_leq_check(
        &mut self,
        x: TermId,
        y: TermId,
        c: Rational64,
        origin: TermId,
    ) -> DiffLogicResult {
        match self.add_constraint_inc(x, y, c, ConstraintType::LeqConst, origin) {
            IncAdd::Conflict(t) => DiffLogicResult::Conflict(t),
            IncAdd::Ok((x, y, w)) => self.check_incremental_from(x, y, w),
            IncAdd::FullCheck => self.check(),
        }
    }

    /// Add `x - y < c` and incrementally check (see [`Self::add_leq_check`]).
    pub fn add_lt_check(
        &mut self,
        x: TermId,
        y: TermId,
        c: Rational64,
        origin: TermId,
    ) -> DiffLogicResult {
        match self.add_constraint_inc(x, y, c, ConstraintType::LtConst, origin) {
            IncAdd::Conflict(t) => DiffLogicResult::Conflict(t),
            IncAdd::Ok((x, y, w)) => self.check_incremental_from(x, y, w),
            IncAdd::FullCheck => self.check(),
        }
    }

    /// Propagate implied bounds (legacy API; the dense core propagates
    /// incrementally – see `dense_take_propagations`).
    pub fn propagate(&mut self) -> Vec<DiffLogicResult> {
        let mut results = Vec::new();
        if !self.config.propagate {
            return results;
        }
        if !self.distances_valid
            && let DiffLogicResult::Conflict(c) = self.check()
        {
            results.push(DiffLogicResult::Conflict(c));
            return results;
        }
        self.pending.clear();
        results
    }

    /// Get the current value of a variable in the sparse model.
    pub fn get_value(&mut self, term: TermId) -> Option<Rational64> {
        self.stats.model_queries += 1;
        if !self.distances_valid
            && let DiffLogicResult::Conflict(_) = self.check()
        {
            return None;
        }
        let var = self.graph.get_var(term)?;
        self.distances.get(var.id() as usize).copied().flatten()
    }

    /// Get a complete sparse model.
    pub fn get_model(&mut self) -> HashMap<TermId, Rational64> {
        let mut model = HashMap::new();
        if !self.distances_valid
            && let DiffLogicResult::Conflict(_) = self.check()
        {
            return model;
        }
        for (var, dist) in self.distances.iter().enumerate() {
            if let Some(d) = dist
                && let Some(term) = self.graph.get_term(DiffVar::new(var as u32))
            {
                model.insert(term, *d);
            }
        }
        model
    }

    /// Push a new decision level (both engines).
    pub fn push(&mut self) {
        self.current_level += 1;
        self.graph.push();
        if let Some(core) = &mut self.dense {
            core.push();
        }
        self.level_stack.push(self.graph.num_constraints());
    }

    /// Pop to a previous decision level (both engines).
    pub fn pop(&mut self, levels: u32) {
        if levels == 0 {
            return;
        }
        self.graph.pop(levels);
        for _ in 0..levels {
            if let Some(core) = &mut self.dense {
                core.pop();
            }
        }
        self.current_level = self.current_level.saturating_sub(levels);
        let target = (self.current_level + 1) as usize;
        if target < self.level_stack.len() {
            self.level_stack.truncate(target);
        }
        self.distances_valid = false;
    }

    /// Reset the solver.
    pub fn reset(&mut self) {
        let is_integer = self.graph.is_integer();
        self.graph.reset();
        if let Some(core) = &mut self.dense {
            core.reset();
        }
        self.dense_terms.clear();
        self.dense_degraded = false;
        self.dense_zero = None;
        self.distances.clear();
        self.distances_valid = false;
        self.pending.clear();
        self.term_to_constraint.clear();
        self.level_stack = vec![0];
        self.current_level = 0;
        let _ = is_integer;
        self.reset_stats();
    }

    /// Get the explanation for a constraint.
    pub fn explain(&self, constraint_origin: TermId) -> Vec<TermId> {
        let mut explanation = Vec::new();
        if let Some(indices) = self.term_to_constraint.get(&constraint_origin) {
            for &idx in indices {
                if let Some(constraint) = self.graph.get_constraint(idx) {
                    explanation.push(constraint.origin);
                }
            }
        }
        explanation
    }

    /// Check if a potential constraint would cause a conflict.
    ///
    /// **Unsound as an implication test – do not use for theory propagation.**
    /// This reduces to `dist[x] - dist[y] <= c` where `dist` are the
    /// multi-source Bellman-Ford distances. That quantity is only a *lower
    /// bound* on the true shortest path `d(y, x)`, so it over-reports. For
    /// sound theory propagation use [`Self::entailed_reason`], which computes
    /// the actual shortest path.
    #[cfg(test)]
    pub(crate) fn would_conflict(
        &mut self,
        x: TermId,
        y: TermId,
        c: Rational64,
        strict: bool,
    ) -> bool {
        if !self.distances_valid
            && let DiffLogicResult::Conflict(_) = self.check()
        {
            return true;
        }
        let (Some(xv), Some(yv)) = (self.graph.get_var(x), self.graph.get_var(y)) else {
            return false;
        };
        let dx = self.distances[xv.id() as usize].unwrap_or_default();
        let dy = self.distances[yv.id() as usize].unwrap_or_default();
        let current_diff = dx - dy;
        if strict {
            c <= -current_diff
        } else {
            c < -current_diff
        }
    }

    /// Run single-source shortest path from `src` over the sparse constraint
    /// edges.
    ///
    /// Returns `(dist, pred_edge)` where `pred_edge[node]` is the constraint
    /// index whose edge last improved `dist[node]` (for path
    /// reconstruction). Returns `None` if a negative cycle is reachable from
    /// `src`.
    ///
    /// This is the SOUND foundation for theory propagation: the true
    /// shortest-path distance `d(src, node)` over asserted edges, not a
    /// multi-source distance difference (a lower bound – see
    /// [`Self::would_conflict`]).
    #[cfg(test)]
    pub(crate) fn sssp_from(&self, src: DiffVar) -> Option<SsspResult> {
        let zero = Rational64::from_integer(0);
        let n = self.graph.num_vars() as usize;
        let mut dist: Vec<Option<Rational64>> = vec![None; n];
        let mut pred: Vec<Option<usize>> = vec![None; n];
        if src.is_source() || src.id() as usize >= n {
            return Some((dist, pred));
        }
        dist[src.id() as usize] = Some(zero);

        // SPFA over node ids with a dense queue-scratch.
        let mut queue: VecDeque<DiffVar> = VecDeque::new();
        let mut in_queue = vec![false; n];
        let mut count = vec![0u32; n];
        queue.push_back(src);
        in_queue[src.id() as usize] = true;
        while let Some(u) = queue.pop_front() {
            let ui = u.id() as usize;
            in_queue[ui] = false;
            let Some(du) = dist[ui] else {
                continue;
            };
            for edge in self.graph.get_edges(u) {
                let nd = du + edge.weight;
                let ti = edge.to.id() as usize;
                let improved = match dist[ti] {
                    None => true,
                    Some(d) => nd < d,
                };
                if improved {
                    dist[ti] = Some(nd);
                    pred[ti] = Some(edge.constraint_idx);
                    if !in_queue[ti] {
                        queue.push_back(edge.to);
                        in_queue[ti] = true;
                        count[ti] += 1;
                        if count[ti] > n as u32 + 1 {
                            // Negative cycle reachable from src.
                            return None;
                        }
                    }
                }
            }
        }
        Some((dist, pred))
    }

    /// Reconstruct the asserted-atom origins on the predecessor path
    /// `src -> ... -> x`, in path order. Returns an empty `Vec` if `x == src`.
    #[cfg(test)]
    fn reason_path(&self, src: DiffVar, x: DiffVar, pred: &[Option<usize>]) -> Vec<TermId> {
        if x == src {
            return Vec::new();
        }
        let mut path = Vec::new();
        let mut cur = x;
        let mut guard = 0;
        let max_steps = self.graph.num_constraints() + 1;
        while cur != src {
            let Some(edge_idx) = pred.get(cur.id() as usize).copied().flatten() else {
                break;
            };
            let Some(constraint) = self.graph.get_constraint(edge_idx) else {
                break;
            };
            path.push(constraint.origin);
            // The edge for `x_c - y_c <= c` runs y_c -> x_c; having improved
            // `dist[cur == x_c]`, its predecessor node is y_c.
            cur = constraint.y;
            guard += 1;
            if guard > max_steps {
                break;
            }
        }
        path
    }

    /// **Sound** theory-propagation reason, given a precomputed single-source
    /// shortest-path tree from `yv` ([`Self::sssp_from`]).
    ///
    /// Returns the asserted-atom origins on the path entailing `xv - yv ≤ c`
    /// (or `< c` if `strict`), requiring the ACTUAL `d(yv, xv) ≤ c_eff`, or
    /// `None`. Integer tightening applies for `strict`. Returns `None` for an
    /// empty reason path (a trivial bound not derived from asserted atoms).
    #[cfg(test)]
    pub(crate) fn entailed_from_sssp(
        &self,
        xv: DiffVar,
        yv: DiffVar,
        c: Rational64,
        strict: bool,
        dist_from_y: &[Option<Rational64>],
        pred_from_y: &[Option<usize>],
    ) -> Option<Vec<TermId>> {
        let c_eff = if strict && self.is_integer() {
            c - Rational64::from_integer(1)
        } else {
            c
        };
        let &dx = dist_from_y.get(xv.id() as usize)?.as_ref()?;
        let entailed = if strict && !self.is_integer() {
            dx < c
        } else {
            dx <= c_eff
        };
        if !entailed {
            return None;
        }
        let path = self.reason_path(yv, xv, pred_from_y);
        if path.is_empty() { None } else { Some(path) }
    }

    /// **Sound** theory-propagation reason (computes its own SSSP tree; for
    /// many queries prefer [`Self::entailed_from_sssp`]).
    ///
    /// Returns the asserted atoms on a shortest path entailing `x - y ≤ c`
    /// (or `x - y < c` when `strict`), or `None` if the bound is not entailed
    /// by the currently-asserted difference constraints. See
    /// [`Self::entailed_from_sssp`] for the soundness argument.
    #[cfg(test)]
    pub(crate) fn entailed_reason(
        &self,
        x: TermId,
        y: TermId,
        c: Rational64,
        strict: bool,
    ) -> Option<Vec<TermId>> {
        let xv = self.graph.get_var(x)?;
        let yv = self.graph.get_var(y)?;
        let (dist, pred) = self.sssp_from(yv)?;
        self.entailed_from_sssp(xv, yv, c, strict, &dist, &pred)
    }

    /// Number of sparse-engine variables.
    pub fn num_vars(&self) -> u32 {
        self.graph.num_vars()
    }

    /// Number of sparse-engine constraints.
    pub fn num_constraints(&self) -> usize {
        self.graph.num_constraints()
    }

    /// Current decision level.
    pub fn current_level(&self) -> u32 {
        self.current_level
    }

    /// Is this an integer solver?
    pub fn is_integer(&self) -> bool {
        self.graph.is_integer()
    }
}

impl Default for DiffLogicSolver {
    fn default() -> Self {
        Self::new(true)
    }
}

#[cfg(test)]
mod tests;
