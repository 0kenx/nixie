//! Bellman-Ford / SPFA for difference logic – array-based.
//!
//! Multi-source shortest paths over the constraint graph with negative-cycle
//! detection. All per-node state lives in flat `Vec`s indexed by `DiffVar`
//! id (Z3's `dl_graph` layout), so relax steps index memory instead of
//! hashing. The virtual source of the original design is subsumed by
//! initialising every node at distance 0 (equivalent to a 0-weight edge from
//! a virtual source to each node).
//!
//! Every cycle the engines return is weighed before it is returned
//! ([`walk_weight`]): a closed walk of live constraints whose weight is less
//! than zero, or no cycle at all.  A conflict is a refutation, and a walk
//! that is not closed or does not weigh less than zero refutes nothing.

use super::graph::{ConstraintGraph, DiffEdge, DiffVar};
use crate::prelude::*;
use num_rational::Rational64;

/// Extend a distance along an edge: `distance + weight`, as the general
/// `Ratio` sum and with no reduction.
///
/// Every relaxation takes this sum. `Ratio<i64>`'s `Add` with equal
/// denominators builds `new(n₁ + n₂, d)` and then reduces it: Stein's gcd (a
/// data-dependent loop of shifts and subtractions), two divisions and the
/// sign checks. On an integer graph the denominator is 1 on every weight and
/// every distance and that gcd is always 1, and it is not cheap: by a
/// callgrind profile of QF_UFIDL `pete2/c7idw_s` (200 conflicts), `reduce`
/// was 410 M of the difference engine's 1.56 G instructions, over 5.66 M
/// relaxations. For two integral operands the reduced value is `n₁ + n₂`
/// over `1` on every branch of `reduce` (numerators 0, 1 and the minimum
/// included), which is what `from_integer` builds: the same value, and the
/// same `n₁ + n₂` under overflow, so no search moves. A real graph (`QF_RDL`)
/// keeps the general sum.
#[inline]
fn extend_distance(distance: &Rational64, weight: &Rational64) -> Rational64 {
    if distance.is_integer() && weight.is_integer() {
        Rational64::from_integer(*distance.numer() + *weight.numer())
    } else {
        distance + weight
    }
}

/// A negative cycle detected in the constraint graph.
#[derive(Debug, Clone)]
pub struct NegativeCycle {
    /// Edge indices forming the cycle: each edge is listed by the node it
    /// enters, so edge *i* leaves the node edge *i + 1* enters, and the last
    /// returns to the first.
    pub edges: Vec<usize>,
    /// Total weight of the cycle (negative).
    pub total_weight: Rational64,
}

impl NegativeCycle {
    /// Create a new negative cycle.
    pub fn new(edges: Vec<usize>, total_weight: Rational64) -> Self {
        Self {
            edges,
            total_weight,
        }
    }

    /// Get the constraint indices in the cycle.
    pub(crate) fn constraint_indices(&self) -> &[usize] {
        &self.edges
    }
}

/// Result of a Bellman-Ford computation: per-node distances indexed by node
/// id (`None` = unreachable), or a negative cycle.
#[derive(Debug, Clone)]
pub enum BellmanFordResult {
    /// Shortest paths found (no negative cycle).
    Distances(Vec<Option<Rational64>>),
    /// Negative cycle detected.
    NegativeCycle(NegativeCycle),
}

/// The weight of the walk `edges` when it is a cycle – edge *i* leaves the
/// node edge *i + 1* enters and the last returns to the first – over live
/// constraints; `None` for an empty walk, a walk that is not closed, or one
/// that names a constraint the graph no longer holds.
pub(crate) fn walk_weight(graph: &ConstraintGraph, edges: &[usize]) -> Option<Rational64> {
    let &[first, ..] = edges else {
        return None;
    };
    let first = graph.get_constraint(first)?;
    let mut enters = first.x;
    let mut total_weight = Rational64::from_integer(0);
    for &idx in edges {
        let constraint = graph.get_constraint(idx)?;
        if constraint.x != enters {
            return None;
        }
        total_weight += constraint.effective_bound(graph.is_integer());
        enters = constraint.y;
    }
    (enters == first.x).then_some(total_weight)
}

/// The parent loop above `start`: the walk of parent edges from `start`
/// back to itself, each listed by the node it enters.  `None` when the chain
/// ends at a node without a parent, or runs past `|V| + 1` edges without
/// closing.
///
/// A chain that enters a loop is inside it after `|V| + 1` steps: the part
/// before the loop visits each node once (at most `|V| − 1` edges) and the
/// loop itself at most `|V|`.
fn parent_loop(
    graph: &ConstraintGraph,
    parent_edge: &[Option<usize>],
    start: DiffVar,
) -> Option<Vec<usize>> {
    let n = graph.num_vars() as usize;
    let parent = |current: DiffVar| -> Option<DiffVar> {
        let idx = parent_edge.get(current.id() as usize).copied().flatten()?;
        Some(graph.get_constraint(idx)?.y)
    };
    let mut current = start;
    for _ in 0..=n {
        current = parent(current)?;
    }
    let cycle_start = current;
    let mut edges = Vec::new();
    while let Some(idx) = parent_edge.get(current.id() as usize).copied().flatten() {
        let constraint = graph.get_constraint(idx)?;
        edges.push(idx);
        current = constraint.y;
        if current == cycle_start {
            return Some(edges);
        }
        if edges.len() > n + 1 {
            return None;
        }
    }
    None
}

/// The negative cycle the parent forest closes above `start`: its loop,
/// weighed.  `None` unless the loop is closed and weighs less than zero –
/// the only walk that refutes the constraints it names.
///
/// A loop of parent edges weighs less than zero whenever the labels behind
/// it only ever fell: each parent edge was set when its head's label became
/// its tail's label plus the edge's weight, and the last edge of the loop
/// lowered its head strictly, so telescoping the labels around the loop
/// leaves a negative weight.  The walk is weighed all the same.
fn parent_cycle(
    graph: &ConstraintGraph,
    parent_edge: &[Option<usize>],
    start: DiffVar,
) -> Option<NegativeCycle> {
    let edges = parent_loop(graph, parent_edge, start)?;
    let total_weight = walk_weight(graph, &edges)?;
    if *total_weight.numer() < 0 {
        Some(NegativeCycle::new(edges, total_weight))
    } else {
        None
    }
}

/// The distance `edge` would give its head, when that is an improvement.
fn relaxed_distance(edge: &DiffEdge, distances: &[Option<Rational64>]) -> Option<Rational64> {
    if edge.from.is_source() {
        return None;
    }
    let dist_from = distances[edge.from.id() as usize]?;
    let new_dist = extend_distance(&dist_from, &edge.weight);
    match distances[edge.to.id() as usize] {
        None => Some(new_dist),
        Some(d) => (new_dist < d).then_some(new_dist),
    }
}

/// Relax `edge` in place (it is relaxable) and return the parent cycle
/// above its head.
fn relax_and_explain(
    distances: &mut [Option<Rational64>],
    parent_edge: &mut [Option<usize>],
    graph: &ConstraintGraph,
    edge: &DiffEdge,
) -> Option<NegativeCycle> {
    let new_dist = relaxed_distance(edge, distances)?;
    distances[edge.to.id() as usize] = Some(new_dist);
    parent_edge[edge.to.id() as usize] = Some(edge.constraint_idx);
    parent_cycle(graph, parent_edge, edge.to)
}

/// One in-place pass of relaxation over every edge.  Returns whether any
/// label fell.
fn relax_all(
    distances: &mut [Option<Rational64>],
    parent_edge: &mut [Option<usize>],
    graph: &ConstraintGraph,
) -> bool {
    let mut changed = false;
    for edge in graph.all_edges() {
        if let Some(new_dist) = relaxed_distance(edge, distances) {
            distances[edge.to.id() as usize] = Some(new_dist);
            parent_edge[edge.to.id() as usize] = Some(edge.constraint_idx);
            changed = true;
        }
    }
    changed
}

/// The negative cycle that `|V|` more rounds of relaxation over every edge
/// expose, for labels whose parent forest closes none: once the rounds are
/// done, the first edge that still relaxes, relaxed, and the parent cycle
/// above its head.
///
/// Complete.  A graph that holds a negative cycle has no feasible potential,
/// so after any number of rounds some edge still relaxes; and the loop it
/// opens closes: were the parent chain above its head to reach a node
/// without a parent, that chain would be a simple path of at most `|V| − 1`
/// edges whose weight, added to the root's label, is at least the head's
/// label after `|V|` rounds and at most its label now that the edge has
/// relaxed it – a label the relaxation lowered (CLRS §24.1).
///
/// `None` when no edge relaxes: the labels are then a feasible potential and
/// the graph holds no negative cycle.
fn repair_cycle(
    distances: &mut [Option<Rational64>],
    parent_edge: &mut [Option<usize>],
    graph: &ConstraintGraph,
) -> Option<NegativeCycle> {
    for _ in 0..graph.num_vars() {
        if !relax_all(distances, parent_edge, graph) {
            return None;
        }
    }
    let edge = graph
        .all_edges()
        .find(|edge| relaxed_distance(edge, distances).is_some())?
        .clone();
    relax_and_explain(distances, parent_edge, graph, &edge)
}

/// Bellman-Ford algorithm: `|V|` relaxation passes over all edges.
#[derive(Debug, Default)]
pub(crate) struct BellmanFord {
    /// Per-node distance (index = node id).
    distances: Vec<Option<Rational64>>,
    /// Per-node parent edge (index = node id).
    parent_edge: Vec<Option<usize>>,
    /// The repairs this solver ran (a test reads that a consistent graph
    /// never needed one).
    #[cfg(test)]
    repairs: u32,
}

impl BellmanFord {
    /// Create a new Bellman-Ford solver.
    pub fn new() -> Self {
        Self::default()
    }

    /// The repair, for an edge the detection pass relaxed and the forest
    /// did not explain.
    fn repair(&mut self, graph: &ConstraintGraph) -> Option<NegativeCycle> {
        #[cfg(test)]
        {
            self.repairs += 1;
        }
        repair_cycle(&mut self.distances, &mut self.parent_edge, graph)
    }

    /// Run multi-source Bellman-Ford (every node starts at 0).
    pub fn run(&mut self, graph: &ConstraintGraph) -> BellmanFordResult {
        let n = graph.num_vars() as usize;
        self.distances = vec![Some(Rational64::from_integer(0)); n];
        self.parent_edge = vec![None; n];

        // Relax edges up to |V| − 1 times.
        for _ in 0..n.saturating_sub(1) {
            if !relax_all(&mut self.distances, &mut self.parent_edge, graph) {
                break;
            }
        }

        // One more pass: an edge that still relaxes exposes a negative cycle.
        // The pass relaxes it before the walk is read – after |V| − 1 rounds
        // the parent chain above a head the pass lowers can only close.
        let trigger = graph
            .all_edges()
            .find(|edge| relaxed_distance(edge, &self.distances).is_some())
            .cloned();
        let cycle = match trigger {
            // No edge relaxes: the labels are a feasible potential.
            None => None,
            Some(edge) => {
                match relax_and_explain(&mut self.distances, &mut self.parent_edge, graph, &edge) {
                    Some(cycle) => Some(cycle),
                    None => self.repair(graph),
                }
            }
        };
        match cycle {
            Some(cycle) => BellmanFordResult::NegativeCycle(cycle),
            None => BellmanFordResult::Distances(self.distances.clone()),
        }
    }
}

/// SPFA (Shortest Path Faster Algorithm) – queue-driven Bellman-Ford.
#[derive(Debug, Default)]
pub struct Spfa {
    /// Per-node distance (index = node id).
    distances: Vec<Option<Rational64>>,
    /// Per-node parent edge (index = node id).
    parent_edge: Vec<Option<usize>>,
    /// Per-node in-queue flag.
    in_queue: Vec<bool>,
    /// Per-node enqueue count (negative-cycle witness).
    count: Vec<u32>,
    /// Node queue.
    queue: VecDeque<DiffVar>,
    /// The repairs this solver ran (a test reads that a consistent graph
    /// never needed one).
    #[cfg(test)]
    repairs: u32,
}

impl Spfa {
    /// Create a new SPFA solver.
    pub fn new() -> Self {
        Self::default()
    }

    /// The repair, for a node the detector flagged and the forest did not
    /// explain.
    fn repair(&mut self, graph: &ConstraintGraph) -> Option<NegativeCycle> {
        #[cfg(test)]
        {
            self.repairs += 1;
        }
        repair_cycle(&mut self.distances, &mut self.parent_edge, graph)
    }

    /// Run multi-source SPFA (every node starts at 0).
    pub fn run(&mut self, graph: &ConstraintGraph) -> BellmanFordResult {
        let n = graph.num_vars() as usize;
        self.distances = vec![Some(Rational64::from_integer(0)); n];
        self.parent_edge = vec![None; n];
        self.in_queue = vec![false; n];
        self.count = vec![0; n];
        self.queue.clear();
        for i in 0..n {
            let v = DiffVar::new(i as u32);
            self.queue.push_back(v);
            self.in_queue[i] = true;
            self.count[i] = 1;
        }

        // The repair is for a detection the forest could not explain, and for
        // nothing else: a run that detected nothing is a consistent graph,
        // and the labels are its potential as they stand.
        let cycle = match self.spfa_loop(graph, n) {
            None => None,
            Some(flagged) => match self.parent_cycle(graph, flagged) {
                Some(cycle) => Some(cycle),
                None => self.repair(graph),
            },
        };
        match cycle {
            Some(cycle) => BellmanFordResult::NegativeCycle(cycle),
            None => BellmanFordResult::Distances(self.distances.clone()),
        }
    }

    /// The SPFA core loop over the pre-seeded queue. Returns the id of a
    /// node known to lie on (or be improved by) a negative cycle, if one was
    /// detected.
    fn spfa_loop(&mut self, graph: &ConstraintGraph, n: usize) -> Option<DiffVar> {
        while let Some(u) = self.queue.pop_front() {
            let ui = u.id() as usize;
            self.in_queue[ui] = false;
            let Some(du) = self.distances[ui] else {
                continue;
            };
            for edge in graph.get_edges(u) {
                if edge.from.is_source() {
                    continue;
                }
                let new_dist = extend_distance(&du, &edge.weight);
                let ti = edge.to.id() as usize;
                let improved = match self.distances[ti] {
                    None => true,
                    Some(d) => new_dist < d,
                };
                if improved {
                    self.distances[ti] = Some(new_dist);
                    self.parent_edge[ti] = Some(edge.constraint_idx);
                    if !self.in_queue[ti] {
                        self.queue.push_back(edge.to);
                        self.in_queue[ti] = true;
                        self.count[ti] += 1;
                        // A node enqueued more than |V| times lies on (or is
                        // reachable from) a negative cycle.
                        if self.count[ti] > n as u32 + 1 {
                            return Some(edge.to);
                        }
                    }
                }
            }
        }
        None
    }

    /// The parent cycle above `flagged`, from the forest of the run that
    /// flagged it ([`Self::seed_from`]), weighed; `None` when the forest
    /// closes no negative walk.  Read before the next run reuses the forest.
    pub(crate) fn parent_cycle(
        &self,
        graph: &ConstraintGraph,
        flagged: DiffVar,
    ) -> Option<NegativeCycle> {
        parent_cycle(graph, &self.parent_edge, flagged)
    }

    /// Seeded incremental check: given the cached multi-source `distances`
    /// (indexed by node id) – a valid potential set for the asserted graph –
    /// relax from `src` only (the just-added edge's source), updating
    /// `distances` in place to the propagated fixpoint.  Absorption (no
    /// relaxation through the new edge) certifies no cycle through it; see
    /// `DiffLogicSolver::check_incremental_from` for the potential argument.
    ///
    /// Returns the node whose enqueue tripped the detector when a negative
    /// cycle was found, and the caller explains it from this run's parent
    /// forest ([`Self::parent_cycle`]).  The forest is equal to the task:
    /// every node the run improved has for parent the node that improved it,
    /// and that node was dequeued, so was itself improved or is the seed; a
    /// chain of parents ends at the seed or in a loop.  The seed is improved
    /// before the detector can fire – until it is, no edge into it relaxes,
    /// so every cycle through the new edge is broken and a cycle-free SPFA
    /// enqueues a node fewer than `|V| + 2` times – so every chain from an
    /// improved node loops, the flagged node's included.
    pub(crate) fn seed_from(
        &mut self,
        graph: &ConstraintGraph,
        distances: &mut Vec<Option<Rational64>>,
        src: DiffVar,
    ) -> Option<DiffVar> {
        let n = graph.num_vars() as usize;
        if src.is_source() || src.id() as usize >= n {
            return None;
        }
        if distances.len() < n {
            distances.resize(n, None);
        }
        self.distances = core::mem::take(distances);
        self.parent_edge = vec![None; n];
        self.in_queue = vec![false; n];
        self.count = vec![0; n];
        self.queue.clear();
        // A source with no cached distance has never been touched by a full
        // check; seeding it at 0 here would change which cycles the seeded
        // pass can see.  Keep the historical behaviour: no distance, no
        // seeded run (the caller's full check covers it).
        if self.distances[src.id() as usize].is_none() {
            *distances = core::mem::take(&mut self.distances);
            return None;
        }
        self.queue.push_back(src);
        self.in_queue[src.id() as usize] = true;
        self.count[src.id() as usize] = 1;

        let flagged = self.spfa_loop(graph, n);
        *distances = core::mem::take(&mut self.distances);
        flagged
    }
}

#[cfg(test)]
mod tests;
