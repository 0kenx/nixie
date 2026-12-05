//! Explained finite directed-graph constraints for the user-propagator API.
//!
//! This module provides **symbolic graph constraints over a fixed finite
//! vertex universe**: each graph is a set of Boolean edge terms, and
//! reachability and acyclicity are reified as Boolean atoms whose value the
//! solver must determine. This is an *integrated* capability – the
//! constraints run inside the CDCL(T) search through
//! [`crate::user_propagator`], unlike the standalone
//! [`crate::special_relations::SpecialRelationSolver`], which is a
//! bookkeeping helper that no solver path consults.
//!
//! # Semantics
//!
//! - Graphs are **directed**. The vertex universe is fixed at construction
//!   (`add_vertex`); vertices are opaque indices.
//! - An **edge** is a Boolean term; the edge is present in a graph exactly
//!   when its term is true. Parallel edges (several terms for the same
//!   ordered pair) and self-loops are allowed.
//! - `reach(g, u, v)` reifies reachability: it is true iff there is a
//!   directed path from `u` to `v` of **length ≥ 1** over present edges.
//!   **Zero-length paths do not count**: `reach(g, u, u)` is true exactly
//!   when `u` lies on a directed cycle (a self-loop suffices). This differs
//!   from MonoSAT's `reach` predicate, which counts the empty path and
//!   therefore holds trivially for `u = v`; the strict reading is the more
//!   expressive primitive (reflexive reachability is `(u = v) ∨
//!   reach(g,u,v)`, which callers can encode when wanted).
//! - `acyclic(g)` reifies acyclicity: true iff the present-edge subgraph
//!   contains no directed cycle (self-loops included).
//!
//! # Procedure
//!
//! The propagator implements the monotonic-theory scheme of Bayless, Bayless,
//! Hoos and Hu, *"SAT Modulo Monotonic Theories"* (AAAI 2015), as realized in
//! MonoSAT's `ReachDetector`/`CycleDetector`, adapted to Nixie's explained
//! user-propagator API:
//!
//! - **Under-approximation** ("forced" graph): edges assigned true.
//!   **Over-approximation** ("possible" graph): edges not assigned false.
//!   Reachability is monotone increasing in edges; acyclicity is monotone
//!   decreasing.
//! - A path in the forced graph proves `reach(u,v)`; its explanation is the
//!   path's edge literals (all true). The refutation of `reach(u,v)` is a
//!   cut of the possible graph – every false edge into the
//!   *backward-reachable* set of `v` (MonoSAT's `buildNonReachReason`) –
//!   explained by those edges' negated literals (all currently true). The
//!   cut is taken over the backward closure because a forward-closure cut
//!   is not a valid learned clause: it can justify `¬reach(u,u)` with an
//!   empty justification, which would wrongly forbid cycles in branches
//!   that re-enable the cut edges (a false-`unsat` class caught by the
//!   exhaustive oracles). Cycles are explained by their edge literals; a
//!   cycle-free possible graph forces `acyclic` with the trivial
//!   all-false-edges explanation (MonoSAT's `buildNoDirectedCycleReason`).
//! - Every propagation and conflict is emitted as a `Consequence` whose
//!   justification is a set of **signed edge assignments** (plus, for
//!   conflicts, the offending atom's literal), so the solver learns ordinary
//!   clauses. Theory atoms are lazy: they propagate only once determined,
//!   and `final_check` enforces the full biconditional on complete
//!   assignments.
//! - The propagator is **incremental**: fixations arrive as O(1) events
//!   (`on_fixed`), the forced view (true edges) grows rows and merges
//!   memoized BFS trees, and the possible view is *epoch-static* – the
//!   all-edges CSRs are built once per backtrack epoch and traversed
//!   skipping currently-false edges, with backward-closure and cycle memos
//!   kept exactly valid by witness-checked dirty-marking and localized
//!   repair (`ViewCache`; the scheme is documented in `agent/memory/guides/graph-constraints.md`).
//!   A backtrack ends the epoch: the next run re-reads the fixations from
//!   the manager, so no deletion handling is ever wrong – the re-read is
//!   the cost of a pop.
//!
//! # Proof and certification boundary
//!
//! Graph registrations are *trusted client callbacks*: like arbitrary user
//! propagators, they carry no independently checkable certificate, so
//! proof-producing and certified checks fail closed to `Unknown`
//! (see `agent/memory/guides/cp-constraints.md`'s callback trust contract). Ordinary (non-certified)
//! solving is complete for this fragment, and returned models are
//! independently replayed through the propagator before being reported.
//!
//! # Example
//!
//! ```rust,ignore
//! use nixie_core::ast::TermManager;
//! use nixie_solver::Solver;
//! use nixie_theories::graph::GraphModel;
//!
//! let mut tm = TermManager::new();
//! let mut graphs = GraphModel::new(&tm);
//! let g = graphs.new_graph();
//! let a = graphs.add_vertex(g).unwrap();
//! let b = graphs.add_vertex(g).unwrap();
//! graphs.new_edge(g, a, b, &mut tm).unwrap();
//! let reaches = graphs.reach(g, a, b, &mut tm).unwrap();
//! graphs.acyclic(g, &mut tm).unwrap();
//! let mut solver = Solver::new();
//! solver.register_graph(graphs, &mut tm).unwrap();
//! solver.assert(reaches, &mut tm); // a must reach b
//! assert_eq!(solver.check(&mut tm), nixie_solver::SolverResult::Sat);
//! ```

pub mod proof;

use crate::prelude::*;
use crate::user_propagator::{Consequence, PropagatorContext, PropagatorResult, UserPropagator};
use nixie_core::ast::{TermId, TermManager};
pub use proof::{CutCache, GraphCertificate, GraphProofError, GraphRule, GraphStatement};
#[cfg(feature = "std")]
pub use proof::{cut_reuse_counts, reset_cut_reuse_counts};

/// Invalid graph construction (rejected before installing any constraint).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphError(pub &'static str);

impl core::fmt::Display for GraphError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.0)
    }
}
impl core::error::Error for GraphError {}

/// A vertex in one graph's fixed finite universe. Indices are handed out
/// consecutively by [`GraphModel::add_vertex`] and are local to their graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VertexId(u32);

impl VertexId {
    /// The vertex with index `index` (zero-based). Only indices below the
    /// owning graph's vertex count are meaningful; all APIs validate them.
    #[must_use]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The vertex's zero-based index.
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// Handle to one graph inside a [`GraphModel`]. Obtained from
/// [`GraphModel::new_graph`]; the zero-based index is addressable via
/// [`GraphHandle::new`] for serialization-style tooling.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GraphHandle(usize);

impl GraphHandle {
    /// The graph with zero-based index `index`. Only indices below the
    /// owning model's graph count are meaningful; all APIs validate them.
    #[must_use]
    pub const fn new(index: usize) -> Self {
        Self(index)
    }

    /// The handle's zero-based index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0
    }
}

/// Assignment state of one edge term.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EdgeValue {
    /// Edge term fixed true.
    True,
    /// Edge term fixed false.
    False,
    /// Edge term not yet fixed.
    Unknown,
}

/// Whether an edge in this state belongs to a view: the forced view keeps
/// true edges; the possible view keeps everything but false edges.
fn in_view(value: EdgeValue, forced: bool) -> bool {
    match value {
        EdgeValue::True => true,
        EdgeValue::False => false,
        EdgeValue::Unknown => !forced,
    }
}

/// One edge: ordered pair plus its Boolean presence term.
struct EdgeSpec {
    from: VertexId,
    to: VertexId,
    atom: TermId,
    negation: TermId,
}

/// One reified reachability atom.
struct ReachSpec {
    from: VertexId,
    to: VertexId,
    atom: TermId,
    negation: TermId,
}

/// One graph's vertices, edges and constraints.
struct GraphSpec {
    vertices: usize,
    edges: Vec<EdgeSpec>,
    reach: Vec<ReachSpec>,
    /// Acyclicity atom (atom, negation), if requested.
    acyclic: Option<(TermId, TermId)>,
    /// (from, to) -> index into `reach`, so `reach()` is idempotent.
    reach_cache: FxHashMap<(u32, u32), u32>,
}

impl GraphSpec {
    fn new(vertices: usize) -> Self {
        Self {
            vertices,
            edges: Vec::new(),
            reach: Vec::new(),
            acyclic: None,
            reach_cache: FxHashMap::default(),
        }
    }
}

/// Flat CSR adjacency over one view: `offsets[v]..offsets[v+1]` indexes
/// into `neighbours` (the adjacent vertex) and `edges` (the edge index),
/// with each row's entries in edge declaration order. Rebuilt in place
/// (buffers are reused across rebuilds – no per-edge allocations).
#[derive(Default)]
struct Csr {
    offsets: Vec<u32>,
    neighbours: Vec<u32>,
    edges: Vec<u32>,
}

impl Csr {
    /// Build over **every** edge (declaration order within each row),
    /// `incoming` selecting the reverse adjacency (row = destination).
    ///
    /// The possible view is *epoch-static*: it contains all edges, and
    /// queries skip currently-false edges at traversal time (see
    /// [`bfs_skip_false`]). Within an epoch fixations only accumulate
    /// (the manager rejects re-fixation without a pop, and every pop ends
    /// the epoch), so a CSR built once per epoch answers every later
    /// query in that epoch – there is nothing to rebuild.
    fn rebuild_all(&mut self, spec: &GraphSpec, incoming: bool) {
        self.offsets.clear();
        self.offsets.resize(spec.vertices + 1, 0);
        // Pass 1: row sizes.
        for edge in &spec.edges {
            let row = if incoming { edge.to.0 } else { edge.from.0 };
            self.offsets[row as usize + 1] += 1;
        }
        // Prefix sums.
        for v in 0..spec.vertices {
            self.offsets[v + 1] += self.offsets[v];
        }
        let count = spec.edges.len();
        self.neighbours.clear();
        self.neighbours.resize(count, 0);
        self.edges.clear();
        self.edges.resize(count, 0);
        // Pass 2: fill rows through a moving cursor, preserving declaration
        // order within each row (bit-identity with the uncached propagator).
        let mut cursor = self.offsets.clone();
        for (i, edge) in spec.edges.iter().enumerate() {
            let row = if incoming { edge.to.0 } else { edge.from.0 };
            let k = cursor[row as usize] as usize;
            cursor[row as usize] += 1;
            self.neighbours[k] = if incoming { edge.from.0 } else { edge.to.0 };
            self.edges[k] = i as u32;
        }
    }

    /// Rebuild as a flat snapshot of growable rows (same row contents and
    /// order); used only by the occasional forced-view cycle check.
    fn rebuild_from_rows(&mut self, rows: &[Vec<(u32, u32)>], vertices: usize) {
        self.offsets.clear();
        self.offsets.resize(vertices + 1, 0);
        let count: usize = rows.iter().map(|r| r.len()).sum();
        self.neighbours.clear();
        self.neighbours.resize(count, 0);
        self.edges.clear();
        self.edges.resize(count, 0);
        let mut cursor = 0;
        for (v, row) in rows.iter().enumerate() {
            self.offsets[v] = cursor as u32;
            for &(to, edge) in row {
                self.neighbours[cursor] = to;
                self.edges[cursor] = edge;
                cursor += 1;
            }
        }
        if let Some(last) = self.offsets.last_mut() {
            *last = cursor as u32;
        }
    }

    fn row(&self, v: usize) -> Range<usize> {
        let lo = self.offsets.get(v).copied().unwrap_or(0) as usize;
        let hi = self.offsets.get(v + 1).copied().unwrap_or(lo as u32) as usize;
        lo..hi
    }
}

use core::ops::Range;

/// Result of a breadth-first search over one adjacency view. `visited`
/// includes the source itself (the zero-length closure); paths of length
/// ≥ 1 are recovered through `parent_edge` and in-edge tests.
#[derive(Default)]
struct Bfs {
    source: usize,
    visited: Vec<bool>,
    /// Edge index through which each visited vertex (other than the source)
    /// was first reached.
    parent_edge: Vec<Option<u32>>,
}

/// BFS from `source` over growable adjacency rows (the maintained forced
/// view), seeding the source itself.
fn bfs_rows(adj: &[Vec<(u32, u32)>], vertices: usize, source: VertexId) -> Bfs {
    let mut visited = vec![false; vertices];
    let mut parent_edge = vec![None; vertices];
    let s = source.0 as usize;
    let mut queue = Vec::new();
    if s < vertices {
        visited[s] = true;
        queue.push(s);
    }
    let mut head = 0;
    while head < queue.len() {
        let v = queue[head];
        head += 1;
        for &(to, edge) in &adj[v] {
            let t = to as usize;
            if !visited[t] {
                visited[t] = true;
                parent_edge[t] = Some(edge);
                queue.push(t);
            }
        }
    }
    Bfs {
        source: s,
        visited,
        parent_edge,
    }
}

/// BFS from `source` over `adj`, skipping edges whose current value is
/// `False` – i.e. over the exact possible (non-false) view at the time of
/// the call. Traversal order is identical to a BFS over a CSR built with
/// only the non-false edges (rows keep declaration order; skipping false
/// entries preserves the relative order of the rest), so discovery order,
/// visited sets, and parent edges are bit-identical to the rebuilt-CSR
/// design at the moment of computation.
fn bfs_filter(
    adj: &Csr,
    vertices: usize,
    source: VertexId,
    values: &[EdgeValue],
    skip: impl Fn(&[EdgeValue], u32) -> bool,
) -> Bfs {
    let mut visited = vec![false; vertices];
    let mut parent_edge = vec![None; vertices];
    let s = source.0 as usize;
    let mut queue = Vec::new();
    if s < vertices {
        visited[s] = true;
        queue.push(s);
    }
    let mut head = 0;
    while head < queue.len() {
        let v = queue[head];
        head += 1;
        for k in adj.row(v) {
            let edge = adj.edges[k];
            if skip(values, edge) {
                continue;
            }
            let t = adj.neighbours[k] as usize;
            if !visited[t] {
                visited[t] = true;
                parent_edge[t] = Some(edge);
                queue.push(t);
            }
        }
    }
    Bfs {
        source: s,
        visited,
        parent_edge,
    }
}

impl Bfs {
    fn visits(&self, v: VertexId) -> bool {
        self.visited.get(v.0 as usize).copied().unwrap_or(false)
    }

    /// Is `target` reachable from the search source through **at least one**
    /// true edge? For `target` different from the source this is plain
    /// `visited`; for `target == source` it means the source lies on a
    /// cycle of true edges, established by a true in-edge of the source from
    /// a visited vertex (a self-loop is such an in-edge). Only the *forced*
    /// view uses this; negative reasoning uses [`Backward::possible_reaches`]
    /// over the backward closure instead.
    fn reaches_forced(&self, spec: &GraphSpec, values: &[EdgeValue], target: VertexId) -> bool {
        if !self.visits(target) {
            return false;
        }
        if target.0 as usize != self.source {
            return true;
        }
        spec.edges
            .iter()
            .enumerate()
            .any(|(i, e)| e.to == target && self.visits(e.from) && values[i] == EdgeValue::True)
    }

    /// Edge indices of the witnessed `source ->+ target` walk in the
    /// **forced** view (the certificate counterpart of [`Self::path_atoms`];
    /// indices, not atoms, so no deduplication – a walk repeats an edge
    /// only under a shared guard, which is exactly what it witnessed).
    fn path_witness_edges(
        &self,
        spec: &GraphSpec,
        values: &[EdgeValue],
        target: VertexId,
    ) -> Option<Vec<u32>> {
        let source = VertexId(self.source as u32);
        let mut walked = Vec::new();
        if target == source {
            for (i, edge) in spec.edges.iter().enumerate() {
                if edge.to == target && self.visits(edge.from) && values[i] == EdgeValue::True {
                    walked.push(i as u32);
                    let mut x = edge.from;
                    while x != source {
                        let e = self.parent_edge[x.0 as usize]?; // parent walk
                        walked.push(e);
                        x = spec.edges[e as usize].from;
                    }
                    // Collected as [closing, parents target->source]; the
                    // certified walk starts at `source`, follows the
                    // parents forward, then closes with edge `i`.
                    walked.reverse();
                    return Some(walked);
                }
            }
            return None;
        }
        let mut x = target;
        while x != source {
            let e = self.parent_edge[x.0 as usize]?;
            walked.push(e);
            x = spec.edges[e as usize].from;
        }
        walked.reverse(); // collected target->source; certify source->target
        Some(walked)
    }

    /// Edge atoms of the witnessed path `source ->+ target` in the **forced**
    /// view (every emitted edge is currently true), deduplicated in path
    /// order – a shared guard naming several path edges appears once (a
    /// conjunction does not gain strength from repetition). Returns `None`
    /// if the path invariant does not hold; callers treat that as fail-closed.
    fn path_atoms(
        &self,
        spec: &GraphSpec,
        values: &[EdgeValue],
        target: VertexId,
    ) -> Option<Vec<TermId>> {
        let source = VertexId(self.source as u32);
        let mut atoms = Vec::new();
        let push = |atoms: &mut Vec<TermId>, atom: TermId| {
            if !atoms.contains(&atom) {
                atoms.push(atom);
            }
        };
        if target == source {
            // A cycle through the source: close it with any *true* in-edge
            // of the source from a visited vertex, then walk parents back.
            for (i, edge) in spec.edges.iter().enumerate() {
                if edge.to == target && self.visits(edge.from) && values[i] == EdgeValue::True {
                    push(&mut atoms, edge.atom);
                    let mut x = edge.from;
                    while x != source {
                        let e = self.parent_edge[x.0 as usize]?;
                        push(&mut atoms, spec.edges[e as usize].atom);
                        x = spec.edges[e as usize].from;
                    }
                    return Some(atoms);
                }
            }
            return None;
        }
        // Ordinary path: walk parents from `target` back to the source.
        let mut x = target;
        while x != source {
            let e = self.parent_edge[x.0 as usize]?;
            push(&mut atoms, spec.edges[e as usize].atom);
            x = spec.edges[e as usize].from;
        }
        Some(atoms)
    }
}

/// Diagnosis counters for the propagator's maintenance paths, read by the
/// GNF driver when `STATS=1` (scaling investigations). Plain atomics; the
/// enum indexes the array.
#[derive(Clone, Copy)]
pub enum TraceKind {
    /// `UserPropagator::pop` calls (per level, not per backtrack).
    Pops,
    /// Full-cache invalidations (a pop's retraction cascade).
    Invalidations,
    /// Full manager re-reads executed by a run.
    FullRereads,
    /// True-edge events applied.
    EventsTrue,
    /// False-edge events applied.
    EventsFalse,
    /// Backward-closure memos dropped (witness died and repair failed).
    WitnessDrops,
    /// Possible-cycle memos dropped.
    CycleMemoDrops,
    /// Backward closures (re)built from scratch.
    ClosureRebuilds,
    /// Consequences emitted with a `Path` witness.
    EmitPath,
    /// Consequences emitted with a `Cut` witness.
    EmitCut,
    /// Consequences emitted with a `Cycle` witness.
    EmitCycle,
    /// Consequences emitted with a `TopoOrder` witness.
    EmitTopo,
    /// Consequences emitted with a `NoCycleThrough` witness.
    EmitNoCycle,
    /// Sentinel: the number of counter kinds.
    KindCount,
}
/// The diagnosis counters themselves (see [`TraceKind`]); the GNF driver
/// prints them under `STATS=1`.
pub static TRACE: [core::sync::atomic::AtomicU64; TraceKind::KindCount as usize] =
    [const { core::sync::atomic::AtomicU64::new(0) }; TraceKind::KindCount as usize];

/// Bump a [`TraceKind`] counter.
pub fn trace_bump(kind: TraceKind) {
    use core::sync::atomic::Ordering;
    TRACE[kind as usize].fetch_add(1, Ordering::Relaxed);
}

/// Negative ("possible") reachability over the backward closure, following
/// MonoSAT's `buildNonReachReason`: `seen` is the set of vertices that can
/// reach the target through possible edges (paths of length ≥ 0).
///
/// `witness` is the BFS parent edge of each member from the closure's
/// construction: for every `v ∈ seen \ {target}` it names one out-edge of
/// `v` that begins a genuine, simple path to the target through *current*
/// non-false edges – while the closure survives, no disabled edge has ever
/// matched a member's witness (a match drops the whole memo), so every
/// witness path stays valid. This makes "does disabling edge `e` shrink
/// this closure?" an O(1) check for the dominant case: `e = (a→b)` can
/// only endanger member `a` when `witness[a] == e` (a witness path is
/// simple, so no other member's path uses `e`; and every edge of `a`'s
/// path except its witness has a different tail).
#[derive(Default)]
struct Backward {
    target: usize,
    seen: Vec<bool>,
    witness: Vec<Option<u32>>,
    /// Lazily materialized complement of `seen` as a packed membership
    /// bitmap (the cut witness), shared by every `Cut` rule this memo
    /// emits while it survives – building it per emission cost an
    /// O(vertices) scan per consequence.
    closed: Option<Arc<[u64]>>,
}

/// The ≥1-step forward closure of `source` over non-false edges: every
/// vertex reachable through at least one non-refuted edge. `None` entries
/// of `values` are treated as present (the possible view).
fn forward_ge1_set(
    possible_out: &Csr,
    vertices: usize,
    source: VertexId,
    values: &[EdgeValue],
) -> Vec<u32> {
    let mut seen = vec![false; vertices];
    let mut queue = Vec::new();
    for k in possible_out.row(source.0 as usize) {
        let edge = possible_out.edges[k];
        if values[edge as usize] == EdgeValue::False {
            continue;
        }
        let to = possible_out.neighbours[k];
        if !seen[to as usize] {
            seen[to as usize] = true;
            queue.push(to);
        }
    }
    let mut head = 0;
    while let Some(&v) = queue.get(head) {
        head += 1;
        for k in possible_out.row(v as usize) {
            let edge = possible_out.edges[k];
            if values[edge as usize] == EdgeValue::False {
                continue;
            }
            let to = possible_out.neighbours[k];
            if !seen[to as usize] {
                seen[to as usize] = true;
                queue.push(to);
            }
        }
    }
    (0..vertices)
        .filter(|v| seen[*v])
        .map(|v| v as u32)
        .collect()
}

/// T-form self-pair reasons: every **false** edge whose tail lies in
/// `t_set ∪ {v}` (the edges that could leave the no-cycle region),
/// deduplicated. Together with the `NoCycleThrough { v, closed: t_set }`
/// witness these form the valid lemma `premises ⇒ ¬reach(v, v)` (a cycle
/// through `v` would have to leave `closed ∪ {v}`, and every premise-
/// compatible such edge is false).
/// A topological order of the subgraph of non-false edges (Kahn's
/// algorithm; `None` when that subgraph is cyclic – the caller then does
/// not have an acyclicity witness).
fn nonfalse_topo_order(
    spec: &GraphSpec,
    values: &[EdgeValue],
    vertices: usize,
) -> Option<Vec<u32>> {
    let mut indegree = vec![0usize; vertices];
    let mut outgoing: Vec<Vec<u32>> = vec![Vec::new(); vertices];
    for (i, edge) in spec.edges.iter().enumerate() {
        if values[i] != EdgeValue::False {
            outgoing[edge.from.0 as usize].push(edge.to.0);
            indegree[edge.to.0 as usize] += 1;
        }
    }
    let mut queue: Vec<u32> = (0..vertices)
        .filter(|&v| indegree[v] == 0)
        .map(|v| v as u32)
        .collect();
    let mut order = Vec::with_capacity(vertices);
    let mut head = 0;
    while let Some(&v) = queue.get(head) {
        head += 1;
        order.push(v);
        for &w in &outgoing[v as usize] {
            indegree[w as usize] -= 1;
            if indegree[w as usize] == 0 {
                queue.push(w);
            }
        }
    }
    (order.len() == vertices).then_some(order)
}

fn ge1_leaving_negations(
    spec: &GraphSpec,
    values: &[EdgeValue],
    t_set: &[u32],
    v: u32,
) -> Vec<TermId> {
    let in_region = |x: u32| x == v || t_set.contains(&x);
    let mut seen = FxHashSet::default();
    let mut reasons = Vec::new();
    for (i, edge) in spec.edges.iter().enumerate() {
        if in_region(edge.from.0) && values[i] == EdgeValue::False {
            let negation = edge.negation;
            if seen.insert(negation) {
                reasons.push(negation);
            }
        }
    }
    reasons
}

/// Pack a membership bitmap of `members` over `vertices` bits (the
/// NoCycleThrough emission path; `forward_ge1_set` yields distinct
/// members, so no dedup is needed).
fn bits_from_members(vertices: usize, members: &[u32]) -> Arc<[u64]> {
    let mut bits = vec![0u64; vertices.div_ceil(64)];
    for &v in members {
        debug_assert!((v as usize) < vertices);
        if (v as usize) < vertices {
            bits[v as usize / 64] |= 1 << (v % 64);
        }
    }
    bits.into()
}

fn backward_seen(
    possible_in: &Csr,
    vertices: usize,
    target: VertexId,
    values: &[EdgeValue],
) -> Backward {
    trace_bump(TraceKind::ClosureRebuilds);
    let search = bfs_filter(possible_in, vertices, target, values, |values, edge| {
        values[edge as usize] == EdgeValue::False
    });
    Backward {
        target: search.source,
        seen: search.visited,
        witness: search.parent_edge,
        closed: None,
    }
}

/// Memoized forced-view BFS by source vertex, filling the slot lazily and
/// registering it in the live list (see [`ViewCache::forced_live`]).
fn memo_forced<'a>(
    forced_searches: &'a mut [Option<Bfs>],
    forced_live: &mut Vec<u32>,
    forced_rows: &[Vec<(u32, u32)>],
    vertices: usize,
    source: VertexId,
) -> Option<&'a mut Bfs> {
    let slot = forced_searches.get_mut(source.0 as usize)?;
    if slot.is_none() {
        *slot = Some(bfs_rows(forced_rows, vertices, source));
        forced_live.push(source.0);
    }
    slot.as_mut()
}

/// Memoized possible-view backward closure by target vertex, filling the
/// slot lazily and registering it in the live list (see
/// [`ViewCache::backward_live`]).
fn memo_backward<'a>(
    backward_searches: &'a mut [Option<Backward>],
    backward_live: &mut Vec<u32>,
    possible_in: &Csr,
    vertices: usize,
    target: VertexId,
    values: &[EdgeValue],
) -> Option<&'a mut Backward> {
    let slot = backward_searches.get_mut(target.0 as usize)?;
    if slot.is_none() {
        *slot = Some(backward_seen(possible_in, vertices, target, values));
        backward_live.push(target.0);
    }
    slot.as_mut()
}

impl Backward {
    fn sees(&self, v: VertexId) -> bool {
        self.seen.get(v.0 as usize).copied().unwrap_or(false)
    }

    /// Re-attach member `a` after its witness edge died: scan `a`'s other
    /// out-edges (declaration order) for a surviving edge into a closure
    /// member whose own witness path does not pass through `a` – the
    /// cycle-grounding condition, checked by walking the candidate's
    /// witness chain toward the target (the chains form a tree rooted at
    /// the target, bounded by its depth). On success `a`'s new witness
    /// path is a genuine, simple, all-surviving path, so the closure set
    /// is provably unchanged and no recompute is owed. Returns false when
    /// no candidate qualifies (a genuine shrink – the caller drops the
    /// memo and the next query rebuilds it exactly).
    ///
    /// This is the Italiano-style localized repair that keeps dense graphs
    /// at O(out-degree) per disabled edge instead of an O(V+E) closure
    /// rebuild: at scale the witness-match rate is ~1.5 % of false events,
    /// and each full rebuild (≈3 M instructions at n=500) dominated the
    /// solve.
    fn repair_witness(
        &mut self,
        spec: &GraphSpec,
        possible_out: &Csr,
        values: &[EdgeValue],
        a: usize,
        dead_edge: u32,
    ) -> bool {
        let vertices = self.seen.len();
        for k in possible_out.row(a) {
            let candidate = possible_out.edges[k];
            if candidate == dead_edge || values[candidate as usize] == EdgeValue::False {
                continue;
            }
            let w = possible_out.neighbours[k] as usize;
            if w == a || w >= vertices || !self.seen[w] {
                continue;
            }
            // Grounding: w's witness chain must not pass through `a`
            // (a chain through `a` would make `a`'s new path circular).
            // The chain terminates at the target (the tree root); a step
            // cap bounds a corrupt-state walk and fails closed.
            let mut cur = w;
            let mut steps = 0usize;
            let mut grounded = true;
            while cur != self.target {
                if cur == a {
                    grounded = false;
                    break;
                }
                let Some(edge) = self.witness.get(cur).copied().flatten() else {
                    // A member without a witness that is not the target:
                    // structurally impossible in a consistent memo; treat
                    // as ungrounded (fail closed to the drop path).
                    grounded = false;
                    break;
                };
                cur = spec.edges[edge as usize].to.0 as usize;
                steps += 1;
                if steps > vertices {
                    grounded = false;
                    break;
                }
            }
            if grounded {
                self.witness[a] = Some(candidate);
                return true;
            }
        }
        false
    }

    /// Can `u` reach the target through at least one possible edge? For
    /// `u != target` this is `u ∈ seen`; for `u == target` a possible cycle
    /// must exist: some possible out-edge of `u` whose head lies in the
    /// backward closure of `u` (a self-loop included).
    fn possible_reaches(&self, spec: &GraphSpec, values: &[EdgeValue], u: VertexId) -> bool {
        if u.0 as usize == self.target {
            return spec
                .edges
                .iter()
                .enumerate()
                .any(|(i, e)| e.from == u && self.sees(e.to) && in_view(values[i], false));
        }
        self.sees(u)
    }

    /// The **cut witness**: the complement of the backward closure – the
    /// set of vertices that cannot reach the target through non-refuted
    /// edges. It contains the source, excludes the target, and every
    /// premise-refuted crossing edge is exactly an edge of the cut.
    /// Carried as a packed membership bitmap and materialized once per
    /// memo lifetime (the emission rate of cut rules over one closure
    /// made per-emission O(vertices) collection measurable): the packing
    /// walks `seen` once – no member scan, no per-check fill on the
    /// certificate side.
    fn cut_bits(&mut self) -> Arc<[u64]> {
        if let Some(bits) = &self.closed {
            return Arc::clone(bits);
        }
        let words = self.seen.len().div_ceil(64);
        let mut bits = Vec::with_capacity(words);
        for w in 0..words {
            let mut word: u64 = 0;
            for b in 0..64 {
                let i = w * 64 + b;
                if i < self.seen.len() && !self.seen[i] {
                    word |= 1 << b;
                }
            }
            bits.push(word);
        }
        let bits: Arc<[u64]> = bits.into();
        self.closed.get_or_insert_with(|| Arc::clone(&bits));
        bits
    }

    /// Signed reasons that the source cannot reach the target through
    /// possible edges: **every false edge into the backward closure** of
    /// the target (MonoSAT's cut; non-false edges into the closure are the
    /// closure's own possible edges and are not part of the cut), deduped –
    /// a shared guard naming several cut edges contributes one negation.
    /// The implication these reasons justify is valid for *arbitrary* graphs,
    /// not only completions of the current state – which is what learned
    /// clauses require: any path (for a self-pair, any cycle) from the
    /// source to the target whose edges into the closure are not among
    /// these reasons consists entirely of possible edges, which would place
    /// the source in the closure and contradict the refutation. Every
    /// emitted edge is currently false, so its negation is a true literal.
    /// An empty cut means the refutation is unconditional over the whole
    /// fixed edge universe.
    ///
    /// Edge-index order is load-bearing: the emitted sequence feeds the
    /// learned clause, so a faster reordering would perturb the search
    /// trajectory. (Iterating a per-epoch false-edge list sorted back to
    /// index order per emission was measured slower than this scan – the
    /// sort costs more than the non-false edges it skips.)
    fn cut_negations(&self, spec: &GraphSpec, values: &[EdgeValue]) -> Vec<TermId> {
        let mut reasons = Vec::new();
        for (i, value) in values.iter().enumerate() {
            if *value != EdgeValue::False {
                continue;
            }
            let edge = &spec.edges[i];
            if self.sees(edge.to) && !reasons.contains(&edge.negation) {
                reasons.push(edge.negation);
            }
        }
        reasons
    }
}

/// Derived-state cache for one graph's two views (forced and possible);
/// see the field docs for the maintenance scheme of each side.
impl ViewCache {
    /// Size the per-vertex tables for a graph with `vertices` vertices and
    /// `edges` edges; everything starts invalid/empty.
    fn sized(vertices: usize, edges: usize) -> Self {
        Self {
            forced_valid: false,
            values: vec![EdgeValue::Unknown; edges],
            forced_rows: vec![Vec::new(); vertices],
            forced_searches: (0..vertices).map(|_| None).collect(),
            forced_live: Vec::new(),
            forced_cycle: None,
            possible_dirty: true,
            possible_out: Csr::default(),
            possible_in: Csr::default(),
            backward_searches: (0..vertices).map(|_| None).collect(),
            backward_live: Vec::new(),
            possible_cycle: None,
            pending: Vec::new(),
        }
    }

    /// Full invalidation (backtrack/reset): the next run re-reads the
    /// manager from scratch. The all-edges CSRs are value-independent and
    /// stay built (see `possible_dirty`); every memoized derived structure
    /// is dropped at the re-read through the live lists.
    fn invalidate(&mut self) {
        trace_bump(TraceKind::Invalidations);
        self.forced_valid = false;
        self.pending.clear();
    }

    /// Apply one edge event to the maintained state. Must only be called
    /// while `forced_valid`. A true addition appends the adjacency row and
    /// merges every memoized search whose reachable set can grow. A false
    /// assignment leaves the possible-side structures alone and instead
    /// drops exactly the memos the disabled edge can affect (see the
    /// matching block); everything else stays exact.
    fn apply_edge_event(&mut self, spec: &GraphSpec, edge: u32, value: EdgeValue) {
        let i = edge as usize;
        let previous = self.values[i];
        if previous == value {
            return;
        }
        self.values[i] = value;
        if previous == EdgeValue::True && value != EdgeValue::True {
            // Unreachable under the manager invariant (no re-fixation
            // without a pop, and every pop ends the epoch). Fail closed to
            // a full re-read rather than corrupt the grow-only forced view.
            self.invalidate();
            return;
        }
        let e = &spec.edges[i];
        if value == EdgeValue::True {
            self.forced_rows[e.from.0 as usize].push((e.to.0, edge));
            self.forced_cycle = None;
            self.merge_new_edge(spec, e.from, e.to, edge);
        } else if value == EdgeValue::False {
            trace_bump(TraceKind::EventsFalse);
            // A disabled edge e = (a -> b) can shrink a memoized backward
            // closure C_t only through member `a` (a witness path is
            // simple: no other member's path can use e, whose tail is a;
            // and if b ∉ C_t the edge contributed no path at all). Given
            // b ∈ C_t, the closure is provably **unchanged** exactly when
            // a still reaches t without e – and a's witness edge (see
            // [`Backward`]) certifies that in O(1) whenever it is not e
            // itself: the witness path is built of surviving edges and
            // begins with that edge, so it never touches e. Only a
            // witness match pays the memo drop and the lazy recompute on
            // the next query. A memoized possible cycle dies only if it
            // uses this edge; a memoized cycle *absence* is stable under
            // shrinking.
            //
            // Only *live* memos are visited (see `backward_live`): the
            // slot array spans every vertex, and scanning all of them per
            // false event was O(vertices) per event – the dominant cost
            // of FSM-scale product graphs.
            let mut live = core::mem::take(&mut self.backward_live);
            let mut kept = 0;
            for read in 0..live.len() {
                let target = live[read];
                let drop = match self.backward_searches[target as usize].as_mut() {
                    Some(backward)
                        if {
                            backward.sees(e.to) && backward.witness[e.from.0 as usize] == Some(edge)
                        } =>
                    {
                        // Try the localized repair first: in a dense
                        // graph the tail almost always has another
                        // surviving edge into the closure, and a
                        // grounded re-attachment keeps the memo
                        // exactly valid without any recompute. Only a
                        // genuine shrink drops it.
                        !backward.repair_witness(
                            spec,
                            &self.possible_out,
                            &self.values,
                            e.from.0 as usize,
                            edge,
                        )
                    }
                    _ => false,
                };
                if drop {
                    trace_bump(TraceKind::WitnessDrops);
                    self.backward_searches[target as usize] = None;
                } else {
                    live[kept] = target;
                    kept += 1;
                }
            }
            live.truncate(kept);
            self.backward_live = live;
            if let Some(Some(cycle)) = &self.possible_cycle
                && cycle.contains(&edge)
            {
                trace_bump(TraceKind::CycleMemoDrops);
                self.possible_cycle = None;
            }
        }
    }

    /// Merge one added true edge `(from -> to, idx)` into every memoized
    /// forced-view BFS tree whose reachable set gains vertices. Merged
    /// trees remain genuine trees of the current forced graph: every
    /// parent edge is real, so extracted paths stay valid justifications.
    /// Only *live* trees are visited (see `forced_live`): iterating the
    /// whole slot array was O(vertices) per true event.
    fn merge_new_edge(&mut self, spec: &GraphSpec, from: VertexId, to: VertexId, idx: u32) {
        let u = from.0 as usize;
        let v = to.0 as usize;
        for i in 0..self.forced_live.len() {
            let source = self.forced_live[i] as usize;
            let Some(tree) = self.forced_searches[source].as_mut() else {
                continue;
            };
            if tree.visited[u] && !tree.visited[v] {
                // Discover everything newly reachable through the edge.
                tree.visited[v] = true;
                tree.parent_edge[v] = Some(idx);
                let mut queue = vec![v];
                let mut head = 0;
                while head < queue.len() {
                    let x = queue[head];
                    head += 1;
                    for &(y, e) in &self.forced_rows[x] {
                        let t = y as usize;
                        if !tree.visited[t] {
                            tree.visited[t] = true;
                            tree.parent_edge[t] = Some(e);
                            queue.push(t);
                        }
                    }
                }
            }
        }
        let _ = spec;
    }
}

struct ViewCache {
    /// **Incrementally maintained forced view.** `forced_valid` is false
    /// until the first full read; afterwards the per-edge values and the
    /// growable adjacency rows are updated from `(term, value)` events in
    /// O(1) per event, and memoized BFS trees are *merged* (not recomputed)
    /// when an added edge extends a source's reachable set. A backtrack
    /// (`UserPropagator::pop`) clears `forced_valid`: the next run re-reads
    /// everything from the manager. While valid, the derived state is
    /// exactly a function of the manager's current fixations – the same
    /// fixations the full read would observe.
    forced_valid: bool,
    /// Per-edge assignment state derived from events.
    values: Vec<EdgeValue>,
    /// Growable per-vertex rows of (neighbour, edge index) over true edges,
    /// in edge declaration order within each row.
    forced_rows: Vec<Vec<(u32, u32)>>,
    /// Forced-view BFS by source vertex (maintained by merges).
    forced_searches: Vec<Option<Bfs>>,
    /// Sources whose `forced_searches` slot is `Some` – event handling
    /// visits memos through this list, never by scanning the slot array
    /// (an empty slot is the common case at FSM product scale, where the
    /// array spans every (state, position) vertex).
    forced_live: Vec<u32>,
    /// `find_cycle` over the forced view (`Some(None)` = computed, acyclic).
    /// Any true-edge addition invalidates it.
    forced_cycle: Option<Option<Vec<u32>>>,
    /// **Epoch-static possible view.** `possible_dirty` marks the CSRs
    /// as not yet built; the first needing run builds the all-edges CSRs
    /// **once ever** – their contents are value-independent (every edge
    /// of the declaration), so a backtrack epoch has nothing to rebuild –
    /// and clears the possible-side memos. False-edge events never rebuild
    /// anything: queries run as skip-false traversals over the static CSR,
    /// and each memo is dropped precisely when a disabled edge can affect
    /// it (see [`ViewCache::apply_edge_event`]), so every answer a query
    /// returns is **exact** for the current fixation state – the contract
    /// the exhaustive oracles pin (eager conflict detection and determined
    /// propagation, not just eventual detection). The all-fixed gate at
    /// the end of [`GraphModel::run_graph`] re-verifies the `Sat`
    /// certificate as defense in depth.
    possible_dirty: bool,
    /// All-edges forward CSR (serves the possible-cycle search).
    possible_out: Csr,
    /// All-edges reverse CSR (serves the backward closures).
    possible_in: Csr,
    /// Possible-view backward BFS by target vertex, each with its BFS
    /// witness edges (see [`Backward`]). A disabled edge drops the memo
    /// only when it matches a member's witness (O(1) check); untouched
    /// memos stay exactly valid.
    backward_searches: Vec<Option<Backward>>,
    /// Targets whose `backward_searches` slot is `Some` – the event-time
    /// witness check visits exactly these (see `forced_live`).
    backward_live: Vec<u32>,
    /// `find_cycle` over the possible view; recomputed exactly after a
    /// disabled edge on the memoized cycle. A memoized cycle *absence*
    /// is stable under shrinking and never needs recomputation within
    /// the epoch.
    possible_cycle: Option<Option<Vec<u32>>>,
    /// Edge events waiting to be applied at the next run:
    /// (edge index, new value).
    pending: Vec<(u32, EdgeValue)>,
}

/// Iterative DFS cycle search over one adjacency view. Returns the edge
/// indices of a directed cycle, if one exists. Explicit heap stack: no
/// native recursion over user-controlled graphs.
fn find_cycle(adj: &Csr, vertices: usize) -> Option<Vec<u32>> {
    find_cycle_filter(adj, vertices, &[], |_, _| false)
}

/// Iterative DFS cycle search as [`find_cycle`], skipping edges for which
/// `skip` holds – used over the epoch-static all-edges CSR to search the
/// exact possible (non-false) view without materializing it. Cycle choice
/// is bit-identical to a search over the filtered CSR.
fn find_cycle_filter(
    adj: &Csr,
    vertices: usize,
    values: &[EdgeValue],
    skip: impl Fn(&[EdgeValue], u32) -> bool,
) -> Option<Vec<u32>> {
    // colors: 0 = white (unvisited), 1 = gray (on the DFS path), 2 = black.
    let mut color = vec![0u8; vertices];
    let mut parent_edge = vec![None::<u32>; vertices];
    for start in 0..vertices {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        // Stack of (vertex, next adjacency position); the frames are exactly
        // the gray vertices, so a back edge to a gray vertex closes a cycle
        // along the stack.
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some(&mut (v, ref mut next)) = stack.last_mut() {
            let row = adj.row(v);
            let Some(k) = row
                .clone()
                .skip(*next)
                .find(|&k| !skip(values, adj.edges[k]))
            else {
                color[v] = 2;
                stack.pop();
                continue;
            };
            let advance = k + 1 - row.start;
            let to = adj.neighbours[k];
            let edge = adj.edges[k];
            *next = advance;
            let t = to as usize;
            match color[t] {
                0 => {
                    color[t] = 1;
                    parent_edge[t] = Some(edge);
                    stack.push((t, 0));
                }
                1 => {
                    // Back edge `v -> t` with `t` gray: the cycle is
                    // t ->+ v -> t along the stack frames after `t`. Every
                    // frame beyond `t` was discovered through its parent
                    // edge, which is exactly the path edge into it.
                    let mut cycle = vec![edge];
                    if let Some(pos) = stack.iter().position(|&(x, _)| x == t) {
                        for &(x, _) in &stack[pos + 1..] {
                            if let Some(e) = parent_edge[x] {
                                cycle.push(e);
                            }
                        }
                    }
                    return Some(cycle);
                }
                _ => {}
            }
        }
    }
    None
}

/// A consequence over one graph's literals, carrying that graph's
/// certificate – statement identity plus the structural witness the
/// emitter's own search produced (a path walk, the closed set of a cut,
/// a cycle, or the all-refuted form). Checking is linear in the witness.
/// The statement Arc is cloned before any mutable cache borrow.
fn certified_consequence(
    statement: &Option<Arc<GraphStatement>>,
    rule: GraphRule,
    term: TermId,
    reasons: Vec<TermId>,
) -> Consequence {
    trace_bump(match &rule {
        GraphRule::Path { .. } => TraceKind::EmitPath,
        GraphRule::Cut { .. } => TraceKind::EmitCut,
        GraphRule::Cycle { .. } => TraceKind::EmitCycle,
        GraphRule::TopoOrder { .. } => TraceKind::EmitTopo,
        GraphRule::NoCycleThrough { .. } => TraceKind::EmitNoCycle,
    });
    let mut consequence = Consequence::new(term, reasons);
    consequence.graph_certificate = statement
        .as_ref()
        .map(|statement| GraphCertificate::new((**statement).clone(), rule));
    consequence
}

/// Per-instance salt for minted atom names, so two models over one term
/// manager never silently share atoms through name interning.
fn next_model_uid() -> u64 {
    static COUNTER: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
    COUNTER.fetch_add(1, core::sync::atomic::Ordering::Relaxed)
}

/// A collection of finite directed graphs with reified reachability and
/// acyclicity constraints, installable with `Solver::register_graph`.
///
/// Construct the model before registering it; handles are local to one model.
/// The model itself becomes the propagator, so all constraints must be
/// declared before `into_propagator`/`register_graph`. Atoms minted by
/// `new_edge`/`reach`/`acyclic` carry a per-model unique salt, so several
/// models over one term manager stay disjoint; user-supplied edge terms may
/// deliberately be shared – the same term can name any number of edges
/// (parallel edges, product-unfolding positions, distinct graphs), every
/// one present exactly when the term is true – so a shared guard keeps one
/// meaning everywhere it appears.
pub struct GraphModel {
    /// The experiment switches the owner handed at construction (ADR 0028).
    knobs: crate::knobs::Knobs,
    uid: u64,
    graphs: Vec<GraphSpec>,
    /// Lazily built immutable statements (identity anchors for graph
    /// certificates); invalidated per graph by any later declaration.
    proof_statements: Vec<Option<Arc<GraphStatement>>>,
    /// One incrementally maintained cache per graph (see [`ViewCache`]).
    caches: Vec<ViewCache>,
    /// Edge atom -> every (graph index, edge index) it guards, for O(1)
    /// event routing. A term may guard **several** edges: a guard shared
    /// across parallel edges, product-unfolding positions or distinct graphs
    /// keeps one meaning (all its edges live and die together), so a fixation
    /// event fans out to every edge it names.
    edge_index: FxHashMap<TermId, Vec<(u32, u32)>>,
    /// The witness of the most recent `Unsat` returned per graph (read by
    /// `run` immediately after when wrapping the conflict as a queued
    /// consequence; overwritten on every conflicting run).
    conflict_rules: Vec<Option<GraphRule>>,
    /// Every term used as an edge atom (across graphs), for uniqueness.
    edge_terms: FxHashSet<TermId>,
    /// Terms created by this model (reach/acyclicity atoms), which edge
    /// declarations must not shadow.
    system_terms: FxHashSet<TermId>,
    /// Last-known fixation state of each graph's reach atoms, refreshed
    /// by every run's atom scan (the `decide` hook reads it between runs;
    /// a stale proposal is filtered by the search layer, which skips
    /// assigned literals).
    reach_atom_fixed: Vec<Vec<Option<bool>>>,
    true_term: TermId,
    false_term: TermId,
}

impl core::fmt::Debug for GraphModel {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("GraphModel")
            .field("graphs", &self.graphs.len())
            .field("edges", &self.edge_terms.len())
            .field("atoms", &self.system_terms.len())
            .finish()
    }
}

impl GraphModel {
    /// Start a graph model using the same term manager as the SMT solver.
    pub fn new(tm: &TermManager) -> Self {
        Self::with_knobs(tm, crate::knobs::Knobs::default())
    }

    /// Start a graph model carrying the experiment switches its owner
    /// configured (ADR 0028): `NIXIE_GRAPH_DECIDE`'s proposal arm is the
    /// model's own, so two models in one process propose differently.
    #[must_use]
    pub fn with_knobs(tm: &TermManager, knobs: crate::knobs::Knobs) -> Self {
        Self {
            knobs,
            uid: next_model_uid(),
            graphs: Vec::new(),
            proof_statements: Vec::new(),
            caches: Vec::new(),
            edge_index: FxHashMap::default(),
            conflict_rules: Vec::new(),
            edge_terms: FxHashSet::default(),
            system_terms: FxHashSet::default(),
            reach_atom_fixed: Vec::new(),
            true_term: tm.mk_bool(true),
            false_term: tm.mk_bool(false),
        }
    }

    fn graph_mut(&mut self, g: GraphHandle) -> Result<&mut GraphSpec, GraphError> {
        self.graphs
            .get_mut(g.0)
            .ok_or(GraphError("unknown graph handle"))
    }

    fn graph(&self, g: GraphHandle) -> Result<&GraphSpec, GraphError> {
        self.graphs
            .get(g.0)
            .ok_or(GraphError("unknown graph handle"))
    }

    /// Create a new, initially empty graph.
    pub fn new_graph(&mut self) -> GraphHandle {
        self.graphs.push(GraphSpec::new(0));
        self.proof_statements.push(None);
        self.caches.push(ViewCache::sized(0, 0));
        GraphHandle(self.graphs.len() - 1)
    }

    /// Extend graph `g`'s fixed vertex universe by one; returns the new
    /// vertex's index.
    pub fn add_vertex(&mut self, g: GraphHandle) -> Result<VertexId, GraphError> {
        if g.0 >= self.graphs.len() {
            return Err(GraphError("unknown graph handle"));
        }
        let id = VertexId(self.graphs[g.0].vertices as u32);
        self.graphs[g.0].vertices += 1;
        self.invalidate_statement(g);
        // The graph grew: extend the per-vertex tables by one row. The
        // contract requires every vertex before `into_propagator`, so the
        // cache is still pristine here and one appended row is exactly
        // what `ViewCache::sized` at the new size would rebuild – without
        // the O(vertices) re-allocation per added vertex (O(V^2)
        // construction for large universes). A cache that somehow carries
        // derived state falls back to the full re-size.
        if g.0 < self.caches.len() {
            let cache = &mut self.caches[g.0];
            // O(1) pristine test through the live lists (an O(vertices)
            // slot sweep here made vertex addition quadratic – the
            // dominant registration cost of large product graphs).
            let pristine = !cache.forced_valid
                && cache.pending.is_empty()
                && cache.forced_live.is_empty()
                && cache.backward_live.is_empty()
                && cache.forced_cycle.is_none()
                && cache.possible_cycle.is_none();
            if pristine {
                // `values` is edge-indexed and add_vertex adds no edge, so
                // only the per-vertex tables grow by one row.
                cache.forced_rows.push(Vec::new());
                cache.forced_searches.push(None);
                cache.backward_searches.push(None);
            } else {
                let vertices = self.graphs[g.0].vertices;
                let edges = self.graphs[g.0].edges.len();
                *cache = ViewCache::sized(vertices, edges);
            }
        }
        Ok(id)
    }

    /// Add edge `from -> to` with an existing Boolean term as its presence
    /// atom. The term must have Boolean sort, must not be a Boolean
    /// constant, and must not name a graph atom (reach/acyclic) in this
    /// model. The **same term may name several edges** – across parallel
    /// edges, graphs, or any other multiplicity – with one meaning: every
    /// edge it names is present exactly when the term is true (this is the
    /// aliasing the FSM product construction relies on). Returns the atom
    /// for convenience.
    pub fn add_edge(
        &mut self,
        g: GraphHandle,
        from: VertexId,
        to: VertexId,
        atom: TermId,
        tm: &mut TermManager,
    ) -> Result<TermId, GraphError> {
        {
            let spec = self.graph(g)?;
            if from.0 as usize >= spec.vertices || to.0 as usize >= spec.vertices {
                return Err(GraphError("vertex out of range"));
            }
        }
        let node = tm.get(atom).ok_or(GraphError("unknown term"))?;
        if node.sort != tm.sorts.bool_sort {
            return Err(GraphError("edge atoms must have Boolean sort"));
        }
        if matches!(
            node.kind,
            nixie_core::ast::TermKind::True | nixie_core::ast::TermKind::False
        ) {
            return Err(GraphError("edge atoms must not be Boolean constants"));
        }
        if self.system_terms.contains(&atom) {
            return Err(GraphError("edge atom already used by this model"));
        }
        self.edge_terms.insert(atom);
        let negation = tm.mk_not(atom);
        let spec = self.graph_mut(g)?;
        spec.edges.push(EdgeSpec {
            from,
            to,
            atom,
            negation,
        });
        self.invalidate_statement(g);
        Ok(atom)
    }

    /// Add edge `from -> to` with a fresh Boolean variable as its presence
    /// atom and return it.
    pub fn new_edge(
        &mut self,
        g: GraphHandle,
        from: VertexId,
        to: VertexId,
        tm: &mut TermManager,
    ) -> Result<TermId, GraphError> {
        let index = self.graph(g)?.edges.len();
        let atom = tm.mk_var(
            &format!("gm{}_g{}_edge{}_{}_{}", self.uid, g.0, from.0, to.0, index),
            tm.sorts.bool_sort,
        );
        self.add_edge(g, from, to, atom, tm)
    }

    /// Reify reachability `u ->+ v` (paths of length ≥ 1; see the module
    /// docs) with a fresh Boolean atom, or return the existing atom for the
    /// same pair. The atom is *defined* by the graph: the solver must
    /// assign it exactly the reachability value of the final graph.
    pub fn reach(
        &mut self,
        g: GraphHandle,
        u: VertexId,
        v: VertexId,
        tm: &mut TermManager,
    ) -> Result<TermId, GraphError> {
        {
            let spec = self.graph(g)?;
            if u.0 as usize >= spec.vertices || v.0 as usize >= spec.vertices {
                return Err(GraphError("vertex out of range"));
            }
            if let Some(&index) = spec.reach_cache.get(&(u.0, v.0)) {
                return Ok(spec.reach[index as usize].atom);
            }
        }
        let atom = tm.mk_var(
            &format!("gm{}_g{}_reach{}_{}", self.uid, g.0, u.0, v.0),
            tm.sorts.bool_sort,
        );
        let negation = tm.mk_not(atom);
        self.system_terms.insert(atom);
        let spec = self.graph_mut(g)?;
        let index = spec.reach.len() as u32;
        spec.reach.push(ReachSpec {
            from: u,
            to: v,
            atom,
            negation,
        });
        spec.reach_cache.insert((u.0, v.0), index);
        if self.reach_atom_fixed.len() <= g.0 {
            self.reach_atom_fixed.resize(g.0 + 1, Vec::new());
        }
        self.reach_atom_fixed[g.0].push(None);
        self.invalidate_statement(g);
        Ok(atom)
    }

    /// Reify acyclicity of graph `g` with a fresh Boolean atom (true iff the
    /// present-edge subgraph has no directed cycle), or return the existing
    /// atom. Assert the atom to demand a DAG; negate it to demand a cycle.
    pub fn acyclic(&mut self, g: GraphHandle, tm: &mut TermManager) -> Result<TermId, GraphError> {
        if let Some((atom, _)) = self.graph(g)?.acyclic {
            return Ok(atom);
        }
        let atom = tm.mk_var(
            &format!("gm{}_g{}_acyclic", self.uid, g.0),
            tm.sorts.bool_sort,
        );
        let negation = tm.mk_not(atom);
        self.system_terms.insert(atom);
        self.graph_mut(g)?.acyclic = Some((atom, negation));
        self.invalidate_statement(g);
        Ok(atom)
    }

    /// Number of vertices in graph `g`'s fixed universe.
    pub fn num_vertices(&self, g: GraphHandle) -> Result<usize, GraphError> {
        Ok(self.graph(g)?.vertices)
    }

    /// Graph `g`'s edges as `(from, to, atom)` triples, in declaration order.
    pub fn edges(&self, g: GraphHandle) -> Result<Vec<(VertexId, VertexId, TermId)>, GraphError> {
        Ok(self
            .graph(g)?
            .edges
            .iter()
            .map(|e| (e.from, e.to, e.atom))
            .collect())
    }

    /// Graph `g`'s reachability atoms as `(from, to, atom)` triples.
    pub fn reach_atoms(
        &self,
        g: GraphHandle,
    ) -> Result<Vec<(VertexId, VertexId, TermId)>, GraphError> {
        Ok(self
            .graph(g)?
            .reach
            .iter()
            .map(|r| (r.from, r.to, r.atom))
            .collect())
    }

    /// Graph `g`'s acyclicity atom, if declared.
    pub fn acyclic_atom(&self, g: GraphHandle) -> Result<Option<TermId>, GraphError> {
        Ok(self.graph(g)?.acyclic.map(|(atom, _)| atom))
    }

    /// All terms the propagator must watch: edge atoms, reachability atoms
    /// and acyclicity atoms (in no particular order).
    pub fn watches(&self) -> Vec<TermId> {
        let mut watches = Vec::new();
        for spec in &self.graphs {
            watches.extend(spec.edges.iter().map(|e| e.atom));
            watches.extend(spec.reach.iter().map(|r| r.atom));
            if let Some((atom, _)) = spec.acyclic {
                watches.push(atom);
            }
        }
        watches
    }

    /// Drop graph `g`'s built statement (a declaration changed it).
    fn invalidate_statement(&mut self, g: GraphHandle) {
        if let Some(slot) = self.proof_statements.get_mut(g.0) {
            *slot = None;
        }
    }

    /// Build (or return the cached) immutable statement of graph `g`. The
    /// statement freezes the declaration: vertices, every edge's pair and
    /// (atom, negation), the reified reach atoms, and the acyclicity atom.
    /// The `Arc` over the edge list is the statement's identity anchor
    /// (edge lists are append-only before registration).
    fn ensure_statement(&mut self, g: GraphHandle) -> Option<Arc<GraphStatement>> {
        if g.0 >= self.graphs.len() {
            return None;
        }
        if let Some(built) = &self.proof_statements[g.0] {
            return Some(Arc::clone(built));
        }
        let spec = &self.graphs[g.0];
        let edges: Arc<[(u32, u32, TermId, TermId)]> = spec
            .edges
            .iter()
            .map(|e| (e.from.0, e.to.0, e.atom, e.negation))
            .collect();
        let reach: Arc<[(u32, u32, TermId, TermId)]> = spec
            .reach
            .iter()
            .map(|r| (r.from.0, r.to.0, r.atom, r.negation))
            .collect();
        let statement = Arc::new(GraphStatement::new(
            spec.vertices,
            Arc::clone(&edges),
            reach,
            spec.acyclic,
            self.false_term,
        ));
        self.proof_statements[g.0] = Some(Arc::clone(&statement));
        Some(statement)
    }

    /// The immutable statements of all graphs, in declaration order, for
    /// `Solver::register_graph` to retain and authenticate graph
    /// certificates against. Call before `into_propagator` (the same
    /// build serves the propagator's certificate attachments, so the
    /// retained originals and the emitted witnesses always agree).
    pub fn statements(&mut self) -> Vec<GraphStatement> {
        for g in 0..self.graphs.len() {
            self.ensure_statement(GraphHandle(g));
        }
        self.proof_statements
            .iter()
            .flatten()
            .map(|statement| (**statement).clone())
            .collect()
    }

    /// Consume the model into a callback and the watch list for
    /// `Solver::register_user_propagator` (or use `Solver::register_graph`).
    pub fn into_propagator(mut self) -> (Box<dyn UserPropagator>, Vec<TermId>) {
        for g in 0..self.graphs.len() {
            self.ensure_statement(GraphHandle(g));
        }
        let watches = self.watches();
        self.conflict_rules = self.graphs.iter().map(|_| None).collect();
        for (g, spec) in self.graphs.iter().enumerate() {
            for (i, edge) in spec.edges.iter().enumerate() {
                self.edge_index
                    .entry(edge.atom)
                    .or_default()
                    .push((g as u32, i as u32));
            }
        }
        (Box::new(self), watches)
    }

    /// The term manager's Boolean true constant (for tests and oracles).
    pub fn true_term(&self) -> TermId {
        self.true_term
    }

    /// The term manager's Boolean false constant (for tests and oracles).
    pub fn false_term(&self) -> TermId {
        self.false_term
    }

    /// Full theory run: check all graphs against the currently fixed atoms,
    /// queue determined consequences, and report the verdict.
    fn run(&mut self, ctx: &mut PropagatorContext) -> PropagatorResult {
        let mut complete = true;
        for g in 0..self.graphs.len() {
            let statement = self.proof_statements.get(g).cloned().flatten();
            match self.run_graph(g, ctx) {
                PropagatorResult::Unsat(reasons) => {
                    // The queued consequence carries the same signed reasons
                    // so search-time conflicts become ordinary clauses. The
                    // conflict's witness was stashed by the returning site;
                    // a missing one is a broken invariant – fail closed.
                    let Some(rule) = self.conflict_rules.get(g).cloned().flatten() else {
                        if tracing::enabled!(target: "nixie_theories::graph", tracing::Level::DEBUG)
                        {
                            tracing::debug!(target: "nixie_theories::graph", "RUN FALLBACK graph {g}");
                        }
                        return PropagatorResult::Unknown;
                    };
                    ctx.propagate(certified_consequence(
                        &statement,
                        rule,
                        self.false_term,
                        reasons.clone(),
                    ));
                    return PropagatorResult::Unsat(reasons);
                }
                PropagatorResult::Sat => {}
                PropagatorResult::Unknown => complete = false,
            }
        }
        if complete {
            PropagatorResult::Sat
        } else {
            PropagatorResult::Unknown
        }
    }

    /// One graph's check. The maintained forced view (values, adjacency,
    /// memoized searches) is trusted only while `forced_valid`; the first
    /// run after construction or a backtrack re-reads every edge from the
    /// manager. Afterwards each event was applied in O(1) and the memoized
    /// trees were merged, so this scan is lookups only. The possible view
    /// is epoch-static (all-edges CSRs built once per epoch) with exact
    /// skip-false queries and precisely dirty-marked memos; see
    /// [`ViewCache`]. The all-fixed gate at the end re-verifies the `Sat`
    /// certificate as defense in depth.
    fn run_graph(&mut self, g: usize, ctx: &mut PropagatorContext) -> PropagatorResult {
        // Clone the statement Arc up front: everything below holds mutable
        // cache borrows, and the certificate only needs the identity.
        let statement = self.proof_statements.get(g).cloned().flatten();
        let spec = &self.graphs[g];
        let vertices = spec.vertices;
        let edge_count = spec.edges.len();
        let mut all_fixed = true;

        {
            let cache = &mut self.caches[g];
            if !cache.forced_valid {
                // Full re-read path (first run, or after a backtrack).
                // Memoized trees and closures of the previous epoch are
                // dropped through the live lists – O(live memos), not a
                // sweep of the per-vertex slot arrays.
                for &s in &cache.forced_live {
                    cache.forced_searches[s as usize] = None;
                }
                cache.forced_live.clear();
                cache.forced_cycle = None;
                for &t in &cache.backward_live {
                    cache.backward_searches[t as usize] = None;
                }
                cache.backward_live.clear();
                cache.possible_cycle = None;
                cache.values.clear();
                cache.values.resize(edge_count, EdgeValue::Unknown);
                for row in cache.forced_rows.iter_mut() {
                    row.clear();
                }
                for (i, edge) in spec.edges.iter().enumerate() {
                    match ctx.get_fixed_value(edge.atom) {
                        None => {
                            all_fixed = false;
                        }
                        Some(v) if v == self.true_term => {
                            cache.values[i] = EdgeValue::True;
                            cache.forced_rows[edge.from.0 as usize].push((edge.to.0, i as u32));
                        }
                        Some(v) if v == self.false_term => {
                            cache.values[i] = EdgeValue::False;
                        }
                        Some(_) => return PropagatorResult::Unknown,
                    }
                }
                trace_bump(TraceKind::FullRereads);
                cache.pending.clear();
                cache.forced_valid = true;
            } else {
                // Apply queued edge events (recorded by on_fixed).
                let pending = core::mem::take(&mut cache.pending);
                for (edge, value) in pending {
                    cache.apply_edge_event(spec, edge, value);
                }
            }
        }

        // Destructure the cache into disjoint borrows: adjacency and values
        // are read-only below; the memos fill in lazily.
        let cache = &mut self.caches[g];
        if cache.possible_dirty {
            // First need ever: build the all-edges CSRs. Their contents
            // are value-independent, so later epochs never rebuild them.
            cache.possible_out.rebuild_all(spec, false);
            cache.possible_in.rebuild_all(spec, true);
            cache.possible_dirty = false;
        }
        let values: &Vec<EdgeValue> = &cache.values;
        let forced_rows: &Vec<Vec<(u32, u32)>> = &cache.forced_rows;
        let possible_out: &Csr = &cache.possible_out;
        let possible_in: &Csr = &cache.possible_in;
        let forced_searches = &mut cache.forced_searches;
        let forced_live = &mut cache.forced_live;
        let backward_searches = &mut cache.backward_searches;
        let backward_live = &mut cache.backward_live;
        let forced_cycle = &mut cache.forced_cycle;
        let possible_cycle = &mut cache.possible_cycle;

        // A flat temporary CSR over the growable rows, only when a cycle
        // check is actually needed (acyclic atom present and undecided).
        let mut forced_csr = Csr::default();

        // 1. Acyclicity atom.
        if let Some((atom, negation)) = spec.acyclic {
            let fixed = match ctx.get_fixed_value(atom) {
                None => {
                    all_fixed = false;
                    None
                }
                Some(v) if v == self.true_term => Some(true),
                Some(v) if v == self.false_term => Some(false),
                Some(_) => return PropagatorResult::Unknown,
            };
            // The forced cycle status may have changed since the last
            // computation only through recorded edge events; recompute on
            // demand (any true addition cleared the memo).
            let forced_result = forced_cycle.get_or_insert_with(|| {
                forced_csr.rebuild_from_rows(forced_rows, vertices);
                find_cycle(&forced_csr, vertices)
            });
            if let Some(cycle) = forced_result.clone() {
                // Deduped in cycle order: a shared guard naming several
                // cycle edges contributes one literal.
                let mut seen_atoms = FxHashSet::default();
                let reasons: Vec<TermId> = cycle
                    .iter()
                    .map(|&e| spec.edges[e as usize].atom)
                    .filter(|atom| seen_atoms.insert(*atom))
                    .collect();
                match fixed {
                    Some(true) => {
                        let mut conflict = reasons;
                        conflict.push(atom);
                        self.conflict_rules[g] = Some(GraphRule::Cycle {
                            edges: cycle.clone(),
                        });
                        return PropagatorResult::Unsat(conflict);
                    }
                    None => {
                        ctx.propagate(certified_consequence(
                            &statement,
                            GraphRule::Cycle {
                                edges: cycle.clone(),
                            },
                            negation,
                            reasons,
                        ));
                    }
                    Some(false) => {}
                }
            } else {
                let possible_result = possible_cycle.get_or_insert_with(|| {
                    find_cycle_filter(possible_out, vertices, values, |values, edge| {
                        values[edge as usize] == EdgeValue::False
                    })
                });
                if possible_result.clone().is_none() {
                    let mut seen = FxHashSet::default();
                    let reasons: Vec<TermId> = spec
                        .edges
                        .iter()
                        .zip(values)
                        .filter(|&(_, v)| *v == EdgeValue::False)
                        .map(|(edge, _)| edge.negation)
                        .filter(|lit| seen.insert(*lit))
                        .collect();
                    match fixed {
                        Some(false) => {
                            let Some(order) = nonfalse_topo_order(spec, values, vertices) else {
                                return PropagatorResult::Unknown;
                            };
                            let mut conflict = reasons;
                            conflict.push(negation);
                            self.conflict_rules[g] = Some(GraphRule::TopoOrder { order });
                            return PropagatorResult::Unsat(conflict);
                        }
                        None => {
                            let Some(order) = nonfalse_topo_order(spec, values, vertices) else {
                                return PropagatorResult::Unknown;
                            };
                            ctx.propagate(certified_consequence(
                                &statement,
                                GraphRule::TopoOrder { order },
                                atom,
                                reasons,
                            ));
                        }
                        Some(true) => {}
                    }
                }
            }
        }

        // 2. Reachability atoms.
        for (reach_index, reach) in spec.reach.iter().enumerate() {
            let fixed = match ctx.get_fixed_value(reach.atom) {
                None => {
                    all_fixed = false;
                    None
                }
                Some(v) if v == self.true_term => Some(true),
                Some(v) if v == self.false_term => Some(false),
                Some(_) => return PropagatorResult::Unknown,
            };
            // Refresh the decide hook's view of this atom's fixation.
            if let Some(states) = self.reach_atom_fixed.get_mut(g)
                && states.len() == spec.reach.len()
            {
                states[reach_index] = fixed;
            }
            match fixed {
                Some(false) => {
                    let search = memo_forced(
                        forced_searches,
                        forced_live,
                        forced_rows,
                        vertices,
                        reach.from,
                    );
                    let (search_reaches, path, witness) = match search {
                        Some(s) => (
                            s.reaches_forced(spec, values, reach.to),
                            s.path_atoms(spec, values, reach.to),
                            s.path_witness_edges(spec, values, reach.to),
                        ),
                        None => (false, None, None),
                    };
                    if search_reaches {
                        let (Some(mut conflict), Some(edges)) = (path, witness) else {
                            if tracing::enabled!(target: "nixie_theories::graph", tracing::Level::DEBUG)
                            {
                                tracing::debug!(target: "nixie_theories::graph", "PATH CONFLICT FALLBACK");
                            }
                            return PropagatorResult::Unknown;
                        };
                        conflict.push(reach.negation);
                        self.conflict_rules[g] = Some(GraphRule::Path {
                            from: reach.from.0,
                            to: reach.to.0,
                            edges,
                        });
                        return PropagatorResult::Unsat(conflict);
                    }
                }
                Some(true) => {
                    let backward = memo_backward(
                        backward_searches,
                        backward_live,
                        possible_in,
                        vertices,
                        reach.to,
                        values,
                    );
                    let Some(backward) = backward else {
                        continue;
                    };
                    if !backward.possible_reaches(spec, values, reach.from) {
                        let (rule, mut conflict) = if reach.from == reach.to {
                            let t_set = forward_ge1_set(possible_out, vertices, reach.from, values);
                            let reasons = ge1_leaving_negations(spec, values, &t_set, reach.from.0);
                            (
                                GraphRule::NoCycleThrough {
                                    v: reach.from.0,
                                    closed: bits_from_members(vertices, &t_set),
                                },
                                reasons,
                            )
                        } else {
                            (
                                GraphRule::Cut {
                                    from: reach.from.0,
                                    to: reach.to.0,
                                    closed: backward.cut_bits(),
                                },
                                backward.cut_negations(spec, values),
                            )
                        };
                        conflict.push(reach.atom);
                        self.conflict_rules[g] = Some(rule);
                        return PropagatorResult::Unsat(conflict);
                    }
                }
                None => {
                    let forced = memo_forced(
                        forced_searches,
                        forced_live,
                        forced_rows,
                        vertices,
                        reach.from,
                    );
                    let mut forced_reaches = false;
                    let mut forced_path = None;
                    let mut forced_witness = None;
                    if let Some(f) = forced {
                        forced_reaches = f.reaches_forced(spec, values, reach.to);
                        forced_path = f.path_atoms(spec, values, reach.to);
                        forced_witness = f.path_witness_edges(spec, values, reach.to);
                    }
                    if forced_reaches {
                        if let (Some(reasons), Some(edges)) = (forced_path, forced_witness) {
                            ctx.propagate(certified_consequence(
                                &statement,
                                GraphRule::Path {
                                    from: reach.from.0,
                                    to: reach.to.0,
                                    edges,
                                },
                                reach.atom,
                                reasons,
                            ));
                        }
                        continue;
                    }
                    let backward = memo_backward(
                        backward_searches,
                        backward_live,
                        possible_in,
                        vertices,
                        reach.to,
                        values,
                    );
                    let Some(backward) = backward else {
                        continue;
                    };
                    if !backward.possible_reaches(spec, values, reach.from) {
                        let (rule, reasons) = if reach.from == reach.to {
                            let t_set = forward_ge1_set(possible_out, vertices, reach.from, values);
                            let reasons = ge1_leaving_negations(spec, values, &t_set, reach.from.0);
                            (
                                GraphRule::NoCycleThrough {
                                    v: reach.from.0,
                                    closed: bits_from_members(vertices, &t_set),
                                },
                                reasons,
                            )
                        } else {
                            (
                                GraphRule::Cut {
                                    from: reach.from.0,
                                    to: reach.to.0,
                                    closed: backward.cut_bits(),
                                },
                                backward.cut_negations(spec, values),
                            )
                        };
                        ctx.propagate(certified_consequence(
                            &statement,
                            rule,
                            reach.negation,
                            reasons,
                        ));
                    }
                }
            }
        }

        // 3. All-fixed exactness gate (defense in depth). Every per-check
        // answer above is exact by construction (precise dirty-marking, see
        // [`ViewCache`]); this gate independently re-verifies the atoms a
        // `Sat` certificate depends on, so a memo-dirty-marking defect can
        // never hand back a wrong model – it would surface here as a
        // conflict instead. With all edges fixed the possible view *is*
        // the forced view, so the re-verification is exact and cheap.
        if all_fixed && values.iter().all(|v| *v != EdgeValue::Unknown) {
            for reach in &spec.reach {
                if ctx.get_fixed_value(reach.atom) != Some(self.true_term) {
                    continue;
                }
                // Exact: does the forced (== possible) view actually
                // witness the demanded reachability?
                let tree = memo_forced(
                    forced_searches,
                    forced_live,
                    forced_rows,
                    vertices,
                    reach.from,
                );
                let reaches = tree.is_some_and(|t| t.reaches_forced(spec, values, reach.to));
                if reaches {
                    continue;
                }
                // Refuted: the exact backward closure over the all-fixed
                // possible view (skip-false == true edges here) supplies
                // the cut.
                let mut backward = backward_seen(possible_in, vertices, reach.to, values);
                debug_assert!(!backward.possible_reaches(spec, values, reach.from));
                let (rule, mut conflict) = if reach.from == reach.to {
                    let t_set = forward_ge1_set(possible_out, vertices, reach.from, values);
                    let reasons = ge1_leaving_negations(spec, values, &t_set, reach.from.0);
                    (
                        GraphRule::NoCycleThrough {
                            v: reach.from.0,
                            closed: bits_from_members(vertices, &t_set),
                        },
                        reasons,
                    )
                } else {
                    (
                        GraphRule::Cut {
                            from: reach.from.0,
                            to: reach.to.0,
                            closed: backward.cut_bits(),
                        },
                        backward.cut_negations(spec, values),
                    )
                };
                conflict.push(reach.atom);
                self.conflict_rules[g] = Some(rule);
                return PropagatorResult::Unsat(conflict);
            }
            if let Some((atom, negation)) = spec.acyclic
                && ctx.get_fixed_value(atom) == Some(self.false_term)
            {
                // A cycle is demanded; `forced_cycle` was populated
                // above, exactly (the memo is recomputed in this run if
                // any true addition cleared it).
                let has_cycle = forced_cycle
                    .get_or_insert_with(|| {
                        forced_csr.rebuild_from_rows(forced_rows, vertices);
                        find_cycle(&forced_csr, vertices)
                    })
                    .is_some();
                if !has_cycle {
                    // No true cycle exists, and with all edges fixed
                    // that means no possible cycle either: the demanded
                    // cycle cannot exist in any completion.
                    let mut seen = FxHashSet::default();
                    let mut conflict: Vec<TermId> = spec
                        .edges
                        .iter()
                        .zip(values.iter())
                        .filter(|&(_, v)| *v == EdgeValue::False)
                        .map(|(edge, _)| edge.negation)
                        .filter(|lit| seen.insert(*lit))
                        .collect();
                    conflict.push(negation);
                    let Some(order) = nonfalse_topo_order(spec, values, vertices) else {
                        return PropagatorResult::Unknown;
                    };
                    self.conflict_rules[g] = Some(GraphRule::TopoOrder { order });
                    return PropagatorResult::Unsat(conflict);
                }
            }
            PropagatorResult::Sat
        } else {
            PropagatorResult::Unknown
        }
    }
}

impl UserPropagator for GraphModel {
    fn on_fixed(&mut self, term: TermId, value: TermId, ctx: &mut PropagatorContext) {
        // Route edge events in O(1): record them for the next run instead
        // of re-reading every edge from the manager. Atom events carry no
        // derived state (atom values are read on demand in the scan).
        // A shared guard names several edges; one fixation fans out to all
        // of them (every edge with this atom records the same value).
        if let Some(edges) = self.edge_index.get(&term).cloned() {
            for (g, edge) in edges {
                let g = g as usize;
                if value == self.true_term {
                    self.caches[g].pending.push((edge, EdgeValue::True));
                } else if value == self.false_term {
                    self.caches[g].pending.push((edge, EdgeValue::False));
                } else {
                    // Non-Boolean fixation: fail closed to the full re-read.
                    self.caches[g].invalidate();
                }
            }
        }
        self.run(ctx);
    }

    fn final_check(&mut self, ctx: &mut PropagatorContext) -> PropagatorResult {
        self.run(ctx)
    }

    /// Theory-directed decision (MonoSAT's `-decide-theories` channel):
    /// propose one undecided reach atom. Reads the arm from
    /// `NIXIE_GRAPH_DECIDE` – unset (the default) disables the hook
    /// entirely; `1` proposes the *first* undecided reach atom (the
    /// treatment: deciding reachability early drives either a witnessed
    /// path or a cut refutation instead of waiting for the Boolean search
    /// to stumble into it); `2` proposes the *last* undecided one – the
    /// matched null: identical code path, candidate set, suggestion
    /// frequency and exhaustion timing, with only the semantic content
    /// (which atom) scrambled. Both arms always propose `true`, so the
    /// tested content is the selection order. Proposals are heuristic
    /// only: the search layer skips assigned literals and any proposed
    /// literal is a legal decision.
    fn decide(&mut self) -> Option<(TermId, bool)> {
        use crate::knobs::GraphDecide;
        let arm = match self.knobs.graph_decide {
            GraphDecide::None => return None,
            GraphDecide::FirstTrue => 1,
            GraphDecide::LastTrue => 2,
            GraphDecide::FirstFalse => 3,
            GraphDecide::LastFalse => 4,
        };
        // Arms 3/4 mirror 1/2 with the reverse (false) proposal polarity
        // (MonoSAT's `-decide-theories-reverse` counterpart).
        let phase = arm < 3;
        // First undecided atom (arm 1) or last undecided atom (arm 2)
        // across the graphs, in model declaration order.
        let mut found: Option<TermId> = None;
        for (g, spec) in self.graphs.iter().enumerate() {
            let Some(states) = self.reach_atom_fixed.get(g) else {
                continue;
            };
            if states.len() != spec.reach.len() {
                continue;
            }
            for (i, &state) in states.iter().enumerate() {
                if state.is_none() {
                    let atom = spec.reach[i].atom;
                    // Treatment arms return the first match; the null's
                    // selection is scrambled to the last (same candidate
                    // set, frequency, and exhaustion timing).
                    if arm == 1 || arm == 3 {
                        return Some((atom, phase));
                    }
                    found = Some(atom);
                }
            }
        }
        found.map(|atom| (atom, phase))
    }

    fn push(&mut self) {
        // Events continue to route while valid; nothing to do.
    }

    fn pop(&mut self, _levels: usize) {
        trace_bump(TraceKind::Pops);
        // Backtracking retracts fixations without individual events: the
        // maintained state can no longer be trusted until re-read.
        for cache in &mut self.caches {
            cache.invalidate();
        }
    }

    fn reset(&mut self) {
        for (g, spec) in self.graphs.iter().enumerate() {
            self.caches[g] = ViewCache::sized(spec.vertices, spec.edges.len());
        }
    }
}

#[cfg(test)]
mod tests;
