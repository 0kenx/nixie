//! `TheoryManager`: equalities the tight difference constraints prove in
//! batches (issue #118), split out of the combination pass.
//!
//! The model-equal candidate pass of `nelson_oppen_combine` probes each
//! pair with two simplex checks.  Active non-strict integer difference
//! constraints expose a class of provable equalities directly, without a
//! probe: for a feasible point `p` and an active `x − y ≤ c`, keep the edge
//! `y → x` when `p(x) − p(y) = c` – the constraint is *tight* at `p`, so
//! every feasible point that moves `x` away from `y` must break it.  Along
//! a tight path the weights telescope to the endpoint potential difference,
//! and two vertices with tight paths in both directions have their
//! difference forced to that difference: equal potentials mean `x = y` in
//! every satisfying assignment, a nonzero one a fixed offset and no
//! equality.  Equal potentials in *disconnected* components justify nothing.
//!
//! The graph is rebuilt from the explained active facts at every round
//! (they change with every backtrack), and each merge's explanation is the
//! two tight paths between its ends, so a conflict that cites the merge
//! expands back to the original inequalities.

use super::*;
use num_rational::Rational64;

/// One active difference constraint `x − y ≤ c` at a feasible point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TightEdge {
    /// The `x` of `x − y ≤ c`.
    pub(crate) x: TermId,
    /// The `y` of `x − y ≤ c`.
    pub(crate) y: TermId,
    /// The `c` of `x − y ≤ c`.
    pub(crate) bound: Rational64,
    /// The atom that asserted the constraint – the explanation's literal.
    pub(crate) reason: TermId,
}

/// The tight graph of one round: the edges tight at the point, their
/// strongly connected components, and – lazily, per component queried – a
/// forward and a reverse tree from one root, giving every member a tight
/// path to the root and one from it.
#[derive(Debug, Default)]
pub(crate) struct TightGraph {
    terms: Vec<TermId>,
    index: FxHashMap<TermId, u32>,
    /// `y → x` per tight edge: `(target, edge)`.
    forward: Vec<Vec<(u32, u32)>>,
    /// `x → y` per tight edge: the same edges, reversed.
    reverse: Vec<Vec<(u32, u32)>>,
    /// The reason atom of each edge.
    reasons: Vec<TermId>,
    /// The point each node was tight at.
    potential: Vec<Rational64>,
    component: Vec<u32>,
    /// Per component, once queried: `(root, forward-parent, reverse-parent)`
    /// where `forward-parent[v] = Some((u, e))` means the tree edge
    /// `u → v` (so `root →* v`), and `reverse-parent[v] = Some((u, e))`
    /// the tree edge `v → u` (so `v →* root`).
    trees: Vec<Option<ComponentTree>>,
}

#[derive(Debug, Clone)]
struct ComponentTree {
    /// `parent[v] = Some((u, e))` with the edge `u → v`: a path root → v.
    down: Vec<Option<(u32, u32)>>,
    /// `parent[v] = Some((u, e))` with the edge `v → u`: a path v → root.
    up: Vec<Option<(u32, u32)>>,
}

impl TightGraph {
    /// Build the graph of the edges tight at the point `value` gives –
    /// `value(t)` is the feasible point's value of `t`; an edge whose ends
    /// have no value, or that is not tight, is dropped.
    pub(crate) fn build<'a>(
        edges: impl IntoIterator<Item = &'a TightEdge>,
        value: impl Fn(TermId) -> Option<Rational64>,
    ) -> Self {
        let mut this = Self::default();
        let mut kept: Vec<TightEdge> = Vec::new();
        for edge in edges {
            let (Some(px), Some(py)) = (value(edge.x), value(edge.y)) else {
                continue;
            };
            if px - py != edge.bound {
                continue;
            }
            kept.push(*edge);
            this.intern(edge.x);
            this.intern(edge.y);
        }
        this.forward = vec![Vec::new(); this.terms.len()];
        this.reverse = vec![Vec::new(); this.terms.len()];
        this.potential = vec![Rational64::from_integer(0); this.terms.len()];
        for &t in &this.terms {
            if let Some(v) = value(t) {
                this.potential[this.index[&t] as usize] = v;
            }
        }
        for edge in &kept {
            let x = this.index[&edge.x];
            let y = this.index[&edge.y];
            let e = this.reasons.len() as u32;
            this.reasons.push(edge.reason);
            this.forward[y as usize].push((x, e));
            this.reverse[x as usize].push((y, e));
        }
        this.component = strongly_connected(&this.forward);
        this.trees = vec![None; this.component.iter().copied().max().map_or(0, |m| m + 1) as usize];
        this
    }

    fn intern(&mut self, t: TermId) -> u32 {
        if let Some(&i) = self.index.get(&t) {
            return i;
        }
        let i = self.terms.len() as u32;
        self.terms.push(t);
        self.index.insert(t, i);
        i
    }

    /// The number of tight edges kept.
    pub(crate) fn edge_count(&self) -> usize {
        self.reasons.len()
    }

    /// The number of nodes on at least one tight edge.
    pub(crate) fn node_count(&self) -> usize {
        self.terms.len()
    }

    /// The reason atoms of the two tight paths between `x` and `y`, when
    /// both lie on the graph, in one component, at the same potential: the
    /// path `x →* y` gives `y − x ≤ p(y) − p(x) = 0` and the path
    /// `y →* x` gives `x − y ≤ 0`, so the atoms entail `x = y`.  `None`
    /// for a pair the graph does not prove equal – a one-way chain, a
    /// nonzero offset, a disconnected pair, a pair off the graph.
    pub(crate) fn equal_reason(&mut self, x: TermId, y: TermId) -> Option<Vec<TermId>> {
        let (xi, yi) = (*self.index.get(&x)?, *self.index.get(&y)?);
        if xi == yi {
            return Some(Vec::new());
        }
        let c = self.component[xi as usize];
        if c != self.component[yi as usize]
            || self.potential[xi as usize] != self.potential[yi as usize]
        {
            return None;
        }
        let tree = self.trees[c as usize].get_or_insert_with(|| {
            let root = xi;
            let down = bfs_tree(&self.forward, root);
            let up = bfs_tree(&self.reverse, root);
            ComponentTree { down, up }
        });
        // x →* root: the reverse tree's edges, each `v → parent[v]`.
        let mut reason: Vec<TermId> = Vec::new();
        let mut v = xi;
        while let Some((u, e)) = tree.up[v as usize] {
            reason.push(self.reasons[e as usize]);
            v = u;
        }
        // root →* y: the forward tree's edges, from y up to the root.
        let mut v = yi;
        let mut tail: Vec<TermId> = Vec::new();
        while let Some((u, e)) = tree.down[v as usize] {
            tail.push(self.reasons[e as usize]);
            v = u;
        }
        tail.reverse();
        reason.extend(tail);
        reason.sort_unstable();
        reason.dedup();
        Some(reason)
    }
}

/// Tarjan's strongly connected components, iterative; `component[v]` is the
/// component of `v`, numbered in reverse topological order.
fn strongly_connected(adj: &[Vec<(u32, u32)>]) -> Vec<u32> {
    let n = adj.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut component = vec![u32::MAX; n];
    let mut next_index = 0u32;
    let mut next_component = 0u32;
    for start in 0..n as u32 {
        if index[start as usize] != u32::MAX {
            continue;
        }
        // (`v`, position in `v`'s adjacency)
        let mut call: Vec<(u32, usize)> = vec![(start, 0)];
        index[start as usize] = next_index;
        low[start as usize] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start as usize] = true;
        while let Some(&mut (v, ref mut pos)) = call.last_mut() {
            if *pos < adj[v as usize].len() {
                let (w, _) = adj[v as usize][*pos];
                *pos += 1;
                if index[w as usize] == u32::MAX {
                    index[w as usize] = next_index;
                    low[w as usize] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w as usize] = true;
                    call.push((w, 0));
                } else if on_stack[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
            } else {
                call.pop();
                if let Some(&mut (u, _)) = call.last_mut() {
                    low[u as usize] = low[u as usize].min(low[v as usize]);
                }
                if low[v as usize] == index[v as usize] {
                    loop {
                        let w = stack.pop().expect("Tarjan's stack underflow");
                        on_stack[w as usize] = false;
                        component[w as usize] = next_component;
                        if w == v {
                            break;
                        }
                    }
                    next_component += 1;
                }
            }
        }
    }
    component
}

/// breadth-first tree from `root` over `adj`: `parent[v] = Some((u, e))`
/// with the tree edge `u → v`.
fn bfs_tree(adj: &[Vec<(u32, u32)>], root: u32) -> Vec<Option<(u32, u32)>> {
    let mut parent = vec![None; adj.len()];
    // A vector read by index is the queue (`no_std`: no `VecDeque`).
    let mut queue = vec![root];
    let mut next = 0;
    while let Some(&u) = queue.get(next) {
        next += 1;
        for &(v, e) in &adj[u as usize] {
            if parent[v as usize].is_none() && v != root {
                parent[v as usize] = Some((u, e));
                queue.push(v);
            }
        }
    }
    parent
}

impl TheoryManager<'_> {
    /// The non-strict difference constraints active at the current scope:
    /// atoms `x − y ≤ c` (a `≤` atom that is true, or a `>` atom that is
    /// false) whose two terms are distinct variables of coefficient ±1.
    /// Equalities, strict bounds and the `Le` placeholders of equality
    /// atoms are not difference constraints of this fragment.
    pub(crate) fn active_difference_edges(&self) -> Vec<TightEdge> {
        use crate::solver::types::ArithConstraintType::{Gt, Le};
        let mut edges = Vec::new();
        for (&var, parsed) in self.tables.var_to_parsed_arith.iter() {
            if parsed.eq_placeholder || parsed.terms.len() != 2 {
                continue;
            }
            let (t0, c0) = parsed.terms[0];
            let (t1, c1) = parsed.terms[1];
            let one = Rational64::from_integer(1);
            let (x, y) = if c0 == one && c1 == -one {
                (t0, t1)
            } else if c0 == -one && c1 == one {
                (t1, t0)
            } else {
                continue;
            };
            let Some(positive) = self.assigned_pol_of(var) else {
                continue;
            };
            let tight_le = matches!((parsed.constraint_type, positive), (Le, true) | (Gt, false));
            if !tight_le || x == y {
                continue;
            }
            edges.push(TightEdge {
                x,
                y,
                bound: parsed.constant,
                reason: parsed.reason_term,
            });
        }
        edges
    }

    /// Build the round's tight graph from the active difference edges and
    /// the arithmetic solver's current point.
    pub(crate) fn build_tight_graph(&mut self) -> TightGraph {
        let edges = self.active_difference_edges();
        self.accounting.statistics.tight_graph_builds += 1;
        self.accounting.statistics.tight_graph_edges += edges.len() as u64;
        let arith = self.theories.arith();
        let graph = TightGraph::build(&edges, |t| arith.value(t));
        self.accounting.statistics.tight_graph_nodes += graph.node_count() as u64;
        self.accounting.statistics.tight_graph_tight_edges += graph.edge_count() as u64;
        graph
    }

    /// The explanation the tight graph gives for `x = y`, recorded under
    /// the tag `x` for the conflict expansion.
    pub(crate) fn tight_equal_reason(
        &mut self,
        graph: &mut TightGraph,
        x: TermId,
        y: TermId,
    ) -> Option<Vec<TermId>> {
        let reason = graph.equal_reason(x, y)?;
        self.accounting.statistics.tight_equalities += 1;
        self.accounting.statistics.tight_explanation_atoms += reason.len() as u64;
        Some(reason)
    }
}

#[cfg(test)]
mod tests;
