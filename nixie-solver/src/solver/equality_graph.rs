//! Equality-logic decision via static transitivity constraints (chordal
//! "Sparse" method of Bryant & Velev, "Boolean Satisfiability with
//! Transitivity Constraints", TOCL; the construction the `eq_diamond`
//! benchmark family of Strichman & Rozanov is designed to exercise).
//!
//! For pure **Equality Logic** – Boolean combinations of `(= a b)` and
//! `(not (= a b))` over constants, with no functions, arithmetic, bit-vectors,
//! arrays, strings, or quantifiers – the congruence-closure / CDCL(T) core can
//! blow up exponentially on disjunctive equality chains. We instead recover the
//! lost transitivity of equality *statically*: build the equality graph, make
//! it chordal by elimination (adding fresh auxiliary "chord" variables for fill
//! edges), and add a transitivity clause for every triangle. A chordal graph
//! has only triangles as chord-free cycles, so this clause set is sound and
//! complete, and the SAT core alone decides the formula in polynomial time for
//! the families that matter.
//!
//! Per triangle `(x, y, z)` we add the three implications (each one 3-CNF
//! clause): `e_xy ∧ e_yz → e_xz`, `e_xy ∧ e_xz → e_yz`, `e_xz ∧ e_yz → e_xy`,
//! where `e_ab` is the Boolean variable of the `(= a b)` atom (an original atom
//! variable, or a fresh auxiliary for a chord). Auxiliary chord variables are
//! existentially free; setting one `true` only adds an equality, which by NNF
//! monotonicity preserves satisfiability of the skeleton, so the reduction is
//! equisatisfiable.
//!
//! Because the SAT core plus these clauses is a *complete* decision procedure
//! for the formula, when the preprocessing applies we solve with plain SAT and
//! skip the CDCL(T) loop entirely – otherwise the EUF theory would keep emitting
//! the long chain-conflict clauses that cause the original exponential blowup.

use crate::prelude::FxHashMap;
use crate::prelude::*;
use crate::solver::Solver;

#[cfg(feature = "std")]
std::thread_local! {
    // stateless: diagnostic counters of the pure-equality chordalization's
    // neighbour-pair tests and chords, read by the tests that pin a forest
    // to zero of each.
    static EQ_PAIR_TESTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static EQ_CHORDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Counts one chordalization counter; nothing without `std`, where there
/// is no thread to keep a counter on.
#[cfg(feature = "std")]
macro_rules! count_one {
    ($counter:ident) => {
        $counter.with(|counter| counter.set(counter.get() + 1))
    };
}
#[cfg(not(feature = "std"))]
macro_rules! count_one {
    ($counter:ident) => {{}};
}

/// The neighbour-pair tests and chords of the pure-equality
/// chordalization so far on this thread, as `(pair tests, chords)`.
/// Diagnostic only; zero without `std`.
#[cfg(feature = "std")]
pub fn equality_chordalization_counts() -> (u64, u64) {
    (
        EQ_PAIR_TESTS.with(std::cell::Cell::get),
        EQ_CHORDS.with(std::cell::Cell::get),
    )
}

/// The neighbour-pair tests and chords of the pure-equality
/// chordalization so far on this thread, as `(pair tests, chords)`.
/// Diagnostic only; zero without `std`.
#[cfg(not(feature = "std"))]
pub fn equality_chordalization_counts() -> (u64, u64) {
    (0, 0)
}

/// Reset [`equality_chordalization_counts`] to zero.
#[cfg(feature = "std")]
pub fn reset_equality_chordalization_counts() {
    EQ_PAIR_TESTS.with(|counter| counter.set(0));
    EQ_CHORDS.with(|counter| counter.set(0));
}

/// Reset [`equality_chordalization_counts`] to zero.
#[cfg(not(feature = "std"))]
pub fn reset_equality_chordalization_counts() {}
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_sat::{LBool, Lit, Var};

impl Solver {
    /// Solve a pure-equality-logic formula using plain SAT over the skeleton
    /// conjoined with the static transitivity clauses added by
    /// [`Self::equality_transitivity_preprocess`].
    pub(super) fn solve_equality_via_sat(
        &mut self,
        manager: &mut TermManager,
    ) -> super::SolverResult {
        match self.sat.solve() {
            nixie_sat::SolverResult::Unsat => {
                // Model-blocking clauses are a search restriction, not
                // lemmas: an Unsat over a restricted database is not `unsat`
                // (see `model_blocking`; upstream #40).
                if self.blocking_clauses_present() {
                    self.outcome.model = None;
                    self.outcome.unsat_core = None;
                    return super::SolverResult::Unknown;
                }
                self.build_unsat_core();
                super::SolverResult::Unsat
            }
            nixie_sat::SolverResult::Sat => {
                let Some(partition) = self.equality_model_partition(manager) else {
                    self.outcome.model = None;
                    self.outcome.unsat_core = None;
                    return super::SolverResult::Unknown;
                };
                // The partition is an interpretation, never a permanent theory
                // fact. Replacing a SAT candidate must retract its equalities.
                let theory = core::mem::replace(&mut self.euf, partition);
                self.build_model(manager);
                let refuted = self.model_refutes_assertions(manager);
                self.model_euf_snapshot = Some(Box::new(core::mem::replace(&mut self.euf, theory)));
                if refuted {
                    // The SAT core committed a trail that violates an assertion
                    // (a backstop for any skeleton-encoding gap). Stay honest.
                    self.outcome.model = None;
                    self.outcome.unsat_core = None;
                    return super::SolverResult::Unknown;
                }
                // The chordal-Sparse path decides pure equality logic with
                // plain SAT and never drives the EUF theory, so without this
                // `get_model` would mint distinct `@uc` witnesses for
                // constants the user asserted equal. Re-derive the equality
                // classes from the SAT model into EUF – the independent
                // union-find backstop for the pure-equality fragment.

                self.outcome.unsat_core = None;
                super::SolverResult::Sat
            }
            nixie_sat::SolverResult::Unknown => super::SolverResult::Unknown,
        }
    }

    /// Collect every equality atom `(= a b)` (with leaf operands) reachable
    /// from `term`, recording `(eq_term, a, b, var)`. Mirrors
    /// `collect_eq_edges` but retains each atom individually (with its term and
    /// SAT variable) instead of deduplicating into an edge map, for use by the
    /// model->EUF reconciliation below.
    fn gather_eq_atoms(
        term: TermId,
        manager: &TermManager,
        term_to_var: &FxHashMap<TermId, Var>,
        out: &mut Vec<(TermId, TermId, TermId, Var)>,
    ) -> bool {
        let mut stack = vec![term];
        let mut seen = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            let Some(node) = manager.get(term) else {
                return false;
            };
            match &node.kind {
                TermKind::True | TermKind::False => {}
                TermKind::Not(inner) => stack.push(*inner),
                TermKind::And(args) | TermKind::Or(args) => stack.extend(args.iter().copied()),
                TermKind::Eq(a, b) => {
                    if ![*a, *b].iter().all(|&t| {
                        manager
                            .get(t)
                            .is_some_and(|n| matches!(n.kind, TermKind::Var(_)))
                    }) {
                        return false;
                    }
                    let Some(&var) = term_to_var.get(&term) else {
                        return false;
                    };
                    out.push((term, *a, *b, var));
                }
                _ => return false,
            }
        }
        true
    }

    /// Pure-equality `Sat` backstop: drive the SAT model's equality-atom
    /// polarities into the EUF congruence closure so `get_model` gives equal
    /// constants a shared witness. See `solve_equality_via_sat`.
    fn equality_model_partition(
        &self,
        manager: &TermManager,
    ) -> Option<nixie_theories::euf::EufSolver> {
        let mut atoms = Vec::new();
        for &assertion in &self.asserted.assertions {
            if !Self::gather_eq_atoms(assertion, manager, &self.atoms.term_to_var, &mut atoms) {
                return None;
            }
        }
        let mut partition = nixie_theories::euf::EufSolver::new();
        for &(eq, a, b, var) in &atoms {
            let na = partition.intern(a);
            let nb = partition.intern(b);
            match self.sat.model_value(var) {
                LBool::True => {
                    partition.merge(na, nb, eq).ok()?;
                }
                LBool::False => partition.assert_diseq(na, nb, eq),
                LBool::Undef => {}
            }
        }
        if partition.check_conflicts().is_some() {
            return None;
        }
        // Check every decided atom independently of the merge procedure.
        for &(_, a, b, var) in &atoms {
            let na = partition.term_to_node(a)?;
            let nb = partition.term_to_node(b)?;
            match self.sat.model_value(var) {
                LBool::True if !partition.are_equal(na, nb) => return None,
                LBool::False if partition.are_equal(na, nb) => return None,
                _ => {}
            }
        }
        Some(partition)
    }

    /// If the current assertion set is pure Equality Logic, add chordal-Sparse
    /// transitivity clauses to the SAT core and return `true`. Returns `false`
    /// (changing nothing) otherwise, so it is safe to call unconditionally.
    pub(super) fn equality_transitivity_preprocess(&mut self, manager: &TermManager) -> bool {
        if self.quant.has_quantifiers || self.arrays.has_array_ops {
            return false;
        }

        // Collect the equality graph: canonical (min,max) operand pair -> the
        // Boolean var of the `(= a b)` atom. The walk sets `pure = false` on
        // the first non-equality-logic construct.
        let mut edge_var: FxHashMap<(TermId, TermId), Var> = FxHashMap::default();
        let mut pure = true;
        let euf_apps = self.euf.has_app_nodes();
        let arr_ops = self.arrays.has_array_ops;
        for &assertion in &self.asserted.assertions {
            Self::collect_eq_edges(
                assertion,
                manager,
                euf_apps,
                arr_ops,
                &self.atoms.term_to_var,
                &mut edge_var,
                &mut pure,
            );
            if !pure {
                return false;
            }
        }
        if edge_var.is_empty() {
            return false;
        }

        // Dense vertex indices.
        let mut term_index: FxHashMap<TermId, usize> = FxHashMap::default();
        let mut idx_term: Vec<TermId> = Vec::new();
        for &(a, b) in edge_var.keys() {
            for t in [a, b] {
                if let hash_map::Entry::Vacant(e) = term_index.entry(t) {
                    e.insert(idx_term.len());
                    idx_term.push(t);
                }
            }
        }
        let n = idx_term.len();

        // Adjacency over vertex indices.
        let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        for &(a, b) in edge_var.keys() {
            let i = term_index[&a];
            let j = term_index[&b];
            if i != j {
                adj[i].insert(j);
                adj[j].insert(i);
            }
        }

        let edges: Vec<(usize, usize)> = edge_var
            .keys()
            .map(|&(a, b)| (term_index[&a], term_index[&b]))
            .collect();
        let sparse = sparse_transitivity(n, &edges);

        // Each chord gets a fresh auxiliary Boolean variable.
        for &(a, u) in &sparse.chords {
            let new_var = self.sat.new_var();
            let (ta, tu) = (idx_term[a], idx_term[u]);
            let key = if ta < tu { (ta, tu) } else { (tu, ta) };
            edge_var.insert(key, new_var);
        }

        let var_of = |i: usize, j: usize| -> Var {
            let (ti, tj) = (idx_term[i], idx_term[j]);
            let key = if ti < tj { (ti, tj) } else { (tj, ti) };
            *edge_var.get(&key).expect("edge var for every graph edge")
        };

        // Three transitivity clauses per triangle (v < a < b).
        for &(v, a, b) in &sparse.triangles {
            let e_va = var_of(v, a);
            let e_vb = var_of(v, b);
            let e_ab = var_of(a, b);
            self.sat
                .add_clause([Lit::neg(e_va), Lit::neg(e_vb), Lit::pos(e_ab)]);
            self.sat
                .add_clause([Lit::neg(e_va), Lit::neg(e_ab), Lit::pos(e_vb)]);
            self.sat
                .add_clause([Lit::neg(e_vb), Lit::neg(e_ab), Lit::pos(e_va)]);
        }

        true
    }

    /// Heap walk recording equality-graph edges. Sets `pure = false` on
    /// the first construct outside pure equality logic.
    fn collect_eq_edges(
        term: TermId,
        manager: &TermManager,
        self_euf_apps: bool,
        self_arr_ops: bool,
        term_to_var: &FxHashMap<TermId, Var>,
        edge_var: &mut FxHashMap<(TermId, TermId), Var>,
        pure: &mut bool,
    ) {
        let mut stack = vec![term];
        let mut seen = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !*pure {
                return;
            }
            if !seen.insert(term) {
                continue;
            }
            let Some(t) = manager.get(term) else {
                *pure = false;
                return;
            };
            match &t.kind {
                TermKind::True | TermKind::False => {}
                TermKind::Not(inner) => stack.push(*inner),
                TermKind::And(args) | TermKind::Or(args) => stack.extend(args.iter().copied()),
                TermKind::Eq(a, b) => {
                    // Numeric equality is NOT pure equality logic: `(= x y)` over
                    // Int/Real needs the arithmetic theory (the trichotomy split
                    // and the tableau) to produce a model that separates the
                    // sides – the chordal-SAT path has none of that, and on
                    // `(not (= x y))` it answered with a colliding model the
                    // collision gate honestly refused (root-caused 2026-08-29;
                    // the pre-gate behaviour was a wrong-model `sat`).
                    // Opt out of the fast path only for the PLAIN-ARITHMETIC shape
                    // (no uninterpreted applications, no arrays): there the goal
                    // needs the trichotomy + tableau to produce a separating
                    // model.  UF- and array-bearing goals keep the chordal path –
                    // routing them to the general loop was measured at several
                    // differential timeouts (Hash, RDS), and their compound
                    // numeric equalities are the arrangement's province anyway.
                    let plain_arith = || !self_euf_apps && !self_arr_ops;
                    let numeric = |t: &nixie_core::ast::TermId| {
                        manager.get(*t).is_some_and(|n| {
                            n.sort == manager.sorts.int_sort || n.sort == manager.sorts.real_sort
                        })
                    };
                    let ok = manager
                        .get(*a)
                        .is_some_and(|x| matches!(x.kind, TermKind::Var(_)))
                        && manager
                            .get(*b)
                            .is_some_and(|x| matches!(x.kind, TermKind::Var(_)))
                        && !(plain_arith() && (numeric(a) || numeric(b)));
                    if !ok {
                        *pure = false;
                        return;
                    }
                    let Some(&var) = term_to_var.get(&term) else {
                        *pure = false;
                        return;
                    };
                    let key = if a < b { (*a, *b) } else { (*b, *a) };
                    edge_var.insert(key, var);
                }
                // Distinct, ite, xor, =>, arithmetic, bit-vector, strings,
                // datatypes, function applications, quantifiers -> not pure.
                _ => *pure = false,
            }
        }
    }
}

/// The chordal-Sparse construction over a graph: the chords its elimination
/// adds, in the order it adds them, and every triangle of the chordal graph
/// (each `(v, a, b)` with `v < a < b`).
pub(super) struct Sparse {
    /// The vertices min-fill elimination runs on: those peeling leaves.
    pub(super) core: usize,
    pub(super) chords: Vec<(usize, usize)>,
    pub(super) triangles: Vec<(usize, usize, usize)>,
}

/// Make the equality graph on `n` vertices chordal and list its triangles:
/// the construction [`Solver::equality_transitivity_preprocess`] adds its
/// clauses from, free of any solver, so the bit-vector equality fragment
/// can build the same clauses in an instance of its own.
pub(super) fn sparse_transitivity(n: usize, edges: &[(usize, usize)]) -> Sparse {
    // Adjacency over vertex indices.
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for &(i, j) in edges {
        if i != j {
            adj[i].insert(j);
            adj[j].insert(i);
        }
    }

    // Peel before min-fill: a vertex of degree zero or one lies on no
    // cycle, so its elimination needs no chord and none of its neighbour
    // pairs is tested.  Queued in index order and peeled while the degree
    // stays at most one (a leaf's removal may make its neighbour a leaf),
    // they leave the min-fill loop the 2-core alone – on a forest of `n`
    // edges the loop scored every surviving vertex at every elimination
    // and tested every neighbour pair of the centre for `n` eliminations,
    // `n³` pair tests on a star for nothing.  Fill-zero eliminations add
    // no edge, so the chords min-fill then places on the core are the
    // ones it would have placed after taking those vertices first.
    let mut removed = vec![false; n];
    let mut degree: Vec<usize> = adj.iter().map(|nbrs| nbrs.len()).collect();
    let mut peel_queue: VecDeque<usize> = (0..n).filter(|&v| degree[v] <= 1).collect();
    while let Some(v) = peel_queue.pop_front() {
        if removed[v] {
            continue;
        }
        removed[v] = true;
        for &u in &adj[v] {
            if !removed[u] {
                degree[u] -= 1;
                if degree[u] <= 1 {
                    peel_queue.push_back(u);
                }
            }
        }
    }
    let core = removed.iter().filter(|&&r| !r).count();

    // Chordalize the rest via min-fill elimination.  Each fill edge is a
    // chord.  The vertex of least fill is taken at each step (the lowest
    // index among equals); a vertex's fill only changes when a neighbour is
    // eliminated, so each is scored when the core is entered and again when
    // a neighbour goes – never by rescanning the core at every step, which
    // on a core of twenty thousand vertices is the whole cost of a goal
    // the search then refutes in three hundred conflicts.
    let mut chords = Vec::new();
    let fill_of = |v: usize, adj: &Vec<BTreeSet<usize>>, removed: &Vec<bool>| {
        let nbrs: Vec<usize> = adj[v].iter().copied().filter(|&u| !removed[u]).collect();
        let mut fill = 0usize;
        for i in 0..nbrs.len() {
            for &u in &nbrs[i + 1..] {
                count_one!(EQ_PAIR_TESTS);
                if !adj[nbrs[i]].contains(&u) {
                    fill += 1;
                }
            }
        }
        fill
    };
    let mut key = vec![usize::MAX; n];
    let mut heap: BinaryHeap<core::cmp::Reverse<(usize, usize)>> = BinaryHeap::new();
    for v in 0..n {
        if !removed[v] {
            let fill = fill_of(v, &adj, &removed);
            key[v] = fill;
            heap.push(core::cmp::Reverse((fill, v)));
        }
    }
    while let Some(core::cmp::Reverse((fill, v))) = heap.pop() {
        if removed[v] || key[v] != fill {
            // Gone, or scored again since.
            continue;
        }
        let nbrs: Vec<usize> = adj[v].iter().copied().filter(|&u| !removed[u]).collect();
        for i in 0..nbrs.len() {
            for &u in &nbrs[i + 1..] {
                let a = nbrs[i];
                if !adj[a].contains(&u) {
                    adj[a].insert(u);
                    adj[u].insert(a);
                    count_one!(EQ_CHORDS);
                    chords.push((a, u));
                }
            }
        }
        removed[v] = true;
        for &w in &nbrs {
            let fill = fill_of(w, &adj, &removed);
            key[w] = fill;
            heap.push(core::cmp::Reverse((fill, w)));
        }
    }

    // Every triangle, `v < a < b`.
    let mut triangles = Vec::new();
    for v in 0..n {
        let nbrs: Vec<usize> = adj[v].iter().copied().filter(|&u| u > v).collect();
        for i in 0..nbrs.len() {
            let a = nbrs[i];
            for &b in &nbrs[i + 1..] {
                if adj[a].contains(&b) {
                    triangles.push((v, a, b));
                }
            }
        }
    }
    Sparse {
        core,
        chords,
        triangles,
    }
}
