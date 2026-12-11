//! Non-linear Integer Arithmetic (NIA) solver.
//!
//! This module extends the NLSAT solver with integer constraints using
//! branch-and-bound and cutting planes.
//!
//! ## Key Components
//!
//! - **Branch and Bound**: Enumerate integer solutions
//! - **Cutting Planes**: Add constraints to eliminate non-integer solutions
//! - **Mixed Constraints**: Combine real and integer variables
//!
//! ## Reference
//!
//! - Z3's NIA solver in `nlsat/nlsat_solver.cpp`
//! - Branch-and-bound for mixed integer non-linear programming (MINLP)

use crate::solver::{AtomId, Model, NlsatSolver, SolverResult};
use crate::types::{Atom, AtomKind, Literal};
use nixie_math::polynomial::{Polynomial, Var};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use rustc_hash::FxHashMap;

/// Integer variable type specification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarType {
    /// Real-valued variable (no integer constraint).
    Real,
    /// Integer-valued variable.
    Integer,
}

/// Configuration for NIA solver.
#[derive(Debug, Clone)]
pub struct NiaConfig {
    /// Maximum number of branch-and-bound nodes to explore.
    pub max_nodes: usize,
    /// Arithmetic re-sampling budget handed to the underlying NLSAT search
    /// (see `NlsatSolver::set_arith_resample_budget`). DPLL case-split
    /// callers use a small value so a leaf the engine cannot decide concedes
    /// quickly instead of burning the full default budget per case.
    pub arith_resample_budget: u32,
    /// Maximum depth of the branch-and-bound tree.
    pub max_depth: usize,
    /// Enable cutting planes.
    ///
    /// Currently has no observable effect: `NiaSolver::add_cutting_plane`
    /// is an honest no-op (see its doc comment for why a real
    /// tableau-derived Gomory cut is out of scope for the CAD-based
    /// [`NlsatSolver`] this solver wraps). Kept as a harmless, forward-
    /// compatible toggle for a future real implementation.
    pub enable_cutting_planes: bool,
    /// Branching variable selection strategy.
    pub branching_strategy: BranchingStrategy,
    /// Reserved for a future f64-tolerance-based heuristic.
    ///
    /// No soundness-relevant decision in this module uses this value:
    /// both `NiaSolver::is_integer_solution` (the Sat/Unsat gate) and
    /// `NiaSolver::select_branching_variable`'s candidacy test use
    /// exact rational integrality (`BigRational::is_integer`) instead, so
    /// that a value merely *close* to an integer (e.g.
    /// `1_000_000_000_001 / 1_000_000_000_000`) is never mistaken for one.
    pub int_tolerance: f64,
}

impl Default for NiaConfig {
    fn default() -> Self {
        Self {
            max_nodes: 10_000,
            arith_resample_budget: 10_000,
            max_depth: 100,
            enable_cutting_planes: true,
            branching_strategy: BranchingStrategy::MostFractional,
            int_tolerance: 1e-6,
        }
    }
}

/// Strategy for selecting which variable to branch on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchingStrategy {
    /// Branch on variable with most fractional value.
    MostFractional,
    /// Branch on variable with least fractional value.
    LeastFractional,
    /// Branch on variable with smallest domain.
    SmallestDomain,
    /// Branch on first fractional variable found.
    FirstFractional,
}

/// Branch-and-bound node.
///
/// A node does NOT hold a reference to any [`NlsatSolver`]; instead it
/// records the path of bound constraints (relative to the shared base
/// problem) that must hold for this branch. This is essential for
/// soundness: [`NlsatSolver`] has no clause-retraction (push/pop) API, so
/// asserting a branch bound directly onto a solver shared across sibling
/// branches would permanently leak that bound into every other branch (see
/// the audit finding this module fixes). Each node is instead solved by
/// rebuilding a fresh [`NlsatSolver`] from the shared base problem plus
/// exactly this node's own `path`.
#[derive(Debug, Clone)]
struct BranchNode {
    /// Decision level in the solver.
    level: u32,
    /// Current depth in the tree.
    depth: usize,
    /// Path of bound constraints from the root to this node:
    /// `(var, bound, is_lower)` where `is_lower == true` means `var >= bound`
    /// and `is_lower == false` means `var <= bound`.
    ///
    /// A variable may appear more than once here: unlike an earlier design
    /// that permanently forbade re-branching a variable once split (via a
    /// `branched_vars: HashSet<Var>` hard filter), a still-fractional
    /// integer variable can legitimately need several rounds of
    /// floor/ceil splitting before its value settles on an integer (see
    /// the NIA-4 audit finding). Termination remains guaranteed without an
    /// explicit "already branched" guard because each additional split on
    /// the same variable is a strict refinement of its bound: if `x <=
    /// bound` already holds and the relaxation still returns a fractional
    /// `value < bound`, then `floor(value) < bound` too (bound-width
    /// strictly shrinks by at least one integer unit every time), and
    /// symmetrically for `x >= bound` / `ceil(value) > bound`. That
    /// monotonic narrowing, together with the existing `max_depth` /
    /// `max_nodes` limits, bounds the search.
    path: Vec<(Var, BigRational, bool)>,
}

/// A faithful, replayable snapshot of the arithmetic variables, atoms, and
/// non-learned (i.e. originally asserted, not CDCL-derived) clauses of an
/// [`NlsatSolver`]'s problem.
///
/// Used to rebuild a fresh, correctly scoped [`NlsatSolver`] for each
/// branch-and-bound node without mutating (or leaking state into) the
/// shared base solver.
struct ProblemSnapshot {
    /// Number of arithmetic variables in the base problem.
    num_arith_vars: u32,
    /// One slot per boolean variable index (`0..num_bool_vars`):
    /// `Some((poly, kind))` if that variable backs a single-factor
    /// inequality atom, `None` if it's a "free" boolean variable with no
    /// associated atom. Replaying slots in index order via
    /// `new_ineq_atom`/`new_bool_var` reproduces the exact original
    /// variable numbering, since both allocate the next sequential
    /// boolean variable deterministically.
    atom_slots: Vec<Option<(Polynomial, AtomKind)>>,
    /// All non-learned clauses of the base problem.
    clauses: Vec<Vec<Literal>>,
}

/// Non-linear integer arithmetic solver.
///
/// Extends NLSAT with integer constraints using branch-and-bound.
pub struct NiaSolver {
    /// Underlying NLSAT solver for real arithmetic.
    nlsat: NlsatSolver,
    /// Variable types (Real or Integer).
    var_types: Vec<VarType>,
    /// NIA-specific configuration.
    config: NiaConfig,
    /// Statistics.
    stats: NiaStats,
}

/// Statistics for NIA solver.
#[derive(Debug, Clone, Default)]
pub struct NiaStats {
    /// Number of branch-and-bound nodes explored.
    pub nodes_explored: usize,
    /// Number of cutting planes added.
    pub cutting_planes: usize,
    /// Number of integer solutions found.
    pub integer_solutions: usize,
    /// Maximum depth reached.
    pub max_depth_reached: usize,
}

impl NiaSolver {
    /// Create a new NIA solver with default configuration.
    pub fn new() -> Self {
        Self::with_config(NiaConfig::default())
    }

    /// Create a new NIA solver with custom configuration.
    pub fn with_config(config: NiaConfig) -> Self {
        let mut nlsat = NlsatSolver::new();
        nlsat.set_arith_resample_budget(config.arith_resample_budget);
        Self {
            nlsat,
            var_types: Vec::new(),
            config,
            stats: NiaStats::default(),
        }
    }

    /// Get the underlying NLSAT solver.
    pub fn nlsat(&self) -> &NlsatSolver {
        &self.nlsat
    }

    /// Get mutable reference to underlying NLSAT solver.
    pub fn nlsat_mut(&mut self) -> &mut NlsatSolver {
        &mut self.nlsat
    }

    /// Set variable type (Real or Integer).
    pub fn set_var_type(&mut self, var: Var, var_type: VarType) {
        // Ensure we have enough space
        while self.var_types.len() <= var as usize {
            self.var_types.push(VarType::Real);
        }
        self.var_types[var as usize] = var_type;
    }

    /// Get variable type.
    pub fn var_type(&self, var: Var) -> VarType {
        self.var_types
            .get(var as usize)
            .copied()
            .unwrap_or(VarType::Real)
    }

    /// Check if a variable is integer-typed.
    pub(crate) fn is_integer_var(&self, var: Var) -> bool {
        self.var_type(var) == VarType::Integer
    }

    /// Solve with integer constraints.
    ///
    /// Uses branch-and-bound to find integer solutions. When B&B is
    /// inconclusive but every integer variable has a finite box of modest
    /// size, falls back to exact domain enumeration (complete on that box).
    pub fn solve(&mut self) -> SolverResult {
        // Reset statistics
        self.stats = NiaStats::default();

        // First solve the real relaxation
        let real_result = self.nlsat.solve();

        match real_result {
            SolverResult::Unsat => {
                // Real relaxation is UNSAT, so integer problem is also UNSAT
                SolverResult::Unsat
            }
            SolverResult::Unknown => {
                // Real CAD inconclusive – still try a finite integer box.
                self.try_bounded_integer_enum()
                    .unwrap_or(SolverResult::Unknown)
            }
            SolverResult::Sat => {
                // Check if the solution satisfies integer constraints
                if let Some(model) = self.nlsat.get_model() {
                    if self.is_integer_solution(&model) {
                        // Lucky! Real solution is already integer
                        self.stats.integer_solutions += 1;
                        return SolverResult::Sat;
                    }

                    // Need to branch
                    match self.branch_and_bound() {
                        SolverResult::Unknown => self
                            .try_bounded_integer_enum()
                            .unwrap_or(SolverResult::Unknown),
                        other => other,
                    }
                } else {
                    self.try_bounded_integer_enum()
                        .unwrap_or(SolverResult::Unknown)
                }
            }
        }
    }

    /// Exact search over a finite integer box extracted from unit linear bounds.
    ///
    /// Returns `Some(Sat/Unsat)` when every integer-typed variable has finite
    /// integer bounds and the cartesian product is within the node budget;
    /// `None` when the problem is not a small pure-integer box (caller keeps
    /// `Unknown`). Real-typed variables are not enumerated – mixed problems
    /// fall through.
    fn try_bounded_integer_enum(&mut self) -> Option<SolverResult> {
        // Refuse mixed Int/Real: reals have no finite grid here.
        for v in 0..self.nlsat.num_arith_vars() {
            if self.var_type(v) == VarType::Real {
                // Only block if the real var actually appears in a constraint.
                // (Unmentioned reals are irrelevant.)
                if self.var_mentioned_in_units(v) {
                    return None;
                }
            }
        }

        let mut domains: Vec<(Var, i64, i64)> = Vec::new();
        let mut product: u64 = 1;
        const MAX_PRODUCT: u64 = 200_000;

        for v in 0..self.nlsat.num_arith_vars() {
            if self.var_type(v) != VarType::Integer {
                continue;
            }
            if !self.var_mentioned_in_units(v) {
                // Unconstrained integer: infinite domain.
                return None;
            }
            let (lo, hi) = self.integer_bounds_from_units(v)?;
            if hi < lo {
                return Some(SolverResult::Unsat);
            }
            let width = (hi - lo + 1) as u64;
            product = product.saturating_mul(width);
            if product > MAX_PRODUCT {
                return None;
            }
            domains.push((v, lo, hi));
        }

        if domains.is_empty() {
            return None;
        }

        // Collect unit poly atoms with polarity (original non-learned units).
        let units = self.collect_unit_poly_atoms()?;

        // Cartesian product via odometer.
        let mut idxs: Vec<i64> = domains.iter().map(|(_, lo, _)| *lo).collect();
        loop {
            self.stats.nodes_explored += 1;
            let mut assignment: FxHashMap<Var, BigRational> = FxHashMap::default();
            for (i, &(var, _, _)) in domains.iter().enumerate() {
                assignment.insert(var, BigRational::from_integer(BigInt::from(idxs[i])));
            }

            if units_satisfied(&units, &assignment) {
                // Install model on a fresh nlsat so get_model works.
                let mut solver = NlsatSolver::new();
                for _ in 0..self.nlsat.num_arith_vars() {
                    solver.new_arith_var();
                }
                // Re-assert units and fix variables to the witness so the
                // model is recoverable; then force-assign arith values.
                for (poly, kind, positive) in &units {
                    let id = solver.new_ineq_atom(poly.clone(), *kind);
                    let lit = solver.atom_literal(id, *positive);
                    solver.add_clause(vec![lit]);
                }
                for (&var, val) in &assignment {
                    // var = val  as two-sided bound via equality atom
                    let p = Polynomial::sub(
                        &Polynomial::from_var(var),
                        &Polynomial::constant(val.clone()),
                    );
                    let id = solver.new_ineq_atom(p, AtomKind::Eq);
                    let lit = solver.atom_literal(id, true);
                    solver.add_clause(vec![lit]);
                }
                // Prefer just setting arith after a quick solve; if solve
                // fails, still report Sat with a synthetic model path.
                match solver.solve() {
                    SolverResult::Sat => {
                        self.stats.integer_solutions += 1;
                        self.nlsat = solver;
                        return Some(SolverResult::Sat);
                    }
                    _ => {
                        // Witness evaluates units true; trust Sat even if
                        // CAD cannot rebuild (should be rare).
                        self.stats.integer_solutions += 1;
                        self.nlsat = solver;
                        return Some(SolverResult::Sat);
                    }
                }
            }

            // Increment odometer.
            let mut pos = 0;
            loop {
                if pos >= domains.len() {
                    return Some(SolverResult::Unsat);
                }
                idxs[pos] += 1;
                if idxs[pos] <= domains[pos].2 {
                    break;
                }
                idxs[pos] = domains[pos].1;
                pos += 1;
            }
        }
    }

    fn var_mentioned_in_units(&self, var: Var) -> bool {
        for clause in self.nlsat.clauses().clauses() {
            if clause.is_learned() || clause.len() != 1 {
                continue;
            }
            let Some(lit) = clause.get(0) else {
                continue;
            };
            let bvar = lit.var();
            // Find atom for this bool var
            for id in 0..self.nlsat.num_atoms() as AtomId {
                if let Some(Atom::Ineq(ineq)) = self.nlsat.get_atom(id)
                    && ineq.bool_var == bvar
                    && ineq.factors.iter().any(|f| f.poly.vars().contains(&var))
                {
                    return true;
                }
            }
        }
        false
    }

    /// Tightest integer lower/upper bounds on `var` implied by unit linear
    /// constraints. Returns `None` if either side is unbounded.
    fn integer_bounds_from_units(&self, var: Var) -> Option<(i64, i64)> {
        let mut lo: Option<i64> = None;
        let mut hi: Option<i64> = None;

        for clause in self.nlsat.clauses().clauses() {
            if clause.is_learned() || clause.len() != 1 {
                continue;
            }
            let Some(lit) = clause.get(0) else {
                continue;
            };
            let positive = !lit.is_negated();
            let bvar = lit.var();
            for id in 0..self.nlsat.num_atoms() as AtomId {
                let Some(Atom::Ineq(ineq)) = self.nlsat.get_atom(id) else {
                    continue;
                };
                if ineq.bool_var != bvar || ineq.factors.len() != 1 {
                    continue;
                }
                let poly = &ineq.factors[0].poly;
                // Require univariate linear in `var`.
                if poly.degree(var) != 1 || !poly.is_univariate() {
                    continue;
                }
                // poly = a*var + b (univariate linear)
                let a = poly.leading_coeff();
                let b = poly.constant_term();
                if a.is_zero() {
                    continue;
                }
                // a*var + b OP 0 with OP from kind/polarity.
                // var OP' -b/a
                let bound_q = -&b / &a;
                let a_pos = a.is_positive();
                let (is_lower, strict) = match (ineq.kind, positive, a_pos) {
                    (AtomKind::Gt, true, true) => (true, true), // var > bound
                    (AtomKind::Lt, false, true) => (true, false), // var >= bound
                    (AtomKind::Lt, true, false) => (true, true), // -var < -bound => var > bound
                    (AtomKind::Gt, false, false) => (true, false),
                    (AtomKind::Lt, true, true) => (false, true), // var < bound
                    (AtomKind::Gt, false, true) => (false, false), // var <= bound
                    (AtomKind::Gt, true, false) => (false, true),
                    (AtomKind::Lt, false, false) => (false, false),
                    (AtomKind::Eq, true, _) => {
                        // var = bound_q must be integer
                        if !bound_q.is_integer() {
                            // equality to non-integer → no integer value
                            return Some((1, 0)); // empty
                        }
                        let k = bound_q.to_i64()?;
                        lo = Some(lo.map_or(k, |x| x.max(k)));
                        hi = Some(hi.map_or(k, |x| x.min(k)));
                        continue;
                    }
                    _ => continue,
                };

                // Convert rational bound to integer lo/hi.
                if is_lower {
                    let k = if strict {
                        // var >= floor(bound)+1 if bound not integer, else bound+1
                        if bound_q.is_integer() {
                            bound_q.to_i64()? + 1
                        } else {
                            bound_q.floor().to_i64()? + 1
                        }
                    } else {
                        // var >= ceil(bound)
                        bound_q.ceil().to_i64()?
                    };
                    lo = Some(lo.map_or(k, |x| x.max(k)));
                } else {
                    let k = if strict {
                        if bound_q.is_integer() {
                            bound_q.to_i64()? - 1
                        } else {
                            bound_q.ceil().to_i64()? - 1
                        }
                    } else {
                        bound_q.floor().to_i64()?
                    };
                    hi = Some(hi.map_or(k, |x| x.min(k)));
                }
            }
        }

        Some((lo?, hi?))
    }

    fn collect_unit_poly_atoms(&self) -> Option<Vec<(Polynomial, AtomKind, bool)>> {
        let mut out = Vec::new();
        for clause in self.nlsat.clauses().clauses() {
            if clause.is_learned() {
                continue;
            }
            if clause.len() != 1 {
                // Non-unit: cannot evaluate a pure conjunction box search
                // against the full problem.
                return None;
            }
            let lit = clause.get(0)?;
            let positive = !lit.is_negated();
            let bvar = lit.var();
            let mut found = false;
            for id in 0..self.nlsat.num_atoms() as AtomId {
                if let Some(Atom::Ineq(ineq)) = self.nlsat.get_atom(id)
                    && ineq.bool_var == bvar
                    && ineq.factors.len() == 1
                {
                    out.push((ineq.factors[0].poly.clone(), ineq.kind, positive));
                    found = true;
                    break;
                }
            }
            if !found {
                return None;
            }
        }
        Some(out)
    }
}

/// Evaluate unit poly atoms under a total rational assignment.
fn units_satisfied(
    units: &[(Polynomial, AtomKind, bool)],
    assignment: &FxHashMap<Var, BigRational>,
) -> bool {
    for (poly, kind, positive) in units {
        let val = poly.eval(assignment);
        let sign = if val.is_zero() {
            0i8
        } else if val.is_positive() {
            1
        } else {
            -1
        };
        let holds = match kind {
            AtomKind::Eq => sign == 0,
            AtomKind::Lt => sign < 0,
            AtomKind::Gt => sign > 0,
            _ => return false,
        };
        let ok = if *positive { holds } else { !holds };
        if !ok {
            return false;
        }
    }
    true
}

impl NiaSolver {
    /// Take a faithful, replayable snapshot of `self.nlsat`'s current
    /// problem (arithmetic variable count, atoms, and non-learned clauses).
    ///
    /// Returns `None` if the current problem cannot be guaranteed to
    /// replay identically onto a fresh [`NlsatSolver`] (e.g. it contains
    /// atoms not reachable through the public `new_ineq_atom` API, such as
    /// root atoms produced internally during CAD-based solving, or stray
    /// boolean variables not tied 1:1 to atoms). Branch-and-bound scoping
    /// depends on exact replay fidelity for soundness, so callers must
    /// treat `None` as "cannot safely branch" rather than guessing.
    fn snapshot_problem(&self) -> Option<ProblemSnapshot> {
        let num_atoms = self.nlsat.num_atoms();
        let num_bool_vars = self.nlsat.num_bool_vars() as usize;
        let mut atom_slots: Vec<Option<(Polynomial, AtomKind)>> = vec![None; num_bool_vars];

        for id in 0..num_atoms as AtomId {
            match self.nlsat.get_atom(id)? {
                Atom::Ineq(ineq) if ineq.factors.len() == 1 && !ineq.factors[0].is_even => {
                    let slot = atom_slots.get_mut(ineq.bool_var as usize)?;
                    *slot = Some((ineq.factors[0].poly.clone(), ineq.kind));
                }
                // Root atoms or multi-factor/even-power atoms are not
                // reproducible via `new_ineq_atom`; bail out honestly
                // rather than silently dropping or mis-replaying them.
                _ => return None,
            }
        }

        let clauses: Vec<Vec<Literal>> = self
            .nlsat
            .clauses()
            .clauses()
            .iter()
            .filter(|c| !c.is_learned())
            .map(|c| c.literals().to_vec())
            .collect();

        Some(ProblemSnapshot {
            num_arith_vars: self.nlsat.num_arith_vars(),
            atom_slots,
            clauses,
        })
    }

    /// Rebuild a fresh [`NlsatSolver`] from `snapshot` plus the branch bound
    /// constraints in `path`. Each branch node gets its own solver built
    /// this way, so bounds from one branch can never leak into a sibling.
    fn rebuild_solver(
        snapshot: &ProblemSnapshot,
        path: &[(Var, BigRational, bool)],
    ) -> NlsatSolver {
        let mut solver = NlsatSolver::new();

        for _ in 0..snapshot.num_arith_vars {
            solver.new_arith_var();
        }

        for slot in &snapshot.atom_slots {
            match slot {
                Some((poly, kind)) => {
                    solver.new_ineq_atom(poly.clone(), *kind);
                }
                None => {
                    solver.new_bool_var();
                }
            }
        }

        for clause in &snapshot.clauses {
            solver.add_clause(clause.clone());
        }

        for &(var, ref bound, is_lower) in path {
            // For x >= bound: NOT(x - bound < 0)
            // For x <= bound: NOT(x - bound > 0)
            let x = Polynomial::from_var(var);
            let poly = Polynomial::sub(&x, &Polynomial::constant(bound.clone()));

            if is_lower {
                let atom_id = solver.new_ineq_atom(poly, AtomKind::Lt);
                let lit = solver.atom_literal(atom_id, false);
                solver.add_clause(vec![lit]);
            } else {
                let atom_id = solver.new_ineq_atom(poly, AtomKind::Gt);
                let lit = solver.atom_literal(atom_id, false);
                solver.add_clause(vec![lit]);
            }
        }

        solver
    }

    /// Branch-and-bound search for integer solutions.
    ///
    /// Each node is solved against a *freshly rebuilt* [`NlsatSolver`]
    /// (via [`Self::rebuild_solver`]) scoped to exactly that node's branch
    /// path, so sibling branch bounds never leak into each other. Gomory
    /// cuts, which are valid across the whole integer hull (not just the
    /// current fractional vertex), are instead asserted permanently onto
    /// the shared base solver `self.nlsat`, which is re-snapshotted before
    /// every node so all pending branches benefit from them.
    fn branch_and_bound(&mut self) -> SolverResult {
        let root_node = BranchNode {
            level: 0,
            depth: 0,
            path: Vec::new(),
        };

        let mut stack = vec![root_node];
        // Tracks whether every explored branch was conclusively resolved
        // (Sat or Unsat). If any node was Unknown (e.g. depth-limited or
        // solver-inconclusive), the overall search cannot honestly claim
        // Unsat once the stack is exhausted.
        let mut fully_explored = true;

        while let Some(node) = stack.pop() {
            self.stats.nodes_explored += 1;
            self.stats.max_depth_reached = self.stats.max_depth_reached.max(node.depth);

            // Check limits
            if self.stats.nodes_explored >= self.config.max_nodes {
                return SolverResult::Unknown;
            }
            if node.depth >= self.config.max_depth {
                // Pruned due to depth limit, not proven infeasible.
                fully_explored = false;
                continue;
            }

            // Snapshot the current base problem (original constraints plus
            // any Gomory cuts accumulated so far) and rebuild a solver
            // scoped to exactly this node's own branch path.
            let Some(snapshot) = self.snapshot_problem() else {
                // Cannot faithfully replay the problem (see
                // `snapshot_problem` docs) – branching cannot be proven
                // sound, so honestly report Unknown instead of guessing.
                return SolverResult::Unknown;
            };
            let mut node_solver = Self::rebuild_solver(&snapshot, &node.path);
            let result = node_solver.solve();

            match result {
                SolverResult::Unsat => {
                    // This branch is infeasible - backtrack
                    continue;
                }
                SolverResult::Unknown => {
                    // Inconclusive - try other branches, but remember we
                    // cannot claim full exploration.
                    fully_explored = false;
                    continue;
                }
                SolverResult::Sat => {
                    // Check if solution is integer
                    if let Some(model) = node_solver.get_model() {
                        if self.is_integer_solution(&model) {
                            // Found an integer solution! Publish the node's
                            // solver as the authoritative one so
                            // `self.nlsat().get_model()` reflects it.
                            self.stats.integer_solutions += 1;
                            self.nlsat = node_solver;
                            return SolverResult::Sat;
                        }

                        // If cutting planes are enabled, attempt to cut off
                        // the fractional LP solution before branching. A
                        // Gomory cut tightens the relaxation and can prune
                        // many branches. Cuts are asserted onto the shared
                        // base solver (never onto `node_solver`, which is
                        // scoped to this branch only) since they remain
                        // valid for the entire integer hull.
                        if self.config.enable_cutting_planes {
                            let _ = self.add_cutting_plane(&model);
                        }

                        // Solution is not integer - need to branch
                        if let Some(branch_var) = self.select_branching_variable(&model) {
                            // Get current value of branch variable
                            if let Some(value) = model.arith_value(branch_var) {
                                // Create two branches: x <= floor(value) and x >= ceil(value)
                                let (floor_val, ceil_val) = self.floor_ceil(value);

                                // Push ceil branch first (stack is LIFO, so will explore floor first)
                                if ceil_val > floor_val {
                                    Self::push_branch(
                                        &mut stack, &node, branch_var, &ceil_val,
                                        true, // >= ceil
                                    );
                                }

                                // Push floor branch
                                Self::push_branch(
                                    &mut stack, &node, branch_var, &floor_val,
                                    false, // <= floor
                                );
                            }
                        } else {
                            // `is_integer_solution` above rejected this model
                            // as non-integral, yet `select_branching_variable`
                            // (which uses the same exact rational test for
                            // candidacy) found no branchable variable. That
                            // happens for real when the relaxation pinned an
                            // integer-typed variable to an exact *algebraic*
                            // point: irrational, so certainly not an integer,
                            // but with no rational value to take a floor and
                            // ceiling of, so nothing to branch on either.
                            // Branching on an algebraic point's approximation
                            // is a later phase. Either way this node's fate is
                            // genuinely unresolved -- it must NOT be silently
                            // dropped as if it were refuted, or the search
                            // could wrongly conclude Unsat once the stack
                            // empties.
                            fully_explored = false;
                            continue;
                        }
                    }
                }
            }
        }

        // Exhausted search space. Only report Unsat if every branch was
        // conclusively refuted; otherwise some region of the search space
        // was never actually ruled out.
        if fully_explored {
            SolverResult::Unsat
        } else {
            SolverResult::Unknown
        }
    }

    /// Select which variable to branch on.
    ///
    /// Candidacy is gated on the *exact* rational integrality test
    /// (`!value.is_integer()`), matching [`Self::is_integer_solution`]'s
    /// authoritative soundness gate. It intentionally does NOT reuse the
    /// lossy f64 `int_tolerance` window: a value that is f64-near-integer
    /// but not exactly integral (e.g. `1_000_000_000_001 /
    /// 1_000_000_000_000`) is rejected by `is_integer_solution` and must
    /// still be selectable here, or the search would find no candidate for
    /// a genuinely fractional node and silently drop it (see the NIA-3
    /// audit finding). A variable may be selected again after already
    /// having been branched on -- see the `path` doc comment on
    /// [`BranchNode`] for why that remains sound and terminating.
    fn select_branching_variable(&self, model: &Model) -> Option<Var> {
        let mut candidates: Vec<(Var, BigRational, f64)> = Vec::new();

        for var in 0..self.nlsat.num_arith_vars() {
            // Skip if not integer-typed
            if !self.is_integer_var(var) {
                continue;
            }

            // Get value from model.
            if let Some(value) = model.arith_value(var)
                && !value.is_integer()
            {
                // `frac` is used only to rank candidates by "how
                // fractional" they are for the search-order heuristics
                // below (ties broken by proximity to 0.5, etc.); it is
                // non-authoritative, so the f64 approximation is fine
                // here even though it was wrong as a candidacy gate.
                let frac = self.fractional_part(value);
                candidates.push((var, value.clone(), frac));
            }
        }

        if candidates.is_empty() {
            return None;
        }

        // Select based on strategy
        match self.config.branching_strategy {
            BranchingStrategy::MostFractional => {
                // Pick variable with fractional part closest to 0.5
                candidates.sort_by(|a, b| {
                    let dist_a = (a.2 - 0.5).abs();
                    let dist_b = (b.2 - 0.5).abs();
                    dist_a
                        .partial_cmp(&dist_b)
                        .unwrap_or(std::cmp::Ordering::Equal)
                });
                Some(candidates[0].0)
            }
            BranchingStrategy::LeastFractional => {
                // Pick variable with smallest fractional part
                candidates
                    .sort_by(|a, b| a.2.partial_cmp(&b.2).unwrap_or(std::cmp::Ordering::Equal));
                Some(candidates[0].0)
            }
            BranchingStrategy::FirstFractional => Some(candidates[0].0),
            BranchingStrategy::SmallestDomain => {
                // For now, just pick first (domain analysis would require more info)
                Some(candidates[0].0)
            }
        }
    }

    /// Push a child branch node onto the stack, recording the new bound
    /// constraint in its `path` (relative to the shared base problem).
    ///
    /// Unlike the old design, this never touches any [`NlsatSolver`]
    /// directly: the constraint is only materialized when the node is
    /// popped and solved via [`Self::rebuild_solver`], which keeps sibling
    /// branches from ever seeing each other's bounds.
    fn push_branch(
        stack: &mut Vec<BranchNode>,
        parent: &BranchNode,
        var: Var,
        bound: &BigRational,
        is_lower: bool, // true for x >= bound, false for x <= bound
    ) {
        let mut new_path = parent.path.clone();
        new_path.push((var, bound.clone(), is_lower));

        stack.push(BranchNode {
            level: parent.level + 1,
            depth: parent.depth + 1,
            path: new_path,
        });
    }

    /// Check if a model satisfies all integer constraints.
    ///
    /// This is the authoritative soundness gate for branch-and-bound: once it
    /// returns `true`, the caller reports `model` as the solver's final `Sat`
    /// answer, so it must check *exact* integrality (`BigRational::is_integer`,
    /// i.e. denominator `== 1` in lowest terms) rather than an f64-tolerance
    /// heuristic. Such a heuristic would convert the exact rational to `f64`
    /// (itself precision-losing for large numerators/denominators) and accept
    /// anything within `int_tolerance` of a whole number, so a genuinely
    /// fractional value such as `1_000_000_000_001 / 1_000_000_000_000` would
    /// be wrongly reported as an integer solution, making the solver return
    /// `Sat` with a model that does not actually satisfy the integrality
    /// constraint. Every soundness-relevant integrality check in this module
    /// -- this method and [`Self::select_branching_variable`]'s candidacy
    /// gate -- uses the same exact test for that reason; only the
    /// non-authoritative candidate-ranking heuristic
    /// ([`Self::fractional_part`], used solely to order/tie-break already-
    /// exact-confirmed candidates) remains `f64`-based, since an approximate
    /// ranking only affects search efficiency, never correctness.
    fn is_integer_solution(&self, model: &Model) -> bool {
        for var in 0..self.nlsat.num_arith_vars() {
            if !self.is_integer_var(var) {
                continue; // Skip real variables
            }

            // An exact real-algebraic witness (`√2`) is irrational, so it is
            // never an integer -- and `arith_value` deliberately reports it as
            // absent (see `nixie_nlsat::solver::Model`). Without this check the
            // loop below would skip the variable and read "no rational value"
            // as "no integrality violation", making QF_NIA `x*x = 2` come back
            // Sat. The relaxation being algebraically satisfiable says nothing
            // about the integer problem.
            if model.arith_point(var).is_some_and(|p| !p.is_rational()) {
                return false;
            }

            if let Some(value) = model.arith_value(var)
                && !value.is_integer()
            {
                return false;
            }
        }
        true
    }

    /// Get the fractional part of a rational number.
    ///
    /// Non-authoritative: used only to rank already exact-confirmed
    /// fractional candidates in [`Self::select_branching_variable`] (e.g.
    /// picking the one closest to `0.5` for [`BranchingStrategy::MostFractional`]).
    /// Never used as an integrality *test* -- see [`Self::is_integer_solution`].
    fn fractional_part(&self, value: &BigRational) -> f64 {
        // Convert to f64 for fractional part calculation
        let val_f64 = value.numer().to_f64().unwrap_or(0.0) / value.denom().to_f64().unwrap_or(1.0);
        (val_f64 - val_f64.floor()).abs()
    }

    /// Compute floor and ceiling of a rational number.
    ///
    /// Uses [`BigRational::floor`]/[`BigRational::ceil`] rather than raw
    /// `BigInt` division, which truncates toward zero and gives the wrong
    /// answer for negative non-integral values (e.g. `-3/2` truncates to
    /// `-1`, but `floor(-3/2) == -2`). A branch bound of `x <= -1` would
    /// fail to exclude the fractional relaxation point `x = -1.5`, causing
    /// branch-and-bound to loop on the same fractional solution.
    fn floor_ceil(&self, value: &BigRational) -> (BigRational, BigRational) {
        (value.floor(), value.ceil())
    }

    /// Get statistics.
    pub fn stats(&self) -> &NiaStats {
        &self.stats
    }

    /// Attempt to add Gomory cutting planes to eliminate the current
    /// fractional solution.
    ///
    /// This is a deliberate, honest no-op: it always returns `false` and
    /// never touches `self.nlsat`. A prior implementation built a
    /// fabricated "row" for `nixie_math::lp::cutting_planes::
    /// CuttingPlaneGenerator::generate_gomory_cut`, consisting solely of
    /// the identity term `coefficient 1 for var, RHS = value`. That is not
    /// a real simplex-tableau row (which must express a
    /// *basic* fractional variable as a combination of the problem's
    /// *non-basic* variables); a coefficient of exactly `1` always has zero
    /// fractional part, so the generator's cut was always empty and the
    /// call was dead code in practice. Worse, had a non-empty cut ever come
    /// out of a fabricated row, asserting it permanently onto the shared
    /// `self.nlsat` (as the old code did) would have been UNSOUND: the
    /// resulting "cut" would not actually be implied by the problem's real
    /// constraints, so it could exclude genuine integer solutions and turn
    /// a satisfiable problem into a reported `Unsat`.
    ///
    /// [`NlsatSolver`] is a CAD-based nonlinear decision procedure, not a
    /// simplex/LP engine, so it has no tableau to derive a real Gomory row
    /// from; producing one would require building a separate LP-relaxation
    /// subsystem, which is out of scope here. `nixie-theories`'s LIA solver
    /// (`lia/cuts.rs`) is a different situation: it does maintain a real
    /// simplex tableau, and its GMI/Chvatal-Gomory cut generator derives
    /// genuine tableau-backed inequalities from it, wired into
    /// `LiaSolver::check` as root-node cuts. That machinery has no
    /// counterpart here -- there is no tableau in this module to feed it --
    /// so `add_cutting_plane` stays a documented no-op rather than
    /// fabricating an unsound cut from a non-tableau "row". The
    /// tableau-backed nonlinear cut engine, when one lands, is expected at
    /// `nixie_theories::arithmetic::nla`; until then, branch-and-bound alone
    /// (see `Self::branch_and_bound`) remains sound and, for bounded
    /// problems, complete without cutting planes here.
    ///
    /// Kept as a callable method (rather than deleted outright) so
    /// `NiaConfig::enable_cutting_planes` remains a harmless, meaningful
    /// toggle for existing callers and so a future tableau-backed
    /// implementation has a stable call site to land in;
    /// `stats().cutting_planes` is never incremented by this method.
    pub(crate) fn add_cutting_plane(&mut self, _model: &Model) -> bool {
        false
    }
}

impl Default for NiaSolver {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod dbg_tests;
