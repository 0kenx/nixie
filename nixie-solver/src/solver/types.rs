//! Types and data structures for the SMT solver

#[allow(unused_imports)]
use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId, TermKind, TermManager};
use nixie_sat::{Lit, RestartStrategy, Var};
use num_rational::Rational64;
use num_traits::{CheckedEuclid, Zero};
use smallvec::SmallVec;

/// Proof step for resolution-based proofs
#[derive(Debug, Clone)]
pub enum ProofStep {
    /// Input clause (from the original formula)
    Input {
        /// Clause index
        index: u32,
        /// The clause (as a disjunction of literals)
        clause: Vec<Lit>,
    },
    /// Resolution step
    Resolution {
        /// Index of this proof step
        index: u32,
        /// Left parent clause index
        left: u32,
        /// Right parent clause index
        right: u32,
        /// Pivot variable (the variable resolved on)
        pivot: Var,
        /// Resulting clause
        clause: Vec<Lit>,
    },
    /// Theory lemma (from a theory solver)
    TheoryLemma {
        /// Index of this proof step
        index: u32,
        /// The theory that produced this lemma
        theory: String,
        /// The lemma clause
        clause: Vec<Lit>,
        /// Explanation terms
        explanation: Vec<TermId>,
    },
}

/// A proof of unsatisfiability
#[derive(Debug, Clone)]
pub struct Proof {
    /// Sequence of proof steps leading to the empty clause
    steps: Vec<ProofStep>,
    /// Index of the final empty clause (proving unsat)
    empty_clause_index: Option<u32>,
}

impl Proof {
    /// Create a new empty proof
    #[must_use]
    pub fn new() -> Self {
        Self {
            steps: Vec::new(),
            empty_clause_index: None,
        }
    }

    /// Add a proof step
    pub fn add_step(&mut self, step: ProofStep) {
        self.steps.push(step);
    }

    /// Set the index of the empty clause (final step proving unsat)
    pub fn set_empty_clause(&mut self, index: u32) {
        self.empty_clause_index = Some(index);
    }

    /// Check if the proof is complete (has an empty clause)
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.empty_clause_index.is_some()
    }

    /// Get the number of proof steps
    #[must_use]
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    /// Check if the proof is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// Iterate over all proof steps
    pub fn steps(&self) -> impl Iterator<Item = &ProofStep> {
        self.steps.iter()
    }

    /// Format the proof as a string (for debugging or output)
    #[must_use]
    pub fn format(&self) -> String {
        let mut result = String::from("(proof\n");
        for step in &self.steps {
            match step {
                ProofStep::Input { index, clause } => {
                    result.push_str(&format!("  (input {} {:?})\n", index, clause));
                }
                ProofStep::Resolution {
                    index,
                    left,
                    right,
                    pivot,
                    clause,
                } => {
                    result.push_str(&format!(
                        "  (resolution {} {} {} {:?} {:?})\n",
                        index, left, right, pivot, clause
                    ));
                }
                ProofStep::TheoryLemma {
                    index,
                    theory,
                    clause,
                    ..
                } => {
                    result.push_str(&format!(
                        "  (theory-lemma {} {} {:?})\n",
                        index, theory, clause
                    ));
                }
            }
        }
        if let Some(idx) = self.empty_clause_index {
            result.push_str(&format!("  (empty-clause {})\n", idx));
        }
        result.push_str(")\n");
        result
    }
}

impl Default for Proof {
    fn default() -> Self {
        Self::new()
    }
}

/// Represents a theory constraint associated with a boolean variable
#[derive(Debug, Clone)]
#[allow(dead_code)]
pub(crate) enum Constraint {
    /// Equality constraint: lhs = rhs
    Eq(TermId, TermId),
    /// Disequality constraint: lhs != rhs (negation of equality)
    Diseq(TermId, TermId),
    /// Less-than constraint: lhs < rhs
    Lt(TermId, TermId),
    /// Less-than-or-equal constraint: lhs <= rhs
    Le(TermId, TermId),
    /// Greater-than constraint: lhs > rhs
    Gt(TermId, TermId),
    /// Greater-than-or-equal constraint: lhs >= rhs
    Ge(TermId, TermId),
    /// Boolean-valued uninterpreted function application.
    /// When the SAT solver assigns this variable true/false, we must inform
    /// the EUF solver so that congruence closure can detect conflicts
    /// (e.g., `t(m) = true` and `t(co) = false` but `m = co`).
    BoolApp(TermId),
}

/// Type of arithmetic constraint
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArithConstraintType {
    /// Less than (<)
    Lt,
    /// Less than or equal (<=)
    Le,
    /// Greater than (>)
    Gt,
    /// Greater than or equal (>=)
    Ge,
}

/// Parsed arithmetic constraint with extracted linear expression
/// Represents: sum of (term, coefficient) <= constant OR < constant (if strict)
#[derive(Debug, Clone)]
pub(crate) struct ParsedArithConstraint {
    /// Linear terms: (variable_term, coefficient)
    pub(crate) terms: SmallVec<[(TermId, Rational64); 4]>,
    /// Constant bound (RHS)
    pub(crate) constant: Rational64,
    /// Type of constraint
    pub(crate) constraint_type: ArithConstraintType,
    /// The original term (for conflict explanation)
    pub(crate) reason_term: TermId,
    /// True only for equality atoms parsed with the `Le` placeholder
    /// (`encode.rs` `TermKind::Eq`): the atom is really an equality whose
    /// disequality meaning is the disjunction `x<y ∨ x>y`, never a single
    /// comparison.  Lets the DL bound-propagator skip these atoms from a
    /// single pass over this map, with no per-atom probe into
    /// `var_to_constraint` (the placeholder is indistinguishable from a
    /// real `Le` via `constraint_type` alone).
    pub(crate) eq_placeholder: bool,
}

/// Polarity of a term in the formula
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Polarity {
    /// Term appears only positively
    Positive,
    /// Term appears only negatively
    Negative,
    /// Term appears in both polarities
    Both,
}

/// Result of SMT solving
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverResult {
    /// Satisfiable
    Sat,
    /// Unsatisfiable
    Unsat,
    /// Unknown (timeout, incomplete, etc.)
    Unknown,
}

/// Theory checking mode
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TheoryMode {
    /// Eager theory checking (check on every assignment)
    Eager,
    /// Lazy theory checking (check only on complete assignments)
    Lazy,
}

/// Whether public solver verdicts must pass an independent certificate gate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CertificationMode {
    /// Use the ordinary solver result and its internal honesty gates.
    #[default]
    Uncertified,
    /// Return `Sat` or `Unsat` only after an independent checker accepts a
    /// concrete model or an LRAT-backed refutation respectively.
    Certified,
}

/// Solver configuration
///
/// Every field is a scalar or a field-less enum, so this is cheap to clone and
/// cheap to compare.  `PartialEq` is part of the contract: the solver's
/// repeated-`check` cache compares two of these to decide whether a previous
/// verdict still answers the caller's question, and a field added here without
/// an equality of its own would silently widen what counts as "the same query".
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolverConfig {
    /// Timeout in milliseconds (0 = no timeout)
    pub timeout_ms: u64,
    /// Exclude a refuted candidate model from the search and re-solve, up to
    /// `max_model_blocking_rounds` times per context scope, instead of
    /// conceding `Unknown` on the first unlucky candidate (upstream #40).
    ///
    /// The blocking clauses are a *search restriction*, not lemmas (the
    /// refutation gate also fires on the evaluator's width limit), so while
    /// any is live a SAT-core `Unsat` is downgraded to `Unknown`.
    pub enable_model_blocking: bool,
    /// Whether pure QF_BV goals route through the unified main core
    /// instead of the eager embedded dispatch. `None` follows the
    /// `NIXIE_BV_DISPATCH_UNIFIED` knob's value when the solver is built
    /// (`Solver::bv_dispatch_unified`; default on); `Some(b)` fixes it for
    /// this solver alone, so two solvers in one process can route
    /// differently (issue #55: the knob is the user's interface, the
    /// config the library's).
    pub bv_dispatch_unified: Option<bool>,
    /// Enable the `Sat` gate's negated-equality collision half
    /// (`crate::solver::Solver::model_refutes_assertions`): a numeric
    /// equality the core committed FALSE whose model values collide is a
    /// definite model refutation.  Default on; the model counter opts out –
    /// its exhaustive-enumeration contract treats every `Unknown` as
    /// end-of-enumeration, and the blocking loop an honest collision fires
    /// would cut counts short.
    pub enable_collision_gate: bool,
    /// NIA-over-LP relaxation engine (`nixie_theories::arithmetic::nla`):
    /// linearize every product into a fresh monic variable, then loop LP
    /// feasibility / exact monic-consistency checks / interval propagation /
    /// McCormick+tangent cuts / exhaustive integer case splits. Converts
    /// previously-`unknown` QF_NIA goals into proof-backed `unsat` and
    /// re-verified `sat`. (Upstream v0.3.3; true everywhere but `minimal`.)
    pub nonlinear_relaxation_engine: bool,
    /// Lifetime budget of model-blocking clauses per context scope.  Each
    /// round is a full re-solve, so the budget bounds a pathological formula's
    /// ability to turn a fast `unknown` into a grind.  (Upstream default: 64.)
    pub max_model_blocking_rounds: usize,
    /// Enable parallel solving
    pub parallel: bool,
    /// Number of threads for parallel solving
    pub num_threads: usize,
    /// Enable proof generation
    pub proof: bool,
    /// Enable model generation
    pub model: bool,
    /// Require independently checked results at the public exit gate.
    pub certification_mode: CertificationMode,
    /// Theory checking mode
    pub theory_mode: TheoryMode,
    /// Enable preprocessing/simplification
    pub simplify: bool,
    /// Maximum number of conflicts before giving up (0 = unlimited)
    pub max_conflicts: u64,
    /// Maximum number of decisions before giving up (0 = unlimited)
    pub max_decisions: u64,
    /// Maximum embedded BV checks per query (0 uses the fixed 250,000 cap).
    /// A caller may lower the cap but cannot raise it.
    pub max_bv_embedded_checks: u64,
    /// Restart strategy for SAT solver
    pub restart_strategy: RestartStrategy,
    /// Enable clause minimization (recursive minimization of learned clauses)
    pub enable_clause_minimization: bool,
    /// Enable learned clause subsumption
    pub enable_clause_subsumption: bool,
    /// Enable variable elimination during preprocessing
    pub enable_variable_elimination: bool,
    /// Variable elimination limit (max clauses to produce)
    pub variable_elimination_limit: usize,
    /// Enable blocked clause elimination during preprocessing
    pub enable_blocked_clause_elimination: bool,
    /// Enable symmetry breaking predicates
    pub enable_symmetry_breaking: bool,
    /// Enable inprocessing (periodic preprocessing during search)
    pub enable_inprocessing: bool,
    /// Inprocessing interval (number of conflicts between inprocessing)
    pub inprocessing_interval: u64,
    /// Cap on the number of ground instances a single bounded-integer
    /// quantifier may be expanded into at assert time (`0` disables the
    /// expansion entirely).
    ///
    /// A quantifier whose own guard pins every bound Int variable to a
    /// concrete finite interval is rewritten into the *logically equivalent*
    /// finite conjunction (`forall`) / disjunction (`exists`) over that
    /// interval, so the ground solver decides it directly instead of MBQI
    /// having to certify it (see the `solver::encode::finite_expand` module).
    /// The product of the per-variable interval widths must not exceed this
    /// cap; a wider box falls through to MBQI unchanged.
    ///
    /// Default: 64 (`DEFAULT_FINITE_EXPANSION_BUDGET`).
    pub finite_expansion_budget: usize,
    /// Run the search-based nonlinear (NIA) model procedure when the
    /// cell-decomposition core returns no verdict. The search can only turn
    /// an `unknown` into a `sat` (never the reverse), so gating it off is a
    /// budget decision rather than a soundness one. Default `true`;
    /// `minimal()` disables it. (Ported from v0.3.2.)
    pub nonlinear_model_search: bool,
    /// Opt-in domain-first branching: feed the branch-priority queue to the
    /// SAT engine as an external branching oracle so theory-relevant
    /// variables are decided first. Default `false`. (Ported from v0.3.2.)
    pub enable_domain_first_branching: bool,
    /// The δ of the transcendental theory's δ-satisfiability, stored in
    /// units of 1e-9 (`(set-option :delta …)`; default 0.001 → 1_000_000)
    /// because `SolverConfig` is `Eq` (the verdict cache compares it by
    /// value).  A constraint `e ⋀ c` is decided against the weakened bound
    /// `c ± δ·(1+|c|)`.  See `docs/TRANS.md`.
    pub trans_delta_nanos: i64,
    /// The transcendental theory's branch-node budget
    /// (`(set-option :trans-max-branches …)`; default 100_000).  Budget
    /// exhaustion answers `unknown`, never a guess.
    pub trans_max_branches: u64,
    /// The transcendental theory's propagation-step budget
    /// (`(set-option :trans-max-propagations …)`; default 8_000_000).
    pub trans_max_propagations: u64,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self::balanced()
    }
}

impl SolverConfig {
    /// Create a configuration optimized for speed (minimal preprocessing)
    /// Best for easy problems or when quick results are needed
    #[must_use]
    pub fn fast() -> Self {
        Self {
            timeout_ms: 0,
            enable_model_blocking: true,
            bv_dispatch_unified: None,
            enable_collision_gate: true,
            nonlinear_relaxation_engine: true,
            max_model_blocking_rounds: 64,
            parallel: false,
            num_threads: 4,
            proof: false,
            model: true,
            certification_mode: CertificationMode::Uncertified,
            theory_mode: TheoryMode::Eager,
            simplify: true, // Keep basic simplification
            max_conflicts: 0,
            max_decisions: 0,
            max_bv_embedded_checks: 0,
            restart_strategy: RestartStrategy::Geometric, // Faster than Glucose
            enable_clause_minimization: true,             // Keep this, it's fast
            enable_clause_subsumption: false,             // Skip for speed
            enable_variable_elimination: false,           // Skip preprocessing
            variable_elimination_limit: 0,
            enable_blocked_clause_elimination: false, // Skip preprocessing
            enable_symmetry_breaking: false,
            enable_inprocessing: false, // No inprocessing for speed
            inprocessing_interval: 0,
            finite_expansion_budget:
                crate::solver::encode::finite_expand::DEFAULT_FINITE_EXPANSION_BUDGET,
            nonlinear_model_search: true,
            enable_domain_first_branching: false,
            trans_delta_nanos: 1_000_000,
            trans_max_branches: 100_000,
            trans_max_propagations: 8_000_000,
        }
    }

    /// Create a balanced configuration (default)
    /// Good balance between preprocessing and solving speed
    #[must_use]
    pub fn balanced() -> Self {
        Self {
            timeout_ms: 0,
            enable_model_blocking: true,
            bv_dispatch_unified: None,
            enable_collision_gate: true,
            nonlinear_relaxation_engine: true,
            max_model_blocking_rounds: 64,
            parallel: false,
            num_threads: 4,
            proof: false,
            model: true,
            certification_mode: CertificationMode::Uncertified,
            theory_mode: TheoryMode::Eager,
            simplify: true,
            max_conflicts: 0,
            max_decisions: 0,
            max_bv_embedded_checks: 0,
            restart_strategy: RestartStrategy::Glucose, // Adaptive restarts
            enable_clause_minimization: true,
            enable_clause_subsumption: true,
            enable_variable_elimination: true,
            variable_elimination_limit: 1000, // Conservative limit
            enable_blocked_clause_elimination: true,
            enable_symmetry_breaking: false, // Still expensive
            enable_inprocessing: true,
            // 2000 since 2026-11-19: measured on the SMT path (the DIMACS
            // presets keep their own values – this field reaches the
            // embedded core through `Solver::with_config` only).  The
            // response is monotone-deterministic on the long-conflict
            // classes (duthen-50: 70575 -> 53399 -> 34305 conflicts at
            // 10000/5000/2000) and the win survives the matched null
            // (treatment 34305 vs lag-2-budget null 44229 at the same
            // density); 141/170 stratified-sample cells are bit-identical
            // (under 2000 conflicts, no round ever fires), the 29 affected
            // cells go 27 -> 28 solved at the 10 s cap (+duthen-50 and
            // lfsr_008_079_032 gained, -Sage2/bench_3142 boundary churn,
            // 0 verdict disagreements).  `NIXIE_SMT_INPROC_INT` overrides;
            // `NIXIE_SMT_NO_INPROC=1` disables mid-search inprocessing
            // outright (the screening arm that refuted the off-default:
            // duthen-50 12.2 s vs 16.9 s without).
            inprocessing_interval: 2000,
            finite_expansion_budget:
                crate::solver::encode::finite_expand::DEFAULT_FINITE_EXPANSION_BUDGET,
            nonlinear_model_search: true,
            enable_domain_first_branching: false,
            trans_delta_nanos: 1_000_000,
            trans_max_branches: 100_000,
            trans_max_propagations: 8_000_000,
        }
    }

    /// Create a configuration optimized for hard problems
    /// Uses aggressive preprocessing and symmetry breaking
    #[must_use]
    pub fn thorough() -> Self {
        Self {
            timeout_ms: 0,
            enable_model_blocking: true,
            bv_dispatch_unified: None,
            enable_collision_gate: true,
            nonlinear_relaxation_engine: true,
            max_model_blocking_rounds: 64,
            parallel: false,
            num_threads: 4,
            proof: false,
            model: true,
            certification_mode: CertificationMode::Uncertified,
            theory_mode: TheoryMode::Eager,
            simplify: true,
            max_conflicts: 0,
            max_decisions: 0,
            max_bv_embedded_checks: 0,
            restart_strategy: RestartStrategy::Glucose,
            enable_clause_minimization: true,
            enable_clause_subsumption: true,
            enable_variable_elimination: true,
            variable_elimination_limit: 5000, // More aggressive
            enable_blocked_clause_elimination: true,
            enable_symmetry_breaking: true, // Enable for hard problems
            enable_inprocessing: true,
            inprocessing_interval: 5000, // More frequent inprocessing
            finite_expansion_budget:
                crate::solver::encode::finite_expand::DEFAULT_FINITE_EXPANSION_BUDGET,
            nonlinear_model_search: true,
            enable_domain_first_branching: false,
            trans_delta_nanos: 1_000_000,
            trans_max_branches: 100_000,
            trans_max_propagations: 8_000_000,
        }
    }

    /// Create a minimal configuration (almost all features disabled)
    /// Useful for debugging or when you want full control
    #[must_use]
    pub fn minimal() -> Self {
        Self {
            timeout_ms: 0,
            // `minimal` opts out (upstream #40: on everywhere except here).
            enable_model_blocking: false,
            bv_dispatch_unified: None,
            enable_collision_gate: false,
            nonlinear_relaxation_engine: false,
            max_model_blocking_rounds: 0,
            parallel: false,
            num_threads: 1,
            proof: false,
            model: true,
            certification_mode: CertificationMode::Uncertified,
            theory_mode: TheoryMode::Lazy, // Lazy for minimal overhead
            simplify: false,
            max_conflicts: 0,
            max_decisions: 0,
            max_bv_embedded_checks: 0,
            restart_strategy: RestartStrategy::Geometric,
            enable_clause_minimization: false,
            enable_clause_subsumption: false,
            enable_variable_elimination: false,
            variable_elimination_limit: 0,
            enable_blocked_clause_elimination: false,
            enable_symmetry_breaking: false,
            enable_inprocessing: false,
            inprocessing_interval: 0,
            // `minimal()` disables every optional rewrite; the caller asked for
            // full control, so quantifiers keep their plain MBQI path.
            finite_expansion_budget: 0,
            nonlinear_model_search: false,
            enable_domain_first_branching: false,
            trans_delta_nanos: 1_000_000,
            trans_max_branches: 100_000,
            trans_max_propagations: 8_000_000,
        }
    }

    /// Enable proof generation
    #[must_use]
    pub fn with_proof(mut self) -> Self {
        self.proof = true;
        self
    }

    /// Set timeout in milliseconds
    #[must_use]
    pub fn with_timeout(mut self, timeout_ms: u64) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    /// Set maximum number of conflicts
    #[must_use]
    pub fn with_max_conflicts(mut self, max_conflicts: u64) -> Self {
        self.max_conflicts = max_conflicts;
        self
    }

    /// Set maximum number of decisions
    #[must_use]
    pub fn with_max_decisions(mut self, max_decisions: u64) -> Self {
        self.max_decisions = max_decisions;
        self
    }

    /// Enable parallel solving
    #[must_use]
    pub fn with_parallel(mut self, num_threads: usize) -> Self {
        self.parallel = true;
        self.num_threads = num_threads;
        self
    }

    /// Set restart strategy
    #[must_use]
    pub fn with_restart_strategy(mut self, strategy: RestartStrategy) -> Self {
        self.restart_strategy = strategy;
        self
    }

    /// Set theory mode
    #[must_use]
    pub fn with_theory_mode(mut self, mode: TheoryMode) -> Self {
        self.theory_mode = mode;
        self
    }

    /// Require independently certified `Sat` and `Unsat` verdicts.
    #[must_use]
    pub fn certified(mut self) -> Self {
        self.certification_mode = CertificationMode::Certified;
        self
    }
}

/// Solver statistics
#[derive(Debug, Clone, Default)]
pub struct Statistics {
    /// Productive array-refinement rounds in the most recent query.
    pub array_refinement_rounds: u64,
    /// New array lemma instances asserted in the most recent query.
    pub array_lemma_instances: u64,
    /// Embedded BV checks attempted in the most recent query.
    pub bv_embedded_checks: u64,
    /// Number of decisions made
    pub decisions: u64,
    /// Model-blocking clauses asserted by
    /// `solver::model_blocking` (upstream #40).
    pub model_blocking_clauses: u64,
    /// Number of conflicts encountered
    pub conflicts: u64,
    /// Number of propagations performed
    pub propagations: u64,
    /// Number of restarts performed
    pub restarts: u64,
    /// Number of learned clauses
    pub learned_clauses: u64,
    /// Number of theory propagations
    pub theory_propagations: u64,
    /// Number of theory conflicts
    pub theory_conflicts: u64,
}

impl Statistics {
    /// Create new statistics with all counters set to zero
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Reset all statistics
    pub fn reset(&mut self) {
        *self = Self::default();
    }
}

/// A model (assignment to variables)
#[derive(Debug, Clone)]
pub struct Model {
    /// Variable assignments
    assignments: FxHashMap<TermId, TermId>,
    defaulted: crate::prelude::FxHashSet<TermId>,
}

impl Model {
    /// Create a new empty model
    #[must_use]
    pub fn new() -> Self {
        Self {
            assignments: FxHashMap::default(),
            defaulted: crate::prelude::FxHashSet::default(),
        }
    }

    /// Get the value of a term in the model
    #[must_use]
    pub fn get(&self, term: TermId) -> Option<TermId> {
        self.assignments.get(&term).copied()
    }

    /// Set a value in the model
    /// Drop `term`'s assignment (if any).  The preprocess-reconstruction
    /// replay uses this to clear a *defaulted* entry before installing the
    /// definition-derived value (`build_model` completes unconstrained
    /// constants with sort defaults, and the replay's skip-if-assigned
    /// would otherwise keep the default).
    pub fn remove(&mut self, term: TermId) {
        self.assignments.remove(&term);
        self.defaulted.remove(&term);
    }

    /// Assign `term` to `value`.
    pub fn set(&mut self, term: TermId, value: TermId) {
        self.assignments.insert(term, value);
        self.defaulted.remove(&term);
    }

    /// Whether the value was chosen without a solver constraint.
    pub(crate) fn is_defaulted(&self, term: TermId) -> bool {
        self.defaulted.contains(&term)
    }

    /// Record an unconstrained completion, distinct from a solved assignment.
    pub(crate) fn set_default(&mut self, term: TermId, value: TermId) {
        self.set(term, value);
        self.defaulted.insert(term);
    }

    /// Minimize the model by removing redundant assignments
    /// Returns a new minimized model containing only essential assignments
    pub fn minimize(&self, essential_vars: &[TermId]) -> Model {
        let mut minimized = Model::new();

        // Only keep assignments for essential variables
        for &var in essential_vars {
            if let Some(&value) = self.assignments.get(&var) {
                if self.is_defaulted(var) {
                    minimized.set_default(var, value);
                } else {
                    minimized.set(var, value);
                }
            }
        }

        minimized
    }

    /// Get the number of assignments in the model
    #[must_use]
    pub fn size(&self) -> usize {
        self.assignments.len()
    }

    /// Get the assignments map (for MBQI integration)
    #[must_use]
    pub fn assignments(&self) -> &FxHashMap<TermId, TermId> {
        &self.assignments
    }

    /// Evaluate a term in this model.
    /// Returns the simplified/evaluated term.
    ///
    /// Runs on an explicit heap-allocated frame stack, so nesting depth is
    /// bounded by memory rather than by the native call stack – this is a
    /// public entry point (the `(get-value ...)` path) and callers control
    /// the depth of the terms they hand in.  Shared sub-terms of the
    /// hash-consed DAG are evaluated once per call through a per-call memo
    /// keyed on `TermId` (no binders are descended into, so the memo needs no
    /// binding context); cross-call caching remains `ModelCache`'s job.
    ///
    /// Short-circuit behaviour matches the recursive original exactly:
    /// `and` stops at the first `false` operand, `or` at the first `true`,
    /// and `ite` evaluates only the branch a constant condition selects,
    /// while `=>`, `=`, `-` and the n-ary arithmetic operators evaluate all
    /// of their operands.
    pub fn eval(&self, term: TermId, manager: &mut TermManager) -> TermId {
        if super::sequence::contains(&[term], manager) {
            return super::sequence::evaluate(self, term, manager).unwrap_or(term);
        }
        self.eval_scalar(term, manager)
    }

    pub(super) fn eval_scalar(&self, term: TermId, manager: &mut TermManager) -> TermId {
        let mut memo: FxHashMap<TermId, TermId> = FxHashMap::default();
        let mut frames: Vec<EvalFrame> = Vec::new();
        let mut current = term;

        let mut steps = 0usize;
        'open: loop {
            // Open `current`, descending through operators until some term
            // produces a value.
            let mut value = loop {
                steps += 1;
                if steps > 1_000_000 {
                    return term;
                }
                // Direct model assignment – checked before anything else,
                // exactly as the recursive version did.
                if let Some(val) = self.get(current) {
                    break val;
                }
                if let Some(&val) = memo.get(&current) {
                    break val;
                }
                let Some(t) = manager.get(current).cloned() else {
                    break current;
                };
                match t.kind {
                    // Constants evaluate to themselves.
                    TermKind::True
                    | TermKind::False
                    | TermKind::IntConst(_)
                    | TermKind::RealConst(_)
                    | TermKind::BitVecConst { .. } => break current,

                    // Variables: the model was already consulted above, so an
                    // unassigned variable evaluates to itself.
                    TermKind::Var(_) => break current,

                    TermKind::Not(arg) => {
                        frames.push(EvalFrame::Not { term: current });
                        current = arg;
                    }
                    TermKind::And(args) => match args.first() {
                        Some(&first) => {
                            frames.push(EvalFrame::Connective {
                                term: current,
                                conjunction: true,
                                args,
                                next: 1,
                                acc: Vec::new(),
                            });
                            current = first;
                        }
                        None => break manager.mk_true(),
                    },
                    TermKind::Or(args) => match args.first() {
                        Some(&first) => {
                            frames.push(EvalFrame::Connective {
                                term: current,
                                conjunction: false,
                                args,
                                next: 1,
                                acc: Vec::new(),
                            });
                            current = first;
                        }
                        None => break manager.mk_false(),
                    },
                    TermKind::Implies(lhs, rhs) => {
                        frames.push(EvalFrame::ImpliesLhs { term: current, rhs });
                        current = lhs;
                    }
                    TermKind::Ite(cond, then_br, else_br) => {
                        frames.push(EvalFrame::IteCond {
                            term: current,
                            then_br,
                            else_br,
                        });
                        current = cond;
                    }
                    TermKind::Eq(lhs, rhs) => {
                        frames.push(EvalFrame::EqLhs { term: current, rhs });
                        current = lhs;
                    }
                    // The array theory. Without these, `(get-value)` on an
                    // array term cannot answer: a `select` evaluates to
                    // itself, so every point of a function looks
                    // unconstrained even when a `store` chain pins it. That
                    // is what `docs/studies/2026-09-14-no-model-for-array-\
                    // variables.md` recorded, and it is what a TLA+ sequence
                    // -- a length and a `store` chain -- needs in order to be
                    // read back out of a model at all.
                    TermKind::Select(arr, index) => {
                        frames.push(EvalFrame::SelectArr {
                            term: current,
                            index,
                        });
                        current = arr;
                    }
                    TermKind::Store(arr, index, value) => {
                        frames.push(EvalFrame::StoreArr {
                            term: current,
                            index,
                            value,
                        });
                        current = arr;
                    }
                    // The finite-set theory. A set-sorted VALUE position
                    // folds to the canonical `set.union`-of-`set.singleton`
                    // term (which is what a synthesized model entry holds,
                    // and what `(get-value)`/`(get-model)` print); the
                    // predicates fold to constants. All through the shared
                    // iterative evaluator (`set_model::SetView`), which
                    // resolves opaque sets from this model and compounds
                    // structurally from their operands. An undetermined
                    // answer breaks with `current` – the same honest echo
                    // every other unconstrained term gets.
                    //
                    // A set-sorted `ite` never reaches an arm here: the
                    // generic `Ite` frame above evaluates the condition and
                    // descends into the taken branch, which is itself a set
                    // term and lands in the constructor arm below.
                    TermKind::SetMember(element, set) => {
                        let answer = {
                            let mut view = super::set_model::SetView::new(self, manager);
                            view.member(element, set)
                        };
                        break match answer {
                            Some(true) => manager.mk_true(),
                            Some(false) => manager.mk_false(),
                            None => current,
                        };
                    }
                    TermKind::SetSubset(a, b) => {
                        let answer = {
                            let mut view = super::set_model::SetView::new(self, manager);
                            view.subset(a, b)
                        };
                        break match answer {
                            Some(true) => manager.mk_true(),
                            Some(false) => manager.mk_false(),
                            None => current,
                        };
                    }
                    TermKind::SetCard(set) => {
                        let answer = {
                            let mut view = super::set_model::SetView::new(self, manager);
                            view.card(set)
                        };
                        break match answer {
                            Some(n) => manager.mk_int(num_bigint::BigInt::from(n)),
                            None => current,
                        };
                    }
                    TermKind::SetChoose(set) => {
                        // The chosen element: the choose term's own model
                        // entry (it is an element like any other), else a
                        // member of the set's value, else the echo.
                        if let Some(v) = self.get(current) {
                            break v;
                        }
                        let answer = {
                            let mut view = super::set_model::SetView::new(self, manager);
                            view.elements(set)
                        };
                        break match answer.as_deref() {
                            Some([first, ..]) => *first,
                            _ => current,
                        };
                    }
                    TermKind::SetEmpty(_)
                    | TermKind::SetSingleton(_)
                    | TermKind::SetUniv(_)
                    | TermKind::SetUnion(_, _)
                    | TermKind::SetInter(_, _)
                    | TermKind::SetMinus(_, _)
                    | TermKind::SetComplement(_) => {
                        // The canonical value term: built here, where the
                        // manager is mutable; the element list comes from
                        // the read-only view first so the borrows never
                        // overlap.
                        let elements = {
                            let mut view = super::set_model::SetView::new(self, manager);
                            view.elements(current)
                        };
                        break match (elements, manager.get(current).map(|d| d.sort)) {
                            (Some(mut elements), Some(set_sort)) => {
                                elements.sort_unstable();
                                let mut acc = manager.mk_set_empty_at(set_sort);
                                for &e in &elements {
                                    let singleton = manager.mk_set_singleton(e);
                                    acc = manager.mk_set_union(acc, singleton);
                                }
                                acc
                            }
                            _ => current,
                        };
                    }
                    // `(let ((n v) ...) body)`: substitute the bindings into
                    // the body and evaluate that. encode.rs leaves `let`
                    // un-expanded (it encodes the body with the bound vars
                    // free), so without this arm a let-wrapped assertion is
                    // an opaque leaf to the evaluator – `(get-value)`/
                    // `(get-model)` and the CLI `--validate-model` then can't
                    // reduce it (false-alarm). Each level substitutes one
                    // `let`'s bindings and moves to its body, so this always
                    // makes progress (terms are finite).
                    TermKind::Let { bindings, body } => {
                        let mut substituted = body;
                        for (name, value) in bindings.iter().rev() {
                            substituted = nixie_core::tactic::quantifier::substitute_single_var(
                                manager,
                                substituted,
                                *name,
                                *value,
                            );
                        }
                        current = substituted;
                    }
                    TermKind::Neg(arg) => {
                        frames.push(EvalFrame::Neg { term: current });
                        current = arg;
                    }
                    TermKind::Add(args) => match args.first() {
                        Some(&first) => {
                            frames.push(EvalFrame::Nary {
                                term: current,
                                product: false,
                                args,
                                next: 1,
                                acc: Vec::new(),
                            });
                            current = first;
                        }
                        None => break manager.mk_add(Vec::<TermId>::new()),
                    },
                    TermKind::Sub(lhs, rhs) => {
                        frames.push(EvalFrame::SubLhs { term: current, rhs });
                        current = lhs;
                    }
                    TermKind::Mul(args) => match args.first() {
                        Some(&first) => {
                            frames.push(EvalFrame::Nary {
                                term: current,
                                product: true,
                                args,
                                next: 1,
                                acc: Vec::new(),
                            });
                            current = first;
                        }
                        None => break manager.mk_mul(Vec::<TermId>::new()),
                    },
                    TermKind::Div(lhs, rhs) => {
                        frames.push(EvalFrame::DivModLhs {
                            term: current,
                            rhs,
                            is_div: true,
                        });
                        current = lhs;
                    }
                    TermKind::Mod(lhs, rhs) => {
                        frames.push(EvalFrame::DivModLhs {
                            term: current,
                            rhs,
                            is_div: false,
                        });
                        current = lhs;
                    }

                    TermKind::FfAdd(_)
                    | TermKind::FfMul(_)
                    | TermKind::FfNeg(_)
                    | TermKind::FfBitsum(_) => {
                        let Some(field) = manager.sorts.get(t.sort).and_then(|s| s.finite_field())
                        else {
                            break current;
                        };
                        let assignment = self
                            .assignments
                            .iter()
                            .filter_map(|(&variable, &value)| match &manager.get(value)?.kind {
                                TermKind::FfConst { value, field: seen } if *seen == field => {
                                    Some((variable, value.to_biguint()?))
                                }
                                _ => None,
                            })
                            .collect();
                        let Some(value) = nixie_theories::ff_theory::evaluate_term_exact(
                            manager,
                            field,
                            current,
                            &assignment,
                        ) else {
                            break current;
                        };
                        break manager.mk_ff_const(field, value.into()).unwrap_or(current);
                    }

                    // For other operations, just return the term (the model
                    // was already consulted above).
                    _ => break current,
                }
            };

            // Fold the finished value into the pending frames; a frame that
            // still needs another operand re-enters the open loop.
            loop {
                let Some(frame) = frames.pop() else {
                    return value;
                };
                match frame {
                    EvalFrame::Not { term } => {
                        let arg_is_true = term_kind_is_true(value, manager);
                        let arg_is_false = term_kind_is_false(value, manager);
                        let v = if arg_is_true {
                            manager.mk_false()
                        } else if arg_is_false {
                            manager.mk_true()
                        } else {
                            manager.mk_not(value)
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::Connective {
                        term,
                        conjunction,
                        args,
                        next,
                        mut acc,
                    } => {
                        let is_true = term_kind_is_true(value, manager);
                        let is_false = term_kind_is_false(value, manager);
                        if conjunction && is_false {
                            // `and` short-circuit: remaining operands are not
                            // evaluated, matching the recursive version.
                            let v = manager.mk_false();
                            memo.insert(term, v);
                            value = v;
                            continue;
                        }
                        if !conjunction && is_true {
                            let v = manager.mk_true();
                            memo.insert(term, v);
                            value = v;
                            continue;
                        }
                        // `true` operands of `and` and `false` operands of
                        // `or` are dropped; everything else is kept.
                        let is_neutral = if conjunction { is_true } else { is_false };
                        if !is_neutral {
                            acc.push(value);
                        }
                        if let Some(&child) = args.get(next) {
                            frames.push(EvalFrame::Connective {
                                term,
                                conjunction,
                                args,
                                next: next + 1,
                                acc,
                            });
                            current = child;
                            continue 'open;
                        }
                        let v = match (acc.len(), conjunction) {
                            (0, true) => manager.mk_true(),
                            (0, false) => manager.mk_false(),
                            (1, _) => acc[0],
                            (_, true) => manager.mk_and(acc),
                            (_, false) => manager.mk_or(acc),
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::ImpliesLhs { term, rhs } => {
                        frames.push(EvalFrame::ImpliesRhs {
                            term,
                            lhs_val: value,
                        });
                        current = rhs;
                        continue 'open;
                    }
                    EvalFrame::ImpliesRhs { term, lhs_val } => {
                        let rhs_val = value;
                        let v = if term_kind_is_false(lhs_val, manager) {
                            manager.mk_true()
                        } else if term_kind_is_true(lhs_val, manager) {
                            rhs_val
                        } else if term_kind_is_true(rhs_val, manager) {
                            manager.mk_true()
                        } else {
                            manager.mk_implies(lhs_val, rhs_val)
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::IteCond {
                        term,
                        then_br,
                        else_br,
                    } => {
                        if term_kind_is_true(value, manager) {
                            frames.push(EvalFrame::Forward { term });
                            current = then_br;
                            continue 'open;
                        }
                        if term_kind_is_false(value, manager) {
                            frames.push(EvalFrame::Forward { term });
                            current = else_br;
                            continue 'open;
                        }
                        frames.push(EvalFrame::IteThen {
                            term,
                            cond_val: value,
                            else_br,
                        });
                        current = then_br;
                        continue 'open;
                    }
                    EvalFrame::IteThen {
                        term,
                        cond_val,
                        else_br,
                    } => {
                        frames.push(EvalFrame::IteElse {
                            term,
                            cond_val,
                            then_val: value,
                        });
                        current = else_br;
                        continue 'open;
                    }
                    EvalFrame::IteElse {
                        term,
                        cond_val,
                        then_val,
                    } => {
                        let v = manager.mk_ite(cond_val, then_val, value);
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::Forward { term } => {
                        // The selected branch's value is the `ite`'s value.
                        memo.insert(term, value);
                    }
                    EvalFrame::SelectArr { term, index } => {
                        frames.push(EvalFrame::SelectIdx {
                            term,
                            array_val: value,
                        });
                        current = index;
                        continue 'open;
                    }
                    EvalFrame::SelectIdx { term, array_val } => {
                        let mut read = SelectRead::new(term, array_val, value);
                        match read.advance(None, self, manager) {
                            SelectStep::Need(operand) => {
                                frames.push(EvalFrame::SelectRead(read));
                                current = operand;
                                continue 'open;
                            }
                            SelectStep::Done(result) => {
                                memo.insert(term, result);
                                value = result;
                            }
                        }
                    }
                    EvalFrame::SelectRead(mut read) => {
                        match read.advance(Some(value), self, manager) {
                            SelectStep::Need(operand) => {
                                frames.push(EvalFrame::SelectRead(read));
                                current = operand;
                                continue 'open;
                            }
                            SelectStep::Done(result) => {
                                memo.insert(read.term, result);
                                value = result;
                            }
                        }
                    }
                    EvalFrame::StoreArr {
                        term,
                        index,
                        value: v,
                    } => {
                        frames.push(EvalFrame::StoreIdx {
                            term,
                            array_val: value,
                            value: v,
                        });
                        current = index;
                        continue 'open;
                    }
                    EvalFrame::StoreIdx {
                        term,
                        array_val,
                        value: v,
                    } => {
                        frames.push(EvalFrame::StoreVal {
                            term,
                            array_val,
                            index_val: value,
                        });
                        current = v;
                        continue 'open;
                    }
                    EvalFrame::StoreVal {
                        term,
                        array_val,
                        index_val,
                    } => {
                        let v = manager.mk_store(array_val, index_val, value);
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::EqLhs { term, rhs } => {
                        frames.push(EvalFrame::EqRhs {
                            term,
                            lhs_val: value,
                        });
                        current = rhs;
                        continue 'open;
                    }
                    EvalFrame::EqRhs { term, lhs_val } => {
                        let rhs_val = value;
                        // Simplify boolean equalities with constants:
                        // x = true  => x
                        // x = false => NOT x
                        // true = x  => x
                        // false = x => NOT x
                        let lhs_is_bool = manager
                            .get(lhs_val)
                            .is_some_and(|t| t.sort == manager.sorts.bool_sort);
                        let v = if lhs_val == rhs_val {
                            manager.mk_true()
                        } else if lhs_is_bool && term_kind_is_true(rhs_val, manager) {
                            lhs_val
                        } else if lhs_is_bool && term_kind_is_false(rhs_val, manager) {
                            manager.mk_not(lhs_val)
                        } else if lhs_is_bool && term_kind_is_true(lhs_val, manager) {
                            rhs_val
                        } else if lhs_is_bool && term_kind_is_false(lhs_val, manager) {
                            manager.mk_not(rhs_val)
                        } else {
                            manager.mk_eq(lhs_val, rhs_val)
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::Neg { term } => {
                        // Arithmetic constant folding; the residual case is a
                        // *negation* term.  (The recursive version built a
                        // boolean `not` here – a wrong-operator defect that
                        // produced an ill-sorted term for an unassigned
                        // arithmetic operand.)
                        let folded = match manager.get(value).map(|t| t.kind.clone()) {
                            Some(TermKind::IntConst(n)) => Some(manager.mk_int(-n)),
                            Some(TermKind::RealConst(r)) => Some(manager.mk_real(-r)),
                            _ => None,
                        };
                        let v = match folded {
                            Some(v) => v,
                            None => manager.mk_neg(value),
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::Nary {
                        term,
                        product,
                        args,
                        next,
                        mut acc,
                    } => {
                        acc.push(value);
                        if let Some(&child) = args.get(next) {
                            frames.push(EvalFrame::Nary {
                                term,
                                product,
                                args,
                                next: next + 1,
                                acc,
                            });
                            current = child;
                            continue 'open;
                        }
                        let v = if product {
                            manager.mk_mul(acc)
                        } else {
                            manager.mk_add(acc)
                        };
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::SubLhs { term, rhs } => {
                        frames.push(EvalFrame::SubRhs {
                            term,
                            lhs_val: value,
                        });
                        current = rhs;
                        continue 'open;
                    }
                    EvalFrame::SubRhs { term, lhs_val } => {
                        let v = manager.mk_sub(lhs_val, value);
                        memo.insert(term, v);
                        value = v;
                    }
                    EvalFrame::DivModLhs { term, rhs, is_div } => {
                        frames.push(EvalFrame::DivModRhs {
                            term,
                            lhs_val: value,
                            is_div,
                        });
                        current = rhs;
                        continue 'open;
                    }
                    EvalFrame::DivModRhs {
                        term,
                        lhs_val,
                        is_div,
                    } => {
                        let v = fold_div_mod(lhs_val, value, is_div, manager);
                        memo.insert(term, v);
                        value = v;
                    }
                }
            }
        }
    }
}

/// Whether `term` is interned and its kind is the boolean constant `true`.
fn term_kind_is_true(term: TermId, manager: &TermManager) -> bool {
    manager
        .get(term)
        .is_some_and(|t| matches!(t.kind, TermKind::True))
}

/// Whether `term` is interned and its kind is the boolean constant `false`.
fn term_kind_is_false(term: TermId, manager: &TermManager) -> bool {
    manager
        .get(term)
        .is_some_and(|t| matches!(t.kind, TermKind::False))
}

/// A structural array read suspended on the evaluator's heap stack.
struct SelectRead {
    term: TermId,
    index: TermId,
    seen: FxHashSet<TermId>,
    state: SelectState,
}
enum SelectState {
    Walk(TermId),
    Compare {
        array: TermId,
        base: TermId,
        written: TermId,
    },
    Condition {
        array: TermId,
        then_array: TermId,
        else_array: TermId,
    },
    Value,
}
enum SelectStep {
    Need(TermId),
    Done(TermId),
}
impl SelectRead {
    fn new(term: TermId, array: TermId, index: TermId) -> Self {
        Self {
            term,
            index,
            seen: FxHashSet::default(),
            state: SelectState::Walk(array),
        }
    }
    fn unresolved(&self, array: TermId, model: &Model, manager: &mut TermManager) -> SelectStep {
        let read = manager.mk_select(array, self.index);
        SelectStep::Done(model.get(read).unwrap_or(read))
    }
    fn advance(
        &mut self,
        incoming: Option<TermId>,
        model: &Model,
        manager: &mut TermManager,
    ) -> SelectStep {
        if let Some(value) = incoming {
            match self.state {
                SelectState::Compare {
                    array,
                    base,
                    written,
                } => {
                    if value == self.index {
                        self.state = SelectState::Value;
                        return SelectStep::Need(written);
                    }
                    if !(is_constant(manager, value) && is_constant(manager, self.index)) {
                        return self.unresolved(array, model, manager);
                    }
                    self.state = SelectState::Walk(base);
                }
                SelectState::Condition {
                    array,
                    then_array,
                    else_array,
                } => {
                    if term_kind_is_true(value, manager) {
                        self.state = SelectState::Walk(then_array);
                    } else if term_kind_is_false(value, manager) {
                        self.state = SelectState::Walk(else_array);
                    } else {
                        return self.unresolved(array, model, manager);
                    }
                }
                SelectState::Value => return SelectStep::Done(value),
                SelectState::Walk(array) => return self.unresolved(array, model, manager),
            }
        }
        loop {
            let SelectState::Walk(array) = self.state else {
                return SelectStep::Done(self.term);
            };
            if self.seen.len() >= 1_000_000 || !self.seen.insert(array) {
                return self.unresolved(array, model, manager);
            }
            if let Some(value) = model.get(array)
                && value != array
            {
                self.state = SelectState::Walk(value);
                continue;
            }
            if let Some(default) = super::array_axioms::const_array_default(array, manager) {
                self.state = SelectState::Value;
                return SelectStep::Need(default);
            }
            match manager.get(array).map(|node| &node.kind) {
                Some(TermKind::Store(base, index, written)) => {
                    self.state = SelectState::Compare {
                        array,
                        base: *base,
                        written: *written,
                    };
                    return SelectStep::Need(*index);
                }
                Some(TermKind::Ite(condition, then_array, else_array)) => {
                    self.state = SelectState::Condition {
                        array,
                        then_array: *then_array,
                        else_array: *else_array,
                    };
                    return SelectStep::Need(*condition);
                }
                _ => return self.unresolved(array, model, manager),
            }
        }
    }
}

/// Whether a term is a literal, and so equal to another exactly when it is the
/// same hash-consed term.
fn is_constant(manager: &TermManager, t: TermId) -> bool {
    matches!(
        manager.get(t).map(|x| &x.kind),
        Some(
            TermKind::True
                | TermKind::False
                | TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. }
                | TermKind::StringLit(_)
        )
    )
}

enum EvalFrame {
    SelectRead(SelectRead),
    /// `not` – one operand.
    Not {
        term: TermId,
    },
    /// `and` (`conjunction`) or `or`: operands evaluated left to right with
    /// the recursive version's short-circuiting; `acc` holds the operands
    /// kept so far.
    Connective {
        term: TermId,
        conjunction: bool,
        args: SmallVec<[TermId; 4]>,
        next: usize,
        acc: Vec<TermId>,
    },
    /// `=>` – waiting on the antecedent.
    ImpliesLhs {
        term: TermId,
        rhs: TermId,
    },
    /// `=>` – waiting on the consequent.
    ImpliesRhs {
        term: TermId,
        lhs_val: TermId,
    },
    /// `ite` – waiting on the condition.
    IteCond {
        term: TermId,
        then_br: TermId,
        else_br: TermId,
    },
    /// `ite` with a non-constant condition – waiting on the then-branch.
    IteThen {
        term: TermId,
        cond_val: TermId,
        else_br: TermId,
    },
    /// `ite` with a non-constant condition – waiting on the else-branch.
    IteElse {
        term: TermId,
        cond_val: TermId,
        then_val: TermId,
    },
    /// The child's value *is* this term's value (`ite` on a constant
    /// condition evaluating only the selected branch).
    Forward {
        term: TermId,
    },
    /// `select` – waiting on the array.
    SelectArr {
        term: TermId,
        index: TermId,
    },
    /// `select` – waiting on the index.
    SelectIdx {
        term: TermId,
        array_val: TermId,
    },
    /// `store` – waiting on the array.
    StoreArr {
        term: TermId,
        index: TermId,
        value: TermId,
    },
    /// `store` – waiting on the index.
    StoreIdx {
        term: TermId,
        array_val: TermId,
        value: TermId,
    },
    /// `store` – waiting on the stored value.
    StoreVal {
        term: TermId,
        array_val: TermId,
        index_val: TermId,
    },
    /// `=` – waiting on the left operand.
    EqLhs {
        term: TermId,
        rhs: TermId,
    },
    /// `=` – waiting on the right operand.
    EqRhs {
        term: TermId,
        lhs_val: TermId,
    },
    /// Unary arithmetic negation.
    Neg {
        term: TermId,
    },
    /// n-ary `+` (`product = false`) or `*`; all operands are evaluated.
    Nary {
        term: TermId,
        product: bool,
        args: SmallVec<[TermId; 4]>,
        next: usize,
        acc: Vec<TermId>,
    },
    /// Binary `-` – waiting on the left operand.
    SubLhs {
        term: TermId,
        rhs: TermId,
    },
    /// Binary `-` – waiting on the right operand.
    SubRhs {
        term: TermId,
        lhs_val: TermId,
    },
    /// `div` (`is_div`) or `mod` – waiting on the dividend.
    DivModLhs {
        term: TermId,
        rhs: TermId,
        is_div: bool,
    },
    /// `div` (`is_div`) or `mod` – waiting on the divisor.
    DivModRhs {
        term: TermId,
        lhs_val: TermId,
        is_div: bool,
    },
}

/// Fold a constant `div`/`mod` (Euclidean semantics) for `Model::eval`; rebuild
/// the term structurally when either operand is not a literal constant. Ports
/// v0.3.2's get-value fix so `(get-value ((div 7 2)))` evaluates to `3` instead
/// of echoing the term.
fn fold_div_mod(lhs: TermId, rhs: TermId, is_div: bool, manager: &mut TermManager) -> TermId {
    // `Model::eval`'s own `Add`/`Sub`/`Mul`/`Neg` handling rebuilds a compound
    // arithmetic operand structurally rather than numerically folding it; a
    // divisor written as an expression (`(mod x (- (* 2 3) 1))`) would otherwise
    // reach here still unfolded. Simplifying both operands first closes that.
    let lhs = manager.simplify(lhs);
    let rhs = manager.simplify(rhs);
    match (
        manager.get(lhs).map(|t| t.kind.clone()),
        manager.get(rhs).map(|t| t.kind.clone()),
    ) {
        (Some(TermKind::IntConst(a)), Some(TermKind::IntConst(b))) if !b.is_zero() => {
            let folded = if is_div {
                a.checked_div_euclid(&b)
            } else {
                a.checked_rem_euclid(&b)
            };
            match folded {
                Some(v) => manager.mk_int(v),
                None => rebuild_div_mod(lhs, rhs, is_div, manager),
            }
        }
        (Some(TermKind::RealConst(a)), Some(TermKind::RealConst(b))) if is_div && !b.is_zero() => {
            manager.mk_real(a / b)
        }
        _ => rebuild_div_mod(lhs, rhs, is_div, manager),
    }
}

/// Structural fallback for `fold_div_mod` when the operands are not constant.
fn rebuild_div_mod(lhs: TermId, rhs: TermId, is_div: bool, manager: &mut TermManager) -> TermId {
    if is_div {
        manager.mk_div(lhs, rhs)
    } else {
        manager.mk_mod(lhs, rhs)
    }
}

impl Default for Model {
    fn default() -> Self {
        Self::new()
    }
}

impl Model {
    /// Pretty print the model in SMT-LIB2 format
    #[cfg(feature = "std")]
    pub fn pretty_print(&self, manager: &TermManager) -> String {
        if self.assignments.is_empty() {
            return "(model)".to_string();
        }

        let mut lines = vec!["(model".to_string()];
        let printer = nixie_core::smtlib::Printer::new(manager);

        for (&var, &value) in &self.assignments {
            if let Some(term) = manager.get(var) {
                // Only print top-level variables, not internal encoding variables
                if let TermKind::Var(name) = &term.kind {
                    let sort_str = Self::format_sort(term.sort, manager);
                    let value_str = printer.print_term(value);
                    // Use Debug format for the symbol name
                    let name_str = format!("{:?}", name);
                    lines.push(format!(
                        "  (define-fun {} () {} {})",
                        name_str, sort_str, value_str
                    ));
                }
            }
        }
        lines.push(")".to_string());
        lines.join("\n")
    }

    /// Format a sort ID to its SMT-LIB2 representation
    fn format_sort(sort: nixie_core::sort::SortId, manager: &TermManager) -> String {
        if sort == manager.sorts.bool_sort {
            "Bool".to_string()
        } else if sort == manager.sorts.int_sort {
            "Int".to_string()
        } else if sort == manager.sorts.real_sort {
            "Real".to_string()
        } else if let Some(s) = manager.sorts.get(sort) {
            if let Some(w) = s.bitvec_width() {
                format!("(_ BitVec {})", w)
            } else {
                "Unknown".to_string()
            }
        } else {
            "Unknown".to_string()
        }
    }
}

/// A named assertion for unsat core tracking
#[derive(Debug, Clone)]
pub struct NamedAssertion {
    /// The assertion term (kept for potential future use in minimization)
    #[allow(dead_code)]
    pub term: TermId,
    /// The name (if any)
    pub name: Option<String>,
    /// Index of this assertion
    pub index: u32,
}

/// An unsat core - a minimal set of assertions that are unsatisfiable
#[derive(Debug, Clone)]
pub struct UnsatCore {
    /// The names of assertions in the core
    pub names: Vec<String>,
    /// The indices of assertions in the core
    pub indices: Vec<u32>,
}

impl UnsatCore {
    /// Create a new empty unsat core
    #[must_use]
    pub fn new() -> Self {
        Self {
            names: Vec::new(),
            indices: Vec::new(),
        }
    }

    /// Check if the core is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.indices.is_empty()
    }

    /// Get the number of assertions in the core
    #[must_use]
    pub fn len(&self) -> usize {
        self.indices.len()
    }
}

impl Default for UnsatCore {
    fn default() -> Self {
        Self::new()
    }
}

/// Cached FP constraint data for a single assertion term.
#[derive(Debug, Clone)]
pub struct FpConstraintData {
    pub additions: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    pub divisions: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    pub multiplications: Vec<(TermId, TermId, TermId, TermId, RoundingMode)>,
    pub comparisons: Vec<(TermId, TermId, bool)>,
    pub equalities: Vec<(TermId, TermId)>,
    pub literals: FxHashMap<TermId, f64>,
    pub rounding_add_results: FxHashMap<(TermId, TermId, RoundingMode), TermId>,
    pub is_zero: FxHashSet<TermId>,
    pub is_positive: FxHashSet<TermId>,
    pub is_negative: FxHashSet<TermId>,
    pub not_nan: FxHashSet<TermId>,
    pub gt_comparisons: Vec<(TermId, TermId)>,
    pub lt_comparisons: Vec<(TermId, TermId)>,
    pub conversions: Vec<(TermId, u32, u32, TermId)>,
    pub real_to_fp_conversions: Vec<(TermId, u32, u32, TermId)>,
    pub subtractions: Vec<(TermId, TermId, TermId)>,
}

impl FpConstraintData {
    #[must_use]
    pub fn new() -> Self {
        Self {
            additions: Vec::new(),
            divisions: Vec::new(),
            multiplications: Vec::new(),
            comparisons: Vec::new(),
            equalities: Vec::new(),
            literals: FxHashMap::default(),
            rounding_add_results: FxHashMap::default(),
            is_zero: FxHashSet::default(),
            is_positive: FxHashSet::default(),
            is_negative: FxHashSet::default(),
            not_nan: FxHashSet::default(),
            gt_comparisons: Vec::new(),
            lt_comparisons: Vec::new(),
            conversions: Vec::new(),
            real_to_fp_conversions: Vec::new(),
            subtractions: Vec::new(),
        }
    }

    #[must_use]
    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.additions.is_empty()
            && self.divisions.is_empty()
            && self.multiplications.is_empty()
            && self.comparisons.is_empty()
            && self.equalities.is_empty()
    }

    pub fn merge(&mut self, other: &FpConstraintData) {
        self.additions.extend_from_slice(&other.additions);
        self.divisions.extend_from_slice(&other.divisions);
        self.multiplications
            .extend_from_slice(&other.multiplications);
        self.comparisons.extend_from_slice(&other.comparisons);
        self.equalities.extend_from_slice(&other.equalities);
        for (&k, &v) in &other.literals {
            self.literals.insert(k, v);
        }
        for (&k, &v) in &other.rounding_add_results {
            self.rounding_add_results.insert(k, v);
        }
        self.is_zero.extend(other.is_zero.iter().copied());
        self.is_positive.extend(other.is_positive.iter().copied());
        self.is_negative.extend(other.is_negative.iter().copied());
        self.not_nan.extend(other.not_nan.iter().copied());
        self.gt_comparisons.extend_from_slice(&other.gt_comparisons);
        self.lt_comparisons.extend_from_slice(&other.lt_comparisons);
        self.conversions.extend_from_slice(&other.conversions);
        self.real_to_fp_conversions
            .extend_from_slice(&other.real_to_fp_conversions);
        self.subtractions.extend_from_slice(&other.subtractions);
    }
}

impl Default for FpConstraintData {
    fn default() -> Self {
        Self::new()
    }
}

/// Lazy model evaluation cache.
#[derive(Debug)]
#[allow(dead_code)]
pub struct ModelCache {
    model: Model,
    eval_cache: FxHashMap<TermId, TermId>,
    cache_hits: u64,
    cache_misses: u64,
}

#[allow(dead_code)]
impl ModelCache {
    #[must_use]
    pub fn new(model: Model) -> Self {
        Self {
            model,
            eval_cache: FxHashMap::default(),
            cache_hits: 0,
            cache_misses: 0,
        }
    }

    #[must_use]
    pub fn model(&self) -> &Model {
        &self.model
    }

    #[must_use]
    pub fn get_direct(&self, term: TermId) -> Option<TermId> {
        self.model.get(term)
    }

    pub fn eval_lazy(&mut self, term: TermId, manager: &mut TermManager) -> TermId {
        if let Some(&cached) = self.eval_cache.get(&term) {
            self.cache_hits += 1;
            return cached;
        }
        self.cache_misses += 1;
        let result = self.model.eval(term, manager);
        self.eval_cache.insert(term, result);
        result
    }

    pub fn eval_batch(
        &mut self,
        terms: &[TermId],
        manager: &mut TermManager,
    ) -> SmallVec<[TermId; 8]> {
        terms
            .iter()
            .map(|&t| {
                if let Some(&cached) = self.eval_cache.get(&t) {
                    self.cache_hits += 1;
                    cached
                } else {
                    self.cache_misses += 1;
                    let result = self.model.eval(t, manager);
                    self.eval_cache.insert(t, result);
                    result
                }
            })
            .collect()
    }

    pub fn invalidate(&mut self) {
        self.eval_cache.clear();
    }

    pub fn invalidate_term(&mut self, term: TermId) {
        self.eval_cache.remove(&term);
    }

    #[must_use]
    pub fn cache_stats(&self) -> (u64, u64) {
        (self.cache_hits, self.cache_misses)
    }

    #[must_use]
    pub fn cache_size(&self) -> usize {
        self.eval_cache.len()
    }

    #[must_use]
    pub fn model_size(&self) -> usize {
        self.model.size()
    }

    #[must_use]
    pub fn is_cached(&self, term: TermId) -> bool {
        self.eval_cache.contains_key(&term)
    }

    #[must_use]
    pub fn into_model(self) -> Model {
        self.model
    }
}
