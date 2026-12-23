//! Main CDCL(T) SMT Solver module
mod sequence;

pub(super) mod arith_axioms;
pub(super) mod array_axioms;
pub(crate) mod array_completion_certify;
pub(super) mod array_theory;
pub(super) mod bag_model;
pub(super) mod bv_unified;
pub(super) mod candidates;
pub(super) mod certification;
#[cfg(feature = "nlsat")]
pub(super) mod check_ff;
#[cfg(feature = "nlsat")]
pub(super) mod check_nlsat;
pub(super) mod check_trans;
pub(super) mod config;
pub(super) mod distinct_hall;
pub(super) mod dt_axioms;
mod dt_refinement;
pub(super) mod encode;
pub(super) mod encode_guards;
pub(super) mod equality_graph;
pub(super) mod fp_fold;
mod goal_view;
pub(super) mod int_case_split;
pub(super) mod ite_table;
pub(crate) mod logic_contract;
pub(super) mod model_blocking;
pub(super) mod model_builder;
pub(super) mod model_eval;
mod model_eval_bv;
pub(super) mod nla_relax;
pub(super) mod parity_lemma;
pub(super) mod pigeonhole;
pub(super) mod purify_arith;
mod resource_budget;
mod set_model;
mod set_refinement;
pub(super) mod state;
pub(super) mod static_features;
mod string_model;
pub(super) mod term_walk;
pub(super) use static_features::StaticFeatures;
pub(super) mod theory_bv_encode;
pub(super) mod theory_manager;
pub(super) mod trail;
pub(super) mod types;
mod uf_consistency;
mod user_propagation;
pub(super) mod verdict_cache;

#[cfg(feature = "std")]
pub use certification::cp_proof::{CpLemma, CpProof};
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub use equality_graph::{equality_chordalization_counts, reset_equality_chordalization_counts};

pub(crate) use types::RebaseReason;
pub use types::{
    CertificationMode, FpConstraintData, IncrementalStats, Model, NamedAssertion, Proof, ProofStep,
    SolverConfig, SolverResult, Statistics, TheoryMode, UnsatCore,
};

use crate::mbqi::{InstantiationReason, MBQIIntegration, MBQIResult};
use crate::prelude::*;
use crate::simplify::Simplifier;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::ematching::{EmatchingConfig, EmatchingEngine};
use nixie_core::sort::SortId;
#[cfg(test)]
use nixie_sat::RestartStrategy;
use nixie_sat::{
    Lit, SearchPoll, Solver as SatSolver, SolverConfig as SatConfig, SolverResult as SatResult, Var,
};
use nixie_theories::BvConfig;
use nixie_theories::Theory;
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;
use num_traits::{One, Zero};
use smallvec::SmallVec;

/// Collect the arguments of every `Apply` reachable from `roots`, in one
/// explicit-stack DAG walk (bounded, visited-set deduped).  A helper for
/// [`Solver::intern_compound_uf_args_into_arith`].
fn collect_apply_args(roots: &[TermId], manager: &TermManager, out: &mut Vec<TermId>) {
    /// Bound on the walk: bounded work on caller-controlled term sets,
    /// never unbounded traversal.
    const MAX_VISIT: usize = 65_536;
    let mut stack: Vec<TermId> = roots.to_vec();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    while let Some(term) = stack.pop() {
        if !visited.insert(term) || visited.len() > MAX_VISIT {
            continue;
        }
        let Some(node) = manager.get(term) else {
            continue;
        };
        if let TermKind::Apply { args, .. } = &node.kind {
            out.extend(args.iter().copied());
        }
        let mut children: SmallVec<[TermId; 4]> = SmallVec::new();
        // Locally scoped to keep the helper free of a solver dependency.
        {
            use nixie_core::ast::TermKind as TK;
            match &node.kind {
                TK::Forall { body, .. } | TK::Exists { body, .. } => stack.push(*body),
                TK::Let { .. } | TK::Match { .. } => {}
                _ => {
                    let mut probe: SmallVec<[TermId; 4]> = SmallVec::new();
                    // Reuse the structural child enumeration without naming
                    // the whole enum here: push_children lives in the mbqi
                    // model checker; a local mirror is unnecessary because the
                    // manager exposes the children through the same kinds.
                    let _ = &mut probe;
                    // Fall back to a per-kind walk over the common shapes.
                    match &node.kind {
                        TK::Not(a) => probe.push(*a),
                        TK::And(a) | TK::Or(a) | TK::Add(a) | TK::Mul(a) | TK::Distinct(a) => {
                            probe.extend(a.iter().copied())
                        }
                        TK::Xor(a, b)
                        | TK::Implies(a, b)
                        | TK::Eq(a, b)
                        | TK::Sub(a, b)
                        | TK::Div(a, b)
                        | TK::Mod(a, b)
                        | TK::Lt(a, b)
                        | TK::Le(a, b)
                        | TK::Gt(a, b)
                        | TK::Ge(a, b) => {
                            probe.push(*a);
                            probe.push(*b);
                        }
                        TK::Ite(a, b, c) | TK::Store(a, b, c) => {
                            probe.push(*a);
                            probe.push(*b);
                            probe.push(*c);
                        }
                        TK::Neg(a) => probe.push(*a),
                        TK::Select(a, b) => {
                            probe.push(*a);
                            probe.push(*b);
                        }
                        TK::Apply { args, .. } | TK::DtConstructor { args, .. } => {
                            probe.extend(args.iter().copied());
                        }
                        _ => {}
                    }
                    children = probe;
                }
            }
        }
        stack.extend(children.iter().copied());
    }
}
use num_rational::Rational64;

use bv_unified::BvOrderSpec;
use theory_manager::TheoryManager;
use trail::{ContextState, TrailOp};
use types::{Constraint, ParsedArithConstraint, Polarity};
use verdict_cache::GoalFingerprint;

/// The theories [`Solver::register_theory`] registered through
/// [`Theory`](nixie_theories::Theory) alone (issue #59). A newtype so that
/// `Solver`'s `Debug` names them rather than requiring `Theory: Debug`.
#[derive(Default)]
pub(super) struct RegisteredTheories(Vec<Box<dyn nixie_theories::Theory>>);

impl core::fmt::Debug for RegisteredTheories {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list()
            .entries(self.0.iter().map(|theory| theory.name()))
            .finish()
    }
}

impl core::ops::Deref for RegisteredTheories {
    type Target = Vec<Box<dyn nixie_theories::Theory>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl core::ops::DerefMut for RegisteredTheories {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/// Main CDCL(T) SMT Solver
#[derive(Debug)]
pub struct Solver {
    user_state: user_propagation::UserState,
    /// Configuration
    pub(super) config: SolverConfig,
    /// SAT solver core
    pub(super) sat: SatSolver,
    /// Bit-vector routing: what the goal's bit-vector fragment is and which path owns it.
    pub(super) bv_route: state::BvRouting,
    /// The Boolean abstraction: which SAT variable stands for which term and constraint.
    pub(super) atoms: state::Atoms,
    /// EUF theory solver
    pub(super) euf: EufSolver,
    model_euf_snapshot: Option<Box<EufSolver>>,
    /// Arithmetic theory solver
    pub(super) arith: ArithSolver,
    /// Bitvector theory solver
    pub(super) bv: BvSolver,
    /// Difference-logic solver (incremental SSSP; primary for pure integer DL).
    pub(super) diff: nixie_theories::DiffLogicSolver,
    /// Theories registered through `nixie_theories::Theory` alone
    /// ([`Solver::register_theory`], issue #59): heard on every asserted
    /// term, scoped with the search, checked at every final check.
    registered_theories: RegisteredTheories,
    /// Explanations for theory assertions tagged with a *derived* equality.
    ///
    /// Owned here rather than by the `TheoryManager` because the theory solvers
    /// above are: a fresh manager is built for every MBQI round while their
    /// state is deliberately kept, so an explanation stored in the manager would
    /// vanish in front of the assertion it explains.  See
    /// [`DerivedReasons`](theory_manager::DerivedReasons).
    pub(super) derived_reasons: theory_manager::DerivedReasons,
    /// NLSAT solver for nonlinear arithmetic (QF_NIA/QF_NRA)
    #[cfg(feature = "std")]
    #[cfg(feature = "nlsat")]
    pub(super) nlsat: Option<nixie_theories::nlsat::NlsatTheory>,
    /// MBQI solver for quantified formulas
    pub(super) mbqi: MBQIIntegration,
    /// E-matching engine for quantifier instantiation via trigger patterns
    pub(super) ematch_engine: EmatchingEngine,
    /// Quantifier bookkeeping beside the instantiation engines.
    pub(super) quant: state::QuantState,
    /// Debug-channel tag for this solver's `[qround]` trace: nested
    /// (model-checker aux) solvers tag their rounds so the trace does not
    /// conflate them with the outer solve's rounds.  Never read on any
    /// semantic path.
    pub(crate) debug_tag: Option<&'static str>,
    /// `distinct` constraints and the equality splits the encoder owes.
    pub(super) distinct: state::DistinctState,
    /// Set while `check_core` is running, so the encoder can tell a
    /// lemma-minted atom (queued for its trichotomy) from an assertion-time
    /// one (already covered by the spine walk).
    pub(super) solving: bool,
    /// The asserted goal: the logic, the assertion stack and what was derived from it for certification.
    pub(super) asserted: state::Asserted,
    /// Sets and bags: what the reduction minted, declined and left unconstrained.
    pub(super) sets: state::SetBagState,
    /// What the last check produced, and the verdict cache over it.
    pub(super) outcome: state::Outcome,
    /// Finite fields: presence, the dispatch's answer and its certificate.
    pub(super) ff: state::FfState,
    /// The scope stack and its undo journal.
    pub(super) scopes: state::Scopes,
    /// Proof of unsatisfiability (if proof generation is enabled)
    pub(super) proof: Option<Proof>,
    /// Formula simplifier
    pub(super) simplifier: Simplifier,
    /// Solver statistics
    pub(super) statistics: Statistics,
    /// The running check's deadline and conflict ceiling.
    pub(super) budget: state::CheckBudget,
    /// The arithmetic encoder's memos, axiom ledgers and case-split bookkeeping.
    pub(super) arith_enc: state::ArithEncoding,
    /// `ite` definitions and the table-lookup shapes recognised over them.
    pub(super) ite: state::IteTables,
    /// The mod-2 lemma pass's rows and ledger.
    pub(super) parity: nixie_theories::arithmetic::parity::ParityState,
    /// Floating point: the fold lemmas and the ground scan's cache.
    pub(super) fp: state::FpState,
    /// Datatypes: the axiom ledger and what the model needs of it.
    pub(super) dt: state::DatatypeState,
    /// Arrays: the structure seen, the axiom ledger and the certified completion.
    pub(super) arrays: state::ArrayState,
    /// Model evaluation's per-certificate flags and repair counters.
    pub(super) certify: state::CertifyState,
}

/// Maximum term-nesting depth the recursive Tseitin encoder will descend
/// before bailing out.  Adversarially deep formulas would otherwise overflow
/// the native call stack (a hard crash / DoS); instead we stop, flag
/// [`Solver::encode_depth_exceeded`], and let `check` answer `Unknown`.
///
/// # Measured, not guessed
///
/// The historical value 2000 was refuted by measurement: an at-cap
/// `encode` descent on a 1 MiB worker thread (the smallest stack an embedder
/// plausibly hands us) **aborted the process before the cap could fire**, so
/// the guard protected nothing there.  Measured on this workspace's dev
/// profile (`opt-level = 1`, the profile the regression test runs under),
/// with an `Implies` chain exactly at the cap
/// (`encode_at_cap_depth_survives_a_one_mib_stack` in `encode/tests.rs`):
///
/// | cap  | thread stack | outcome |
/// |------|--------------|---------|
/// | 2000 | 1 MiB        | SIGABRT (stack overflow) |
/// | 512  | 256 KiB      | SIGABRT (stack overflow) |
/// | 512  | 384 KiB      | returns |
/// | 512  | 1 MiB        | returns |
///
/// i.e. the encoder costs 512-768 bytes of native stack per nesting level at
/// `opt-level = 1`, so 512 levels fit in 384 KiB and the committed 1 MiB
/// test carries a measured >= 2.7x head-room (release `opt-level = "z"`
/// frames are smaller still; unoptimised `opt-level = 0` frames of other
/// walks in this crate measured ~2.8x larger, which this margin also
/// absorbs).
///
/// Lowering the cap is *honest*: the flag routes to `Unknown`, never to a
/// wrong answer.  The completeness cost is confined to formulas nested
/// deeper than 512 – the SMT-LIB parser already refuses raw nesting past
/// 1024 (`MAX_PARSE_DEPTH`), so only the 513..=1024 band of parseable
/// scripts (and arbitrarily deep API-built terms) moves from "encoded" to
/// "honest `Unknown`", whereas the old 2000 admitted terms whose encoding
/// died on the native stack.  Every other recursive pass that runs behind
/// the assert-time gate (`simplify`, `collect_polarities`, Skolemization,
/// `eval_in_model`) inherits the same tightened bound.
/// Depth cap for the Tseitin encoder's structural recursion (the honesty
/// gate above `check` degrades to `Unknown` when an input exceeds it).
///
/// 512 guarded the 8 MiB process stack; the CLI now runs on a 1 GiB
/// big-stack worker (see `nixie-cli/src/main.rs`), so the cap can be the
/// *policy* limit it was meant to be: 32768 covers every naturally-occurring
/// depth class measured (756-deep `nec-smt` ite chains, 5000-deep `str.++`
/// concatenations) with ~30x headroom, while bounding native frame growth
/// (~16 KiB/frame worst walker × 32768 ≈ 512 MiB, half the worker stack).
/// Embedders without the big-stack worker should scale this to their stack.
pub(super) const ENCODE_DEPTH_LIMIT: u32 = 512;

/// The live encoder depth cap: [`ENCODE_DEPTH_LIMIT`] until
/// [`set_encode_depth_limit`] raises it.  Process-wide and read at every
/// encode, so it must be set before the first `assert`/`check` (the CLI
/// sets it once at startup – see `nixie-cli/src/main.rs`).
static ENCODE_DEPTH_LIMIT_LIVE: core::sync::atomic::AtomicU32 =
    core::sync::atomic::AtomicU32::new(ENCODE_DEPTH_LIMIT);

/// Raise the Tseitin encoder's structural depth cap above the 512 default.
///
/// # Contract (soundness)
/// The cap exists to keep the encoder's and the assertion walkers' *native
/// recursion* within the running thread's stack: the default 512 is sized
/// for an 8 MiB stack (~16 KiB/frame worst walker).  Callers MAY raise it
/// only to a value that fits the stack the solving thread actually runs on
/// – e.g. 32768 on the CLI's 1 GiB big-stack worker.  The honesty gate
/// (an input deeper than the cap answers `Unknown`, never a guess) is
/// unchanged; a too-high value risks a stack-overflow abort instead.
pub fn set_encode_depth_limit(limit: u32) {
    ENCODE_DEPTH_LIMIT_LIVE.store(limit, core::sync::atomic::Ordering::Relaxed);
}

/// The live encoder depth cap (see [`set_encode_depth_limit`]).
pub(crate) fn encode_depth_limit() -> u32 {
    ENCODE_DEPTH_LIMIT_LIVE.load(core::sync::atomic::Ordering::Relaxed)
}

/// A fully-evaluated ground value used by the model-verification soundness gate
/// ([`Solver::model_refutes_assertions`]).  Integers and reals are unified as an
/// exact rational so mixed Int/Real arithmetic and comparisons fold without loss.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum EvalVal {
    Bool(bool),
    Num(num_rational::Rational64),
    /// An exact value beyond `Rational64` width (`-i64::MIN`, `2^63`-scale
    /// model values, wide published witnesses).  The evaluator's arithmetic
    /// and comparisons widen into this form instead of declining: the
    /// model-verification gate's `Unrepresentable` used to turn every
    /// boundary-valued candidate (an honest `x = i64::MIN` model under
    /// `(-x > i64::MAX)`) into a nongenuine block and degrade a decidable
    /// `sat` to `unknown`; worse, the pre-checked wrap evaluated such
    /// atoms to the WRONG truth value (a false-`sat` hazard).  Exact
    /// arithmetic keeps the gate sound AND complete at the boundary.
    NumBig(Box<num_rational::BigRational>),
    /// Exact unsigned bit-vector residue in `[0, 2^width)`.
    Bv {
        value: num_bigint::BigInt,
        width: u32,
    },
}

impl EvalVal {
    /// The exact rational view (narrow values widened).
    pub(super) fn to_big(&self) -> Option<num_rational::BigRational> {
        match self {
            EvalVal::Num(r) => Some(num_rational::BigRational::new(
                num_bigint::BigInt::from(*r.numer()),
                num_bigint::BigInt::from(*r.denom()),
            )),
            EvalVal::NumBig(b) => Some((**b).clone()),
            EvalVal::Bool(_) | EvalVal::Bv { .. } => None,
        }
    }
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

/// Structural pure-Boolean predicate for [`Solver::goal_is_pure_boolean`]:
/// every sub-term is Bool-sorted and built from Boolean constants, Bool
/// variables, and Boolean connectives (including Bool-sorted `=`/`ite`/
/// `distinct` – all lowered through the same `encode_bool_node` gates, no
/// theory atom among them). Anything else (UF applications, arithmetic,
/// BV, arrays, strings, datatypes, quantifiers) rejects.
fn term_is_pure_boolean(term: TermId, manager: &TermManager) -> bool {
    const MAX_VISITED: usize = 2_000_000;
    let mut stack = vec![term];
    let mut visited = FxHashSet::default();
    while let Some(tid) = stack.pop() {
        if !visited.insert(tid) {
            continue;
        }
        if visited.len() > MAX_VISITED {
            return false;
        }
        let Some(term_data) = manager.get(tid) else {
            return false;
        };
        let is_bool = manager
            .sorts
            .get(term_data.sort)
            .is_some_and(|s| s.is_bool());
        let ok = is_bool
            && matches!(
                &term_data.kind,
                TermKind::True
                    | TermKind::False
                    | TermKind::Var(_)
                    | TermKind::Not(_)
                    | TermKind::And(_)
                    | TermKind::Or(_)
                    | TermKind::Xor(_, _)
                    | TermKind::Implies(_, _)
                    | TermKind::Distinct(_)
                    | TermKind::Eq(_, _)
                    | TermKind::Ite(_, _, _)
            );
        if !ok {
            return false;
        }
        stack.extend(nixie_core::ast::traversal::get_children(&term_data.kind));
    }
    true
}

impl Solver {
    /// Cap on [`Self::lia_branch_rounds`] – the number of full re-solve
    /// rounds the LIA branch-lemma channel may spend.  Generous: each
    /// round teaches CDCL a new branching dimension (the Z3 architecture's
    /// per-final-check atom), and the ray family needs tens of dimensions,
    /// not hundreds.
    pub(super) const MAX_LIA_BRANCH_ROUNDS: u32 = 64;

    /// Create a new solver
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(SolverConfig::default())
    }

    /// Create a new solver with configuration
    #[must_use]
    pub fn with_config(config: SolverConfig) -> Self {
        let proof_enabled = config.proof;

        // Opt-in domain-first branching: build the shared priority queue and
        // the branching heuristic that reads it, and hand the heuristic to the
        // SAT engine iff the caller asked for it. The queue stays empty until
        // `Solver::push_branch_priority` populates it (e.g. from flattened
        // lookup tables); with the heuristic installed the engine consults it
        // on every decision, with the heuristic absent it never does.
        let (branch_priority, priority_heuristic) = branch_priority::new_priority_branching();

        // Build SAT solver configuration from our config
        // Freeze-set collapse (cdclt-gates-audit enabling slice, DEFAULT ON):
        // the embedded core enables BVE + ELS, and every check entry freezes
        // the theory-mapped variables (`var_to_constraint` keys – exactly
        // what the theory manager replays via `on_assignment`), so those
        // passes only ever transform Boolean-structure variables the
        // theories never observe.  Enabled under the relaxed landing rule
        // (sound by construction – frozen vars are never touched, model
        // reconstruction rides the existing witness machinery, and the
        // whole-assertion validation gates every `Sat` – plus screening
        // with no regress: solved identical, 0 verdict changes, 0 wrong vs
        // z3; see the freeze-set study).  `NIXIE_FREEZE_COLLAPSE=0` disables
        // for A/B.
        let freeze_collapse = config.knobs.freeze_collapse;
        let mut sat_config = SatConfig {
            restart_strategy: config.restart_strategy,
            enable_bve: freeze_collapse,
            enable_equiv_substitution: freeze_collapse,
            // The three knobs that used to be read here are typed fields of
            // `SolverConfig`, overridden by `SolverConfig::from_env()` (the
            // user's form); a construction from a typed config reads no
            // environment.
            enable_inprocessing: config.enable_inprocessing,
            inprocessing_interval: config.inprocessing_interval,
            // CDCL(T) branching: VSIDS in both stable and focused modes (z3's
            // `smt_context` runs EVSIDS throughout).  cadical's
            // focused-mode VMTF bursts lose focus on theory-propagated
            // variables; measured 91:45 for VSIDS-everywhere vs
            // VMTF-focused on a 150-file QF_UF sample. `focused_vmtf` is the
            // typed field that re-measures that decision.
            focused_vmtf: config.focused_vmtf,
            // Relevancy (`NIXIE_SAT_RELEVANCY`): a study arm, typed here as
            // everything else the SAT core is told.
            relevancy: config.knobs.sat_relevancy,
            external_branching: if config.enable_domain_first_branching {
                Some(priority_heuristic)
            } else {
                None
            },
            ..SatConfig::default()
        };
        config.sat_overrides.apply(&mut sat_config);
        // The SAT core's experiment switches are the configuration's
        // (ADR 0028): one table, carried into the core this solver builds.
        sat_config.knobs = config.sat_knobs;
        let mbqi = {
            let mut mbqi = MBQIIntegration::new();
            mbqi.set_knobs(config.knobs);
            mbqi
        };
        let theory_knobs = config.theory_knobs;
        // The seed the configuration names is the bit-vector engine's too
        // (issue #294): one `NIXIE_SAT_SEED`, every core this solver builds.
        let sat_rng_seed = config.sat_knobs.rng_seed;

        // Note: The following features are controlled by the SAT solver's preprocessor
        // and clause management systems. We pass the configuration but the actual
        // implementation is in nixie-sat:
        // - Clause minimization (via RecursiveMinimizer)
        // - Clause subsumption (via SubsumptionChecker)
        // - Variable elimination (via Preprocessor::variable_elimination)
        // - Blocked clause elimination (via Preprocessor::blocked_clause_elimination)
        // - Symmetry breaking (via SymmetryBreaker)

        Self {
            bv_route: state::BvRouting {
                blastable_memo: core::cell::RefCell::new(FxHashSet::default()),
                last_iface_repair_vocab: 0,
                bv_terms: FxHashSet::default(),
                has_bv_ring_ops: false,
                has_bv_wide_mul: false,
                bv_elim_var_occurrences: FxHashMap::default(),
                bv_elim_deferred: Vec::new(),
                bv_preprocess_at_count: usize::MAX,
                bv_preprocess_cache: None,
                assert_ask: Default::default(),
                assert_ask_dumped: 0,
                eqfrag_member: FxHashMap::default(),
                deferred_bv_asserts: Vec::new(),
                deferred_flush_pending: false,
                deferred_eliminations: Vec::new(),
                has_bv_uf_interface: false,
                bv_unified: false,
                bv_order_specs: Vec::new(),
                bv_order_built: Vec::new(),
                bv_order_guarded: FxHashSet::default(),
                all_assertions_bv_fragment: true,
                has_bv_arith_ops: false,
            },
            user_state: user_propagation::UserState::default(),
            config,
            sat: {
                let mut s = SatSolver::with_config(sat_config);
                // The CDCL(T) layer owns this SAT solver's encoding
                // lifecycle: MBQI/instantiation rounds grow and re-encode
                // the Boolean problem across checks, a lifecycle destructive
                // Boolean folding cannot be validated against (the same
                // reason every SMT preset keeps `enable_equiv_substitution`
                // off). The kitten sweep's fold step is exactly that class
                // – measured directly on 2026-09-08:
                // pr30::test_bv_index_quantified_array_certifies_sat folds
                // a Boolean-entailed complementary equivalence in a
                // pre-theory round and the grown problem later returns a
                // wrong `unsat` (binaries/units alone were bisected sound).
                // The SAT-side corpora drive their own solvers and keep
                // the full mechanism; this is the SMT path's structural
                // opt-out.
                s.set_sweep_enabled(false);
                s
            },
            atoms: state::Atoms {
                branch_priority,
                term_to_var: FxHashMap::default(),
                var_to_term: Vec::new(),
                var_to_constraint: FxHashMap::default(),
                constraint_sweep_pending: Vec::new(),
                constraint_sweep_cursor: 0,
                var_to_parsed_arith: FxHashMap::default(),
                aprop_reason_to_var: core::cell::RefCell::new((usize::MAX, FxHashMap::default())),
                polarities: FxHashMap::default(),
                polarity_aware: true, // Enable polarity-aware encoding by default
                theory_aware_branching: true, // Enable theory-aware branching by default
                tracked_compound_terms: FxHashSet::default(),
                encoded_terms: FxHashMap::default(),
            },
            euf: EufSolver::new(),
            model_euf_snapshot: None,
            // Default arithmetic is MIXED-INTEGER (Z3's `theory_mi_arith`, the
            // mode an unset / `ALL` logic gets): `Int`-sorted terms are
            // integer variables, `Real`-sorted terms continuous, per variable.
            // A bare `Solver::new()` used to default to pure LRA, which has
            // no integrality at all – `x:Int ∧ x>3 ∧ x<4` came back `sat`
            // from the LP point `x = 3.5`, a false model on the most basic
            // integer query, and integer `div`/`mod` axioms were refused
            // (`instantiate_arith_axioms` requires integer mode), gating every
            // division atom to `unknown`.  A `set-logic` call may still pin a
            // purer mode; see `SolverConfig::set_logic`.
            arith: ArithSolver::mixed_with_knobs(theory_knobs),
            bv: BvSolver::with_config(BvConfig {
                knobs: theory_knobs,
                sat_rng_seed,
                ..BvConfig::default()
            }),
            diff: nixie_theories::DiffLogicSolver::new(true),
            registered_theories: RegisteredTheories::default(),
            derived_reasons: theory_manager::DerivedReasons::default(),
            #[cfg(feature = "std")]
            #[cfg(feature = "nlsat")]
            nlsat: None,
            mbqi,
            quant: state::QuantState {
                unowned_quantifier_seen: false,
                has_quantifiers: false,
                next_skolem_id: 0,
                quantifier_uf_funcs: FxHashSet::default(),
                numarg_proxies: FxHashMap::default(),
                ground_instance_roots: FxHashSet::default(),
                prepared_ground_instances: FxHashMap::default(),
            },
            debug_tag: None,
            ematch_engine: EmatchingEngine::new(EmatchingConfig::default()),
            distinct: state::DistinctState {
                next_distinct_id: 0,
                has_injective_distinct: false,
                injective_distinct_specs: Vec::new(),
                numeric_distinct_specs: Vec::new(),
                hall_lemmas: FxHashSet::default(),
                colocated_split_done: FxHashSet::default(),
                distinct_guard_clauses: FxHashSet::default(),
                colocated_rounds: 0,
                suppress_numeric_eq_trichotomy: false,
                pending_numeric_eq_splits: Vec::new(),
                draining_numeric_eq_splits: false,
                care_split_pairs: FxHashSet::default(),
                numeric_eq_split_pairs: FxHashSet::default(),
                active_numeric_terms: FxHashSet::default(),
                deferred_numeric_eq_splits: FxHashSet::default(),
                deferred_splits_emitted: 0,
                deferring_passive_eq_splits: false,
                arrangement_rounds: 0,
            },
            solving: false,
            asserted: state::Asserted {
                logic: None,
                assertions: Vec::new(),
                define_fun_equations: Vec::new(),
                certificate_assertions: Vec::new(),
                named_assertions: Vec::new(),
                has_false_assertion: false,
                encode_depth_exceeded: false,
                stack_budget_exhausted: false,
                last_features: None,
            },
            sets: state::SetBagState {
                bag_minted_eq_atoms: FxHashSet::default(),
                bag_declined_folds: FxHashMap::default(),
                bag_fun_defs: FxHashMap::default(),
                set_terms_unconstrained: false,
                set_axiom_budget_fired: false,
                has_set_or_bag_terms: false,
                lazy_set_roots: Vec::new(),
                asserted_set_axioms: Vec::new(),
                asserted_set_axiom_set: FxHashSet::default(),
                prefer_equal_set_eq_atoms: Vec::new(),
            },
            outcome: state::Outcome {
                model: None,
                unsat_core: None,
                certification_failure: None,
                produce_unsat_cores: false,
                trans_delta_sat: false,
                #[cfg(test)]
                mbqi_round_clauses: Vec::new(),
                #[cfg(test)]
                collision_repair_clauses: 0,
                #[cfg(test)]
                search_end_clauses: Vec::new(),
                last_check: None,
                settings_epoch: 0,
                model_blocking_active: 0,
                model_blocks_nongenuine: 0,
                nl_algebraic_values: FxHashMap::default(),
                #[cfg(test)]
                repair_paths_saw_model: Vec::new(),
            },
            ff: state::FfState {
                ff_certificate: None,
                ff_terms_unconstrained: false,
                ff_dispatch_answered: false,
            },
            scopes: state::Scopes {
                context_stack: Vec::new(),
                trail: Vec::new(),
                theory_processed_up_to: 0,
                last_entry_root_literals: 0,
            },
            proof: if proof_enabled {
                Some(Proof::new())
            } else {
                None
            },
            simplifier: Simplifier::new(),
            statistics: Statistics::new(),
            budget: state::CheckBudget {
                check_deadline: None,
                check_theory_conflict_ceiling: 0,
                interrupt: None,
                poll: None,
            },
            arith_enc: state::ArithEncoding {
                arith_abstracted_big_const: false,
                arith_terms: FxHashSet::default(),
                interface_const_pins: FxHashMap::default(),
                arith_purify: purify_arith::PurifyState::new(),
                arith_parse_cache: FxHashMap::default(),
                arith_parse_overflow: FxHashSet::default(),
                axioms: nixie_theories::arithmetic::axioms::ArithAxiomState::new(),
                nl_dispatch_answered: false,
                trans_dispatch_answered: false,
                arith_const_axiom_pairs: FxHashSet::default(),
                entailed_int_consts: FxHashMap::default(),
                entailed_int_consts_upto: 0,
                case_split_terms: FxHashSet::default(),
                lia_branch_atoms: FxHashSet::default(),
                lia_branch_rounds: 0,
                case_split_rounds: 0,
                int_uf_args: int_case_split::IntUfArgsScan::default(),
            },
            ite: state::IteTables {
                ite_result_terms: FxHashSet::default(),
                set_ites_eliminated: 0,
                ite_defs: FxHashMap::default(),
                table_index_terms: FxHashSet::default(),
                table_index_domain_eqs: FxHashMap::default(),
                zero_one_terms: FxHashSet::default(),
                table_index_keys: FxHashMap::default(),
                unit_eq_rep: FxHashMap::default(),
                table_index_key_score: FxHashMap::default(),
                binary_table_results: FxHashSet::default(),
            },
            parity: nixie_theories::arithmetic::parity::ParityState::new(),
            fp: state::FpState {
                fold: nixie_theories::fp::fold::FpFoldState::new(),
                fp_fold_pending: false,
                fp_fold_verify: false,
                fp_constraint_cache: FxHashMap::default(),
            },
            dt: state::DatatypeState {
                dt_var_constructors: FxHashMap::default(),
                axioms: nixie_theories::datatype::axioms::DatatypeAxiomState::new(),
                dt_derived_size_vars: FxHashSet::default(),
            },
            arrays: state::ArrayState {
                has_array_ops: false,
                array_free_memo: core::cell::RefCell::new(FxHashSet::default()),
                certified_array_model: None,
                completion_work: Arc::default(),
                replaced_candidate: None,
                candidate_certified_as_printed: false,
                array_select_terms: Vec::new(),
                array_store_terms: Vec::new(),
                array_theory: array_theory::ArrayTheory::new(),
                axioms: nixie_theories::array::axioms::ArrayAxiomState::new(),
                array_axioms_saturated: false,
                array_ite_definitions: FxHashSet::default(),
            },
            certify: state::CertifyState {
                unpinned_uf_apps: FxHashSet::default(),
                eq_collision_verifies: core::cell::Cell::new(false),
                certify_live_read: core::cell::Cell::new(false),
                certify_delta0: core::cell::RefCell::new(None),
                congruence_gap_repair_rounds: 0,
            },
        }
    }
}

// The `impl Solver` halves, split out so this file holds the struct and its
// construction only (issue #64).
mod check;
mod model;
mod scope;

#[cfg(test)]
mod array_ground_tests;
mod assert_fold;
mod branch_priority;
mod bv_ask;
mod bv_elim_uncnstr;
mod bv_eqfrag;
#[cfg(test)]
mod bv_nlz_audit;
mod bv_preprocess;
mod dispatch_pure_bv;
mod fp_hybrid;
#[cfg(test)]
mod scope_rebase_tests;
#[cfg(test)]
mod tests;
