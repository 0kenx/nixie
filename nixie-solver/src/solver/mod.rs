//! Main CDCL(T) SMT Solver module
mod ff_presence;
mod sequence;

pub(super) mod arith_axioms;
pub(super) mod array_axioms;
pub(crate) mod array_completion_certify;
pub(super) mod array_theory;
pub(super) mod bag_model;
pub(super) mod bag_theory;
pub(super) mod bv_unified;
pub(super) mod candidates;
pub(super) mod caps;
pub(super) mod certification;
pub(super) mod check_array;
pub(super) mod check_bv;
pub(super) mod check_dt;
#[cfg(feature = "nlsat")]
pub(super) mod check_ff;
pub(super) mod check_fp;
pub(super) mod check_fp_model;
#[cfg(feature = "nlsat")]
pub(super) mod check_nlsat;
pub(super) mod check_string;
pub(super) mod check_trans;
pub(super) mod config;
pub(super) mod dt_axioms;
mod dt_refinement;
pub(super) mod encode;
pub(super) mod encode_guards;
pub(super) mod equality_graph;
pub(super) mod fp_fold;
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
pub(super) mod set_theory;
pub(super) mod static_features;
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

pub use types::{
    CertificationMode, FpConstraintData, Model, NamedAssertion, Proof, ProofStep, SolverConfig,
    SolverResult, Statistics, TheoryMode, UnsatCore,
};

use crate::mbqi::{InstantiationReason, MBQIIntegration, MBQIResult};
#[allow(unused_imports)]
use crate::prelude::*;
use crate::simplify::Simplifier;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::ematching::{EmatchingConfig, EmatchingEngine};
use nixie_core::sort::SortId;
#[cfg(test)]
use nixie_sat::RestartStrategy;
use nixie_sat::{
    Lit, Solver as SatSolver, SolverConfig as SatConfig, SolverResult as SatResult, Var,
};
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
    /// Cross-call memo of terms *proven* blastable for the pure-BV
    /// dispatch fragment (see `dispatch_pure_bv::term_in_blastable_fragment`).
    /// Solver-owned rather than thread-local so two solvers on one thread
    /// (two `Context`s in one Python process, say) never read each other's
    /// TermIds – see the memo's doc there.
    pub(super) blastable_memo: core::cell::RefCell<FxHashSet<TermId>>,
    /// Shared "decide these first" queue for opt-in domain-first branching
    /// (`SolverConfig::enable_domain_first_branching`). Populated by
    /// `push_branch_priority`; read by the SAT engine's external branching
    /// heuristic when installed.
    pub(super) branch_priority: branch_priority::PriorityQueue,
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
    /// Whether the formula contains quantifiers
    pub(super) has_quantifiers: bool,
    /// Whether some quantifier in the assertion set has **no owning engine**.
    ///
    /// A quantifier behind a polarity boundary (an `or` branch, an `ite`
    /// arm, a Bool `=` operand, or a negation this solver did not rewrite
    /// away) is neither registered with MBQI/E-matching nor eliminated by
    /// Skolemization, and the Tseitin encoder binds it to a *free* Boolean.
    /// Any `sat` verdict that reasons only about the *registered* quantifiers
    /// would silently drop that assertion's semantics – the funcprobs/U48 and
    /// `¬∃z. z ≥ 0` false-`sat`s.  The `Satisfied`/`NoQuantifiers` exits must
    /// consult this flag (and independently certify the candidate model)
    /// before answering `sat`.
    ///
    /// Scope-consistent like `has_quantifiers`: snapshotted by `push`,
    /// restored by `pop` (see [`ContextState`](super::trail::ContextState)),
    /// cleared by `reset`.
    pub(super) unowned_quantifier_seen: bool,
    /// Debug-channel tag for this solver's `[qround]` trace: nested
    /// (model-checker aux) solvers tag their rounds so the trace does not
    /// conflate them with the outer solve's rounds.  Never read on any
    /// semantic path.
    pub(crate) debug_tag: Option<&'static str>,
    /// Next unused Skolem symbol id.
    ///
    /// Skolem symbols are named positionally (`sk!N` / `skf!N`) and names are
    /// interned, so two [`SkolemizationContext`](crate::skolemization::SkolemizationContext)s
    /// that both start at zero mint the *same* symbols.  Reusing one witness
    /// symbol for two unrelated existentials strengthens the assertion set and
    /// can turn a satisfiable problem unsatisfiable, so every Skolemization the
    /// solver performs threads this monotone counter (never reset by `pop`: a
    /// popped symbol's name must not come back attached to a different
    /// existential).
    pub(super) next_skolem_id: u64,
    /// Next unused id pair for the large-`distinct` injective-map encoding
    /// (`encode_distinct_injective`): the low half feeds fresh symbol names
    /// (`!nixie!dist-*!N`), the high half feeds e-graph distinctness ids for the
    /// encoding's `distinct-elems` constants (`EufSolver::declare_value_const`).
    ///
    /// Monotone and never reset by `pop`, for the same reason as
    /// `next_skolem_id`: a popped encoding's constants must not come back
    /// attached to a different distinctness class, and re-encoding the *same*
    /// `Distinct` term after a pop must not mint a second, incompatible family
    /// (the fresh names derive from this counter, so each encoding pass gets
    /// its own).
    pub(super) next_distinct_id: u64,
    /// A large-`distinct` injective-map encoding is live in the clause set.
    /// Enables the theory layer's co-located care-split proposals (see
    /// `TheoryManager::nelson_oppen_combine`) – gated so no other input
    /// family's search trajectory changes.
    pub(super) has_injective_distinct: bool,
    /// `(result term, arguments)` of every successful injective-map
    /// `distinct` encoding, for the post-model honesty gate
    /// ([`Self::injective_distinct_collisions`]): a candidate `Sat` model in
    /// which a `distinct` term is **true** must give its Int/Real-sorted
    /// arguments pairwise-distinct values, or the verdict is downgraded to
    /// `Unknown` rather than risk a false `Sat` (the certificate gate cannot
    /// do this – it deliberately treats `Distinct` as undetermined).  The
    /// result term is carried precisely so a model that makes the
    /// `distinct` *false* – a perfectly legitimate collision – is not
    /// gated (found by the negated-`distinct` regression tests).
    pub(super) injective_distinct_specs: Vec<(TermId, Vec<TermId>)>,
    /// Pairs whose co-located trichotomy clause was emitted by
    /// [`Self::refine_colocated_splits`] (dedup across rounds; retracted by
    /// `pop` together with its clause via `TrailOp::ColocatedSplitPairAdded`).
    pub(super) colocated_split_done: FxHashSet<(TermId, TermId)>,
    /// `(= t_i t_j)` atoms already carrying a `¬distinct ∨ ¬atom` guard
    /// clause (the distinct-semantics companion pass of the array
    /// refinement), trail-journalled
    /// (`TrailOp::DistinctGuardClauseAdded`).
    pub(super) distinct_guard_clauses: FxHashSet<TermId>,
    /// Soft co-located split rounds used over this solver's lifetime
    /// (capped; see `refine_colocated_splits`).  Monotone, mirroring
    /// `arrangement_rounds`: the clauses persist across checks, so the
    /// *dedup set* is what prevents re-emission, and the cap bounds the
    /// lifetime total.
    pub(super) colocated_rounds: u32,
    /// Suppress the numeric-eq trichotomy for equality atoms being encoded
    /// right now (set only around the injective map's A-family units, whose
    /// equalities are level-0 true and whose trichotomy `lt`/`gt` atoms would
    /// be unconstrained decision fodder).
    pub(super) suppress_numeric_eq_trichotomy: bool,
    /// Numeric equality atoms minted *during solving* whose trichotomy clause
    /// is not yet emitted; drained by [`Solver::encode`].
    ///
    /// The assertion spine is covered by
    /// [`Solver::ensure_numeric_equality_splits`], which walks it at the top of
    /// every `check`.  That walk structurally cannot see an atom a *lemma*
    /// creates – a read-over-write index guard, a store-congruence premise, an
    /// MBQI instantiation – because no assertion contains it.  Such an atom
    /// then reached the SAT core with no trichotomy clause, and
    /// `process_constraint`'s negative-`Eq` branch tells EUF and BV but not
    /// arithmetic, so a `false` assignment never became a strict bound: the
    /// tableau stayed free to give the two sides equal values.  That is the
    /// wrong `sat` in
    /// `docs/studies/2026-09-14-array-index-equality-from-arithmetic.md`.
    pub(super) pending_numeric_eq_splits: Vec<(TermId, TermId)>,
    /// Re-entrancy guard for the pending-split drain: `add_arith_trichotomy_clause`
    /// itself calls `encode`, and the outer `while` loop owns the queue.
    pub(super) draining_numeric_eq_splits: bool,
    /// Set while `check_core` is running, so the encoder can tell a
    /// lemma-minted atom (queued for its trichotomy) from an assertion-time
    /// one (already covered by the spine walk).
    pub(super) solving: bool,
    /// Term to SAT variable mapping
    pub(super) term_to_var: FxHashMap<TermId, Var>,
    /// SAT variable to term mapping
    pub(super) var_to_term: Vec<TermId>,
    /// SAT variable to theory constraint mapping
    pub(super) var_to_constraint: FxHashMap<Var, Constraint>,
    /// Append-only journal of first-time constraint registrations, in
    /// registration order, driving the unified link pass's incremental
    /// constraint sweep (see `collect_unified_constraint_atoms`): the sweep
    /// keeps a cursor and only examines entries it has not seen in the
    /// current generation, so per-assertion and per-check-round cost is
    /// O(new constraints) instead of O(all encoded constraints).  Sound
    /// because a generation admits no user scopes (`var_to_constraint` is
    /// append-only within one), and `is_bv`/`var_to_term` verdicts never
    /// change retroactively; the cursor resets when a generation ends.
    pub(super) constraint_sweep_pending: Vec<(Var, Constraint)>,
    /// How far into `constraint_sweep_pending` the current generation's
    /// sweeps have progressed.
    pub(super) constraint_sweep_cursor: usize,
    /// SAT variable to parsed arithmetic constraint mapping
    pub(super) var_to_parsed_arith: FxHashMap<Var, ParsedArithConstraint>,
    /// Current logic
    pub(super) logic: Option<String>,
    /// Assertions
    pub(super) assertions: Vec<TermId>,
    /// Nullary `define-fun` equations `(= name body)` (script order).  They
    /// are *not* real assertions – the parser inlines every use of `name`,
    /// so the equation is definitionally satisfiable and asserting it ran
    /// the full per-assert encode/blast pipeline over every chained body
    /// (quadratic on macro-heavy inputs).  [`Self::bv_preprocess_assertions`]
    /// seeds them into its working set so `solve_equations` substitutes the
    /// definitions exactly as the historical asserted form did – keeping
    /// bodies short for the cascade (the `challenge/integerOverflow` class:
    /// an inlined `sign_extend` is a concat tree the cascade cannot fold,
    /// the named definition substitutes in one step) – while nothing
    /// downstream ever encodes or blasts them.
    pub(super) define_fun_equations: Vec<TermId>,
    /// Untouched caller assertions used only by the independent certificate gate.
    pub(super) certificate_assertions: Vec<TermId>,
    /// Equality atoms over bag-sorted terms that the **reduction** minted
    /// (pair congruence, choose emptiness): persisted across asserts so the
    /// next pass's re-survey – which re-walks the conjoined axioms – can
    /// tell them from user-written equalities and refuse them extensionality
    /// witnesses (the pair pass states their congruence directly). Stale
    /// entries after a `pop` only ever suppress; a re-asserted equality is
    /// user-written and therefore exempt from the suppression.
    pub(super) bag_minted_eq_atoms: FxHashSet<TermId>,
    /// Fold terms the bag reduction could not pin to an unrolled chain
    /// (order-sensitive function, opaque or symbolic-multiplicity domain,
    /// unroll budget), with the reason. They stay free – sound for `unsat`
    /// – and the model pass certifies any `sat` resting on them (faithful
    /// synthesis from the bag's assembled cells plus an assertion check
    /// for domain declines; an unconditional degrade for order-sensitive
    /// ones; see `extract_bag_model`). Persisted across asserts like the
    /// minted-atom registry: entries are hash-consed term ids, a stale
    /// entry after a `pop` only ever adds a check the model pass then
    /// skips (a fold not in the current assertions is neither certified
    /// nor degraded).
    pub(super) bag_declined_folds: FxHashMap<TermId, bag_theory::FoldDecline>,
    /// Unary `define-fun` definitions usable by `bag.map`/`bag.filter`
    /// (and binary ones by `bag.fold`): the function's interned name to
    /// its [`BagFunDef`]. The reduction inlines the body per element –
    /// exactly the parser's call-site substitution – so its images and
    /// the user's `(f x)` spellings are the same terms. Definitions are
    /// script-global (SMT-LIB forbids redefinition), so entries are never
    /// removed.
    pub(super) bag_fun_defs: FxHashMap<nixie_core::interner::Spur, bag_theory::BagFunDef>,
    /// Named assertions for unsat core tracking
    pub(super) named_assertions: Vec<NamedAssertion>,
    /// Assumption literals for unsat core tracking (maps assertion index to assumption var)
    /// Reserved for future use with assumption-based unsat core extraction
    #[allow(dead_code)]
    pub(super) assumption_vars: FxHashMap<u32, Var>,
    /// Model (if sat)
    pub(super) model: Option<Model>,
    /// Unsat core (if unsat)
    pub(super) unsat_core: Option<UnsatCore>,
    /// The finite-field UNSAT certificate of the last `Unsat` (§8 of the
    /// FF design): the checkable object – ideal-membership cofactors or a
    /// pigeonhole count – that certified mode re-verifies before letting
    /// an FF `unsat` through. Travels with the verdict exactly as `model`
    /// does; cleared by `invalidate_results`.
    pub(super) ff_certificate: Option<(
        nixie_theories::ff_theory::FfCertificate,
        Vec<nixie_core::ast::TermId>,
    )>,
    /// Why certified mode declined the most recent candidate verdict.
    pub(super) certification_failure: Option<String>,
    /// Context stack for push/pop
    pub(super) context_stack: Vec<ContextState>,
    /// Trail of operations for efficient undo
    pub(super) trail: Vec<TrailOp>,
    /// Tracking which literals have been processed by theories
    pub(super) theory_processed_up_to: usize,
    /// Whether to produce unsat cores
    pub(super) produce_unsat_cores: bool,
    /// Track if we've asserted False (for immediate unsat)
    pub(super) has_false_assertion: bool,
    /// Polarity tracking for optimization
    pub(super) polarities: FxHashMap<TermId, Polarity>,
    /// Whether polarity-aware encoding is enabled
    pub(super) polarity_aware: bool,
    /// Whether theory-aware branching is enabled
    pub(super) theory_aware_branching: bool,
    /// Proof of unsatisfiability (if proof generation is enabled)
    pub(super) proof: Option<Proof>,
    /// Formula simplifier
    pub(super) simplifier: Simplifier,
    /// Solver statistics
    pub(super) statistics: Statistics,
    check_deadline: Option<nixie_time::Instant>,
    check_theory_conflict_ceiling: u64,
    /// Bitvector terms (for model extraction)
    pub(super) bv_terms: FxHashSet<TermId>,
    /// Whether the formula contains BV ring operations (`bvadd`/`bvsub`/
    /// `bvmul`).  One input to the unified-blasting eligibility gate
    /// ([`bv_unified`]): ring-dominated formulas whose comparisons the
    /// encoder also relaxed into the arithmetic solver keep the lazy path,
    /// mirroring the eager dispatch's routing (see `dispatch_pure_bv`).
    pub(super) has_bv_ring_ops: bool,
    /// Whether the formula contains a `bvmul` at or above the CEGAR
    /// abstraction width (32) – those goals keep the eager dispatch under
    /// stage-4 routing (`bv_dispatch_unified`), because its
    /// abstraction/refinement machinery has no unified-path equivalent.
    pub(super) has_bv_wide_mul: bool,
    /// Free-variable occurrence counts for the elim-uncnstr *deferral*
    /// pre-scan (see `bv_elim_defer_eager_blast`): routing hint only, never
    /// trailed (stale high counts can only disable the deferral, i.e. keep
    /// the default eager blast – the conservative direction, same stance
    /// as `has_bv_wide_mul`).
    pub(super) bv_elim_var_occurrences: FxHashMap<TermId, u32>,
    /// Assertions whose eager circuit linking was deferred by the
    /// elim-uncnstr deferral bet (see `bv_elim_defer_eager_blast`): paid
    /// back by `bv_restore_deferred_circuits` when the dispatch declines.
    /// Routing bookkeeping only, not trailed (a stale entry after `pop` is
    /// re-linked at the next decline – always sound, merely eager).
    pub(super) bv_elim_deferred: Vec<TermId>,
    /// Assertion count at which the stage-4 preprocessing-parity pass last
    /// ran (`usize::MAX` = never); re-runs only when new assertions arrive.
    pub(super) bv_preprocess_at_count: usize,
    /// Unified-path deferred assertions (`NIXIE_BV_DEFER_BLAST=1`): pure-BV
    /// fragment asserts whose clause emission and circuit linking wait for
    /// the next `check`, so the search sees the preprocessor's rewritten
    /// (folded, shareable) forms *instead of* the raw parse-inlined ones.
    /// Flushed raw on any window breaker; flushed rewritten at `check`.
    pub(super) deferred_bv_asserts: Vec<TermId>,
    /// Whether a raw flush of [`Self::deferred_bv_asserts`] is pending (set
    /// by `push`/`pop`, honored by the next assert or check).
    pub(super) deferred_flush_pending: bool,
    /// Eliminations of the deferral-flushed preprocessing (plain + ring):
    /// with the rewritten set as the *only* circuit source, the search's
    /// model leaves eliminated variables at their defaults, and the
    /// `model_refutes_assertions` gate would refute the ORIGINAL assertions
    /// with them – reconstruct from these definitions before validation
    /// (the dispatch path's `bv_reconstruct_eliminations`, same machinery).
    pub(super) deferred_eliminations: Vec<(TermId, TermId)>,
    /// Size of the encoded vocabulary (`var_to_term` + `var_to_constraint`)
    /// when [`Solver::intern_compound_uf_args_into_arith`] last ran.  A
    /// re-check that encoded nothing new skips the repair outright (the
    /// 600-rerun convergence pins in `scope_rebase_tests` re-run the whole
    /// search on identical terms).
    pub(super) last_iface_repair_vocab: usize,
    /// Memoized [`PreprocessOutcome`] of the current assertion set, with the
    /// assertion count it was computed at (see
    /// [`Self::bv_preprocess_assertions`]); cleared on push/pop/reset so a
    /// count can never alias a different assertion set.
    pub(super) bv_preprocess_cache: Option<(
        usize,
        usize,
        crate::solver::bv_preprocess::PreprocessOutcome,
    )>,
    /// Whether a UF application with a BV argument or result has been seen.
    /// Sticky input to the unified-blasting gate: these interfaces need the
    /// explained exchange implemented by the embedded BV bridge.
    pub(super) has_bv_uf_interface: bool,
    /// Whether a **unified BV generation** is active (the BV-circuit
    /// unification campaign, Option A stage 1; see [`bv_unified`]).
    /// Mirrors `BvSolver::is_unified` on the solver side so the rebasing
    /// sites and the assertion path can decide without borrowing the theory
    /// solvers out from under the `TheoryManager`.
    pub(super) bv_unified: bool,
    /// Pending **order-encoding specs** for large `distinct` over BitVec
    /// (Option A stage 2, see `bv_unified`): one per spine-asserted
    /// `distinct` whose arguments are all bit-vectors of one width and
    /// whose arity exceeds the pairwise threshold.  Each spec carries the
    /// argument wires plus the minted pad wires; the unified link pass
    /// builds its bitonic network into the main core (draining the spec),
    /// and any spec still unbuilt at `check` entry falls back to the
    /// pairwise encoding materialised at base scope (the lazy
    /// architecture's behaviour), so a generation that never engaged or
    /// died leaves the term correctly encoded either way.
    pub(super) bv_order_specs: Vec<BvOrderSpec>,
    /// Order-encoding specs whose network was built into the main core
    /// (kept for the equality-guard sweep at `check` entry).
    pub(super) bv_order_built: Vec<BvOrderSpec>,
    /// `(distinct term, eq atom var)` pairs already guarded by
    /// [`bv_unified::Solver::add_order_spec_eq_guards`] (dedup across
    /// checks).
    pub(super) bv_order_guarded: FxHashSet<(TermId, nixie_sat::Var)>,
    /// Whether every assertion so far is inside the eager pure-BV dispatch's
    /// fragment (updated per assertion; any non-BV/Bool content, a user
    /// scope, or a non-blastable shape clears it).  While true, the unified
    /// link pass stays off: the dispatch's single-shot embedded solve is the
    /// better architecture for that fragment, and linking first would
    /// bit-blast every file twice (once into the main core, once into the
    /// dispatch's instance).
    pub(super) all_assertions_bv_fragment: bool,
    /// Whether some linear constraint was parsed with a too-big `IntConst`
    /// abstracted to a free tableau column (see
    /// `Solver::parse_arith_comparison`).  The abstraction is exact for
    /// refutations and unproven for models, so a `Sat` over it requires the
    /// full-assertion model certification before it may be printed.
    ///
    /// Scope-consistent: snapshotted by `push`, restored by `pop`, cleared
    /// by `reset` – the same contract as `has_quantifiers`.
    pub(super) arith_abstracted_big_const: bool,
    /// The too-big `IntConst` terms abstracted to tableau columns so far
    /// (parse-structural: grows monotonically, never retracted – the same
    /// hash-consed constant is the same column whenever it is parsed again).
    /// [`Solver::emit_big_const_distinctness`] turns pairs of them into
    /// `c_i ≠ c_j` units.
    pub(super) arith_big_const_terms: Vec<TermId>,
    /// How many prefixes of `arith_big_const_terms` already have every pair
    /// emitted.  Pairs are tautologies in the real semantics (distinct
    /// `IntConst` terms are distinct values), so losing one to a `pop` costs
    /// propagation power, never soundness.
    pub(super) arith_big_const_pair_watermark: usize,
    /// Whether we've seen arithmetic BV operations (division/remainder)
    /// Used to decide when to run eager BV checking
    pub(super) has_bv_arith_ops: bool,
    /// Arithmetic terms (Int/Real variables for model extraction)
    pub(super) arith_terms: FxHashSet<TermId>,
    /// Fresh constants introduced by `eliminate_nonbool_ite` to stand for
    /// non-Bool `ite` subterms (named `__nixie_ite_*`).  These are the terms
    /// whose value is fixed by an `ite` side-condition equality and that must
    /// merge with their constant value in EUF for congruence closure to reduce
    /// nested UF chains (the EufLaArithmetic/hard family).  Tracked so the
    /// z3-style triangle axiomatization can target exactly them, keeping the
    /// added boolean structure small.
    pub(super) ite_result_terms: FxHashSet<TermId>,
    /// Definitions of those same fresh `__nixie_ite_*` constants (recorded
    /// by `eliminate_nonbool_ite`): variable → `(cond, then-branch,
    /// else-branch)`, branches already substituted.  Consumed by
    /// [`Solver::derive_parity_lemmas`] to evaluate a column's two-phase
    /// image (its value under `cond` true / false) exactly.  Entries are
    /// keyed by hash-consed `TermId`s and written idempotently (the same
    /// `ite` term always maps to the same fresh variable), so the map may
    /// safely outlive the scope that created an entry: a stale entry is
    /// only ever consulted for variables that occur in the *current*
    /// assertions, and those re-created after a `pop` re-insert the same
    /// key with the same definition.  Cleared on `reset`.
    pub(super) ite_defs: FxHashMap<TermId, parity_lemma::IteDef>,
    /// Monotone counter bumped on every user-level mutation that can change
    /// the parity-lemma basis (`assert` / `assert_named` / `pop`).  The
    /// derivation in [`Solver::derive_parity_lemmas`] runs at the next
    /// `check_core` entry after a bump – never per theory check (the
    /// measured failure mode; see
    /// `docs/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).
    pub(super) parity_generation: u64,
    /// Value of [`Solver::parity_generation`] at the last derivation.
    pub(super) parity_last_derived: u64,
    /// Integer-equality rows harvested from the assertions, scoped by the
    /// trail (`TrailOp::ParityScanAdded`).
    pub(super) parity_rows: Vec<parity_lemma::ParityRow>,
    /// Number of assertions already harvested into
    /// [`Solver::parity_rows`]; restored by the same trail op on `pop`.
    pub(super) parity_watermark: usize,
    /// Ground xor lemmas already emitted (hash-consed term ids), scoped by
    /// the trail (`TrailOp::ParityLemmaAdded`) in lockstep with the SAT
    /// clauses `pop` retracts.
    pub(super) parity_lemmas: FxHashSet<TermId>,
    /// Ground FP fold lemmas already emitted (hash-consed term ids), scoped
    /// by the trail (`TrailOp::FpFoldLemmaAdded`) in lockstep with the SAT
    /// clauses `pop` retracts (see `solver/fp_fold.rs`).
    pub(super) fp_fold_lemmas: FxHashSet<TermId>,
    /// Per-`check` flags for the FP fold fall-through (see the FP honesty
    /// gate in `check_core`): fold clauses were asserted this check, so the
    /// gate defers to the search (`fp_fold_pending`) and any `Sat` the
    /// search returns must first survive `try_fp_model_sat`
    /// (`fp_fold_verify`).  Both reset at `check_core` entry.
    pub(super) fp_fold_pending: bool,
    pub(super) fp_fold_verify: bool,
    /// Function symbols that appear inside an asserted quantifier (the body or
    /// a trigger of a `forall`/`exists`). `purify_numeric_uf_args` skips
    /// abstracting the numeric arguments of any function in this set, so a
    /// quantified goal's ground pins (`(= (g 0) 10)`) reach MBQI / model-
    /// certification as clean `Eq` nodes rather than the mangled
    /// `And(g v 10, v 0)` the certifier cannot certify. Per-function (not
    /// global) so an *unrelated* quantifier over `g` does not suppress `f`'s
    /// purification. Also marks interfaces owned by quantifier completion.
    /// Snapshotted on push and restored on pop: a stale owner would suppress
    /// ground finite-domain checking after its quantifier has been retracted.
    pub(super) quantifier_uf_funcs: FxHashSet<nixie_core::interner::Spur>,
    /// Numeric-argument purification proxies: maps each abstracted numeric
    /// argument term to its fresh proxy variable (`(f 3)` -> `(f v)` records
    /// `3 -> v`). Used by `eval_in_model` so `(get-value ((f 3)))` resolves the
    /// original application to its purified twin's model value instead of
    /// echoing it (pr30: purification_preserves_get_value_on_original_application).
    /// Accumulates across `assert`s; a stale entry only makes eval try a proxy
    /// that is no longer asserted (harmless – eval falls back to the original).
    pub(super) numarg_proxies: FxHashMap<TermId, TermId>,
    /// Numeric **constants that must be visible to theory combination**, with
    /// their literal values.
    ///
    /// `nelson_oppen_combine`'s arithmetic-to-EUF probe only pairs terms that
    /// are both EUF application arguments *and* arithmetic interface terms. A
    /// constant in an argument position is an application argument but not, on
    /// its own, an interface term – so a pair like `(n, 1)` is never proposed,
    /// the entailed `n = 1` is never derived, and the congruence that rests on
    /// it never fires. Pinning the constant (a tautological `c = c` row,
    /// asserted every round because theory resets wipe encode-time state)
    /// makes it visible and closes that gap.
    ///
    /// Two populations reach here, both from `purify_numeric_uf_args`:
    ///
    /// * constant arguments of a function the per-function gate leaves
    ///   **un-purified** because it appears inside a quantifier – congruence
    ///   then closes `f(y) = f(3)` (the `pr30#3` class);
    /// * constant **array indices** of `select`/`store`, which are pinned
    ///   rather than purified because the array theory matches indices by
    ///   `TermId` – congruence then closes `select(A, n) = select(A, 1)`
    ///   (see `docs/studies/2026-09-14-array-index-entailed-equal-to-a-constant.md`).
    pub(super) interface_const_pins: FxHashMap<TermId, Rational64>,
    /// Care-graph split pairs for trailed dedup.
    pub(super) care_split_pairs: FxHashSet<(TermId, TermId)>,
    /// Numeric-equality trichotomy pairs already emitted by
    /// `ensure_numeric_equality_splits`. The trichotomy clauses persist in the
    /// SAT core across `check`s (the core only backtracks to root, it does not
    /// remove base clauses), so re-emitting them every `check` accumulated
    /// duplicates forever (scope_rebase: counts climbed [28,36,44,…]). Dedup
    /// across `check`s here. Accumulates like `care_split_pairs`-style sets;
    /// a stale entry after `pop` only suppresses re-emitting a clause that is
    /// still present (SAT base clauses survive `pop`), so it is sound to leave.
    pub(super) numeric_eq_split_pairs: FxHashSet<(TermId, TermId)>,
    /// Grammar-driven arithmetic purification state (QF_ANIA): rewrites
    /// non-polynomial numeric subterms (select, compound, …) under arith
    /// operators into fresh shared vars so NIA sees pure polynomials.
    pub(super) arith_purify: purify_arith::PurifyState,
    /// Index terms of equality-`ite` lookup tables flattened by
    /// [`Solver::flatten_eq_ite_tables`].  Used for eager finite-domain case
    /// splits so CDCL pins `(= idx k)` and table covering clauses unit-propagate.
    pub(super) table_index_terms: FxHashSet<TermId>,
    /// Domain case-split equalities for table indices: `idx → [(k, lit(= idx k))]`
    /// in ascending `k` order.  Built by [`Solver::eager_table_index_case_split`]
    /// and used to boolean-link comparison atoms (`>`, `>=`, …) so nested ite
    /// guards like `(> j0 0)` unit-propagate once a domain value is chosen.
    pub(super) table_index_domain_eqs: FxHashMap<TermId, Vec<(i64, nixie_sat::Lit)>>,
    /// Terms known to be 0/1-valued (flattened binary tables + folds).
    pub(super) zero_one_terms: FxHashSet<TermId>,
    /// Union of equality-ite keys seen for each table index (for domain split
    /// when only a one-sided bound is asserted).
    pub(super) table_index_keys: FxHashMap<TermId, Vec<i64>>,
    /// Unit equality aliases from nullary define-fun (`(= name body)`): map both
    /// sides to the named variable so bounds on `name` apply to inlined `body`
    /// table indices (EM inlines Discord's body at parse time).
    pub(super) unit_eq_rep: FxHashMap<TermId, TermId>,
    /// Heuristic score for domain value `k` of table index `idx`: sum of
    /// absolute constant payloads at that key across flattened tables.  Used to
    /// VSIDS-bump high-value domain equalities first (e.g. R9-heavy indices).
    pub(super) table_index_key_score: FxHashMap<TermId, FxHashMap<i64, i64>>,
    /// Flattened table results known to be 0/1-valued (for cheap result domain
    /// split + comparison linking so `(> r 0)` unit-props when `r` is fixed).
    pub(super) binary_table_results: FxHashSet<TermId>,
    /// Datatype constructor constraints: variable -> constructor name
    /// Used to detect mutual exclusivity conflicts (var = C1 AND var = C2 where C1 != C2)
    pub(super) dt_var_constructors: FxHashMap<TermId, nixie_core::interner::Spur>,
    /// Cache for parsed arithmetic constraints, keyed by the comparison term id.
    /// `ParsedArithConstraint` is purely structural (depends only on the term graph),
    /// so it is safe to reuse across CDCL backtracks.
    pub(super) arith_parse_cache: FxHashMap<TermId, Option<ParsedArithConstraint>>,
    /// Comparison atoms whose linear parse failed because the folded
    /// constant (or a coefficient) left `Rational64` width mid-walk – a
    /// *structural* fact about the atom, so exactly like
    /// [`Self::arith_parse_cache`] it is never rolled back on `pop`.  Such an
    /// atom carries no linear constraint and must not be trusted as a free
    /// Boolean: `arith_atoms_need_theory` gates every verdict over it to
    /// `Unknown`.  (Construction-time constant folding in `TermManager`
    /// removes the wide-literal cases before a parse ever sees them; this is
    /// the residual class – accumulated sums across nested `Sub`/`Mul`.)
    pub(super) arith_parse_overflow: FxHashSet<TermId>,
    /// Set of compound term ids whose theory-variable sub-graph has been fully
    /// traversed by `track_theory_vars`.  Avoids redundant O(depth) re-walks
    /// when the same sub-expression appears in multiple parent constraints.
    pub(super) tracked_compound_terms: FxHashSet<TermId>,
    /// Tseitin-encoding memo: term id -> (literal returned by `encode_depth`,
    /// polarity the term's clauses were emitted under).
    ///
    /// `get_or_create_var` caches only the SAT *variable*; without this map the
    /// encoder re-descends into every occurrence of a shared sub-term, which is
    /// exponential on a hash-consed DAG (each level referencing the previous
    /// twice gives `2^n` re-encodes and `2^n` duplicate clauses).
    ///
    /// The polarity component exists because `And`/`Or` are the only arms whose
    /// emitted clauses depend on more than the term itself: under
    /// `polarity_aware` they emit just one implication direction.  A hit is
    /// therefore only valid when the cached polarity covers the one the arm
    /// would use now (`Both` covers everything).  `collect_polarities` only
    /// ever *widens* a term's polarity, so on a widening miss the term is
    /// re-encoded – emitting the missing direction (plus harmless duplicates
    /// of the old one) – and the entry settles at `Both`.  Every other arm's
    /// clause set is polarity-independent, so those entries are stored as
    /// `Both` directly.
    ///
    /// Lifetime: every write is journalled as
    /// [`TrailOp::EncodedTermAdded`](super::solver::trail::TrailOp), so `pop`
    /// retracts exactly the entries whose clauses the matching `sat.pop()`
    /// retracts and keeps the ones written at an outer level (whose clauses
    /// survive).  Cleared wholesale only by `reset`.
    pub(super) encoded_terms: FxHashMap<TermId, (Lit, Polarity)>,
    /// Cache for FP constraint checking results.
    pub(super) fp_constraint_cache: FxHashMap<TermId, FpConstraintData>,
    /// Set to `true` when `encode` aborted a branch because the term nesting
    /// depth exceeded [`ENCODE_DEPTH_LIMIT`].  A truncated encoding leaves the
    /// affected sub-formula under-constrained, so the solver must answer
    /// `Unknown` rather than trust a model built over an incomplete encoding.
    pub(super) encode_depth_exceeded: bool,
    /// A finite-set term was encoded, but there is no set theory to constrain
    /// its atoms yet.
    ///
    /// `set.member`, `set.subset` and `set.card` become opaque SAT atoms with
    /// nothing forcing them to agree with set semantics, so the SAT layer is
    /// free to pick either value. Dropped constraints keep `Unsat` sound –
    /// fewer clauses can only make a refutation harder – but a `Sat` may rest
    /// on an assignment no set satisfies, which is a wrong answer. This flag
    /// degrades exactly that case to `Unknown`.
    pub(super) set_terms_unconstrained: bool,
    /// Monotonic "a set- or bag-sorted term was encoded at least once".
    /// Gates the per-assertion set/bag re-survey (which walks the whole
    /// assertion stack); with no such term anywhere the reductions are
    /// provably empty, so the survey is skipped. Monotonic on purpose: a
    /// `pop` that removes the last set term keeps the slow path – never
    /// the reverse – so the gate can only be conservative.
    pub(super) has_set_or_bag_terms: bool,
    /// Honesty gate (soundness) for finite fields: `true` once any FF-sorted
    /// term or a container of fields occurs in an assertion/encoding. The FF decision procedure
    /// (`check_ff.rs`) runs as an eager whole-problem dispatch; if an FF term
    /// still reached CDCL(T), no engine owns it, and a `Sat` would rest on an
    /// assignment no field satisfies. Degrades exactly that case to `Unknown`.
    pub(super) ff_terms_unconstrained: bool,
    /// The current check's complete goal was solved and model-validated by
    /// the FF dispatcher. Reset for every core check, never scope-restored.
    /// This must not clear the persistent, scope-trailed FF presence flag:
    /// a later assertion can move the goal outside the supported fragment.
    pub(super) ff_dispatch_answered: bool,
    /// Set to `true` when any array `select`/`store` operation is encoded.  Gates
    /// the lazy array-axiom instantiation refinement (see
    /// [`Solver::instantiate_array_axioms`]) so non-array problems pay no cost.
    pub(super) has_array_ops: bool,
    /// Per-solver memo of terms *proven* free of array operations
    /// (`Select`/`Store`/`array_sorted`), so `mark_array_ops`'s per-assert
    /// walk skips proven subtrees instead of re-walking every shared
    /// meganode prefix (same shape as `blastable_memo`; solver-owned
    /// because TermIds are manager-relative).
    pub(super) array_free_memo: core::cell::RefCell<FxHashSet<TermId>>,
    /// Shared budget for independent model certificates.
    pub(super) certified_array_model: Option<FxHashMap<TermId, TermId>>,
    completion_work: Arc<array_completion_certify::CompletionWork>,
    replaced_candidate: Option<array_completion_certify::ReplacedCandidate>,
    candidate_certified_as_printed: bool,
    /// Incremental array-theory bookkeeping (Stage 1 of
    /// `docs/ARRAY_THEORY_PLAN.md`): every `select(array, index)` term
    /// internalised by the encoder, recorded as `(select_term, array, index)`.
    /// Populated at encode time and retracted on `pop`/`reset` via the trail.
    /// Pure bookkeeping for now – no propagation – so Stages 2–5 can react to
    /// reads/writes during the CDCL search instead of collecting them afresh
    /// each lazy-refinement round.
    #[allow(dead_code)]
    pub(super) array_select_terms: Vec<(TermId, TermId, TermId)>,
    /// Same as [`array_select_terms`] for `store(base, index, value)` terms,
    /// recorded as `(store_term, base, index, value)`.
    #[allow(dead_code)]
    pub(super) array_store_terms: Vec<(TermId, TermId, TermId, TermId)>,
    /// Incremental array-theory index (Stage 5 of `ARRAY_THEORY_PLAN.md`):
    /// `base -> store terms` and `array -> select terms`, scoped by the user
    /// context.  Populated at encode time alongside the flat Stage-1 records
    /// above; the event-driven stages (3–6) consume it for O(1) lookup of the
    /// reads/writes on an array instead of rescanning the formula each
    /// lazy-refinement round.
    pub(super) array_theory: array_theory::ArrayTheory,
    /// Ground array-axiom instances (read-over-write / extensionality /
    /// select-congruence) already added to the SAT core as lemmas, keyed by the
    /// interned lemma term id.  Guarantees each valid instance is asserted at
    /// most once, which makes the in-loop refinement in `check` terminate: every
    /// refinement round either adds a strictly new instance or reports `Sat`.
    pub(super) array_axiom_instances: FxHashSet<TermId>,
    /// Whether the lazy array-axiom refinement loop reached its fixpoint in
    /// the last `check` (every applicable instance asserted, candidate model
    /// violating none).  `Context`'s array honesty gate consults this: a
    /// positive `store = store` equality that survived to `Sat` used to be
    /// downgraded to `Unknown` unconditionally, but a fixpoint of the
    /// refinement loop *is* the element-wise agreement check that gate was
    /// waiting for.  Left `false` when the instance budget ran out – that
    /// exit is not a fixpoint, and certifying it would fabricate `Sat`.
    pub(super) array_axioms_saturated: bool,
    /// Witness pairs minted by the array refinement loop in the current
    /// `check` (see `array_axioms::MAX_ARRAY_WITNESS_PAIRS`).  Reset at
    /// every `check_core` entry.
    pub(super) array_witness_mints: usize,
    /// Set when the witness budget refused a mint in the current `check`:
    /// the refinement is NOT saturated (a separated pair may lack its
    /// differing-read witness), so the array honesty gate must answer
    /// `Unknown` rather than certify the candidate model.
    pub(super) array_witness_budget_exhausted: bool,
    /// `div` / `mod` / numeric-`ite` terms whose defining axioms have already
    /// been asserted (see [`Solver::instantiate_arith_axioms`]).  The linear
    /// solver treats those terms as opaque atoms, so this set is what tells the
    /// honesty gate whether an atom's meaning is actually present: an atom
    /// mentioning a term that is *not* in here has no theory semantics and
    /// `check` must answer `Unknown`.
    pub(super) arith_defined_terms: FxHashSet<TermId>,
    /// Whether the *current* check's verdict came from the nonlinear
    /// dispatcher (`dispatch_nl_solver` / `dispatch_ff_solver`), which
    /// encodes the arithmetic terms the linear CDCL(T) path cannot
    /// axiomatize (symbolic-divisor division, nonlinear products) as exact
    /// polynomial constraints. The `arith_defs_incomplete` honesty gate
    /// exists for the *linear* path – an undefined term there is a free
    /// Boolean – and must not veto a verdict from the engine that decided
    /// exactly those terms. Cleared at every `check_core` entry.
    pub(super) nl_dispatch_answered: bool,
    /// The transcendental (delta-ICP) dispatcher answered THIS check: its
    /// verdicts rest on its own interval arithmetic over the original
    /// assertions, so the linear-layer honesty gates that would otherwise
    /// downgrade a `Sat` (unparseable atoms, big-const abstraction) do not
    /// apply to it.  See `check_trans`.
    pub(super) trans_dispatch_answered: bool,
    /// The last `Sat` verdict was a δ-satisfiability witness of the
    /// transcendental theory (the CLI prints `delta-sat` for it).
    pub(crate) trans_delta_sat: bool,
    /// z3-style triangle-axiom pairs `(ite-result term, const)` already
    /// asserted (see [`Solver::axiomatize_arith_constant_equalities`]).
    /// Trailed so the axiomatization is idempotent across repeated `check`s on
    /// an unchanged goal yet re-runs for a pair whose clauses a `pop` retracted.
    pub(super) arith_const_axiom_pairs: FxHashSet<(TermId, i64)>,
    /// Ground datatype-axiom instances (exhaustiveness, exclusivity,
    /// reconstruction, selector-over-constructor, congruence, acyclicity)
    /// already added to the SAT core as lemmas, keyed by the interned lemma
    /// term id.  See [`Solver::instantiate_dt_axioms`].
    pub(super) dt_axiom_instances: FxHashSet<TermId>,
    /// Ground array/datatype roots introduced by assertion encoding and quantifier
    /// instances. Rolled back with the clauses that reference them.
    pub(super) ground_instance_roots: FxHashSet<TermId>,
    /// Ground array ITE branch definitions installed in the current scopes.
    pub(super) array_ite_definitions: FxHashSet<TermId>,
    /// Encoded ordinary UF applications whose numeric constants were not pinned.
    /// These require a concrete function-interpretation certificate at Sat.
    pub(super) unpinned_uf_apps: FxHashSet<TermId>,
    /// Scope-local rewrites of quantified ground instances and their definitions.
    pub(super) prepared_ground_instances: FxHashMap<(TermId, bool), TermId>,
    /// Set to `true` when the datatype axiom budget ran out before every
    /// instance had been asserted.  The remaining axiomatisation is then a
    /// strict subset of the theory, so `Unsat` is still trustworthy but a `Sat`
    /// must be reported as `Unknown`.
    pub(super) dt_axioms_incomplete: bool,
    /// Terms that the *current* assertion stack pins to a concrete integer,
    /// i.e. `t` appears in some top-level `(assert (= t <literal>))`.
    ///
    /// Consumed by [`Solver::finite_expand_assertion`] so that a quantifier
    /// guard such as `(< i n)` counts as a concrete bound once `(= n 5)` has
    /// been asserted.  Every entry is a consequence of the live assertion set,
    /// so substituting it preserves both `sat` and `unsat`.
    ///
    /// Folded in incrementally (see `entailed_int_consts_upto`) to keep the
    /// scan linear in the number of assertions over a whole run instead of
    /// quadratic, and dropped wholesale by `pop` – an entry justified by a
    /// retracted assertion must never survive it.
    pub(super) entailed_int_consts: FxHashMap<TermId, num_bigint::BigInt>,
    /// How many entries of `assertions` have been folded into
    /// `entailed_int_consts`.  Reset to `0` by `pop`, which invalidates the
    /// whole map.
    pub(super) entailed_int_consts_upto: usize,
    /// Test-only: the SAT clause count sampled at each MBQI **round boundary**
    /// this solver has crossed since it was created, cumulative over every
    /// `check`.
    ///
    /// A round boundary is the one place the quantifier loop re-enters the
    /// search: it encodes the round's instantiation / e-matching lemmas, calls
    /// [`Self::rebase_theory_state`] and builds a fresh `TheoryManager`.  Both
    /// facts a "repeated `check-sat` costs no clauses" claim needs are in this
    /// one vector – `len()` says how many boundaries were crossed (a plateau
    /// measured over calls that cross none measures nothing), and the values say
    /// what each crossing cost.  See `solver::scope_rebase_tests`.
    #[cfg(test)]
    pub(crate) mbqi_round_clauses: Vec<usize>,
    /// The most recent [`Self::check`]'s verdict, with the goal fingerprint it
    /// was computed from; see [`verdict_cache`].  Dropped by
    /// [`Self::invalidate_results`], the same hook that drops `model`.
    pub(super) last_check: Option<(GoalFingerprint, SolverResult)>,
    /// Monotone counter of *settings* changes – see [`Self::settings_changed`].
    ///
    /// Bumped by every mutator of something a [`Self::check`] reads that is not
    /// the assertion stack (the logic, the SAT engine's random seed, the
    /// configuration, the unsat-core and branching switches), and carried in the
    /// goal fingerprint so a cached verdict cannot survive one of them.
    pub(super) settings_epoch: u64,
    /// Terms already given an explicit integer case-split lemma during the
    /// current `check`, so we never re-split the same term.  Deduplication
    /// makes the in-loop non-convex-LIA refinement terminate (see
    /// [`Solver::refine_int_case_split`]).
    pub(super) case_split_terms: FxHashSet<TermId>,
    /// CERTIFICATE-mode numeric equality: during
    /// [`Solver::model_certifies_assertions`] the shared evaluator treats an
    /// exact value COLLISION on `=` as TRUE (the equality holds under the
    /// assignment – a positive verification), while the refutation gates keep
    /// the collision `Undetermined` (a collision must never veto a `not (=
    /// ..)` candidate – see `combine_eq`).  Saved/restored around the
    /// certificate's evaluations; evaluation-local, never trailed.
    pub(super) eq_collision_verifies: core::cell::Cell<bool>,
    /// The certificate's δ-instantiation (`real + δ₀·delta` concretizes the
    /// strict-bound deltas – the same trick as the dive leaf's snapshot,
    /// item 90): computed once per [`Solver::model_certifies_assertions`]
    /// from [`ArithSolver::delta_instantiation_exact`]; `None` when no
    /// positive δ₀ exists (a point that violates its own strict bounds –
    /// the certificate then reads without instantiation and the boundary
    /// comparisons soften as ever).  Evaluation-local, never trailed.
    pub(super) certify_delta0: core::cell::RefCell<Option<num_rational::BigRational>>,

    /// Minted CDCL-visible LIA branch atoms (`(>= form k)`, the item-96
    /// channel – see the `LiaBranchRequest` type in the arithmetic solver).
    /// Memo: an already-minted atom is never re-minted (the term is
    /// hash-consed, so the same (form, k) request lands here twice at
    /// most).  The atoms are ordinary Boolean atoms in the SAT database,
    /// permanent for the search like every learned clause.
    pub(super) lia_branch_atoms: FxHashSet<TermId>,
    /// Reset-and-re-solve rounds spent minting LIA branch atoms within the
    /// current `check` (bounded so a pathological walk cannot loop the
    /// channel forever; budget out ⇒ the honest `Unknown` the
    /// `resource_exhausted` gate already owns).
    pub(super) lia_branch_rounds: u32,
    /// Number of reset-and-re-solve refinement rounds spent on integer
    /// case-splitting within the current `check`.  Capped by
    /// [`MAX_CASE_SPLIT_ROUNDS`] in `int_case_split`.
    pub(super) case_split_rounds: u32,
    /// How many refuted candidate models have been excluded by
    /// [`model_blocking::Solver::block_refuted_model`] at the *current*
    /// context scope, and equivalently how many model-blocking clauses are
    /// live in the SAT database.
    ///
    /// Deliberately **not** per-search (unlike `case_split_rounds`): the
    /// clauses are permanent in `self.sat` until `Solver::pop` retracts them
    /// with `self.sat.pop()`, so a counter reset at `check_core` entry would
    /// let a second `check` report `Unsat` off a database still restricted by
    /// the first one's blocking clauses – a wrong `unsat`, strictly worse than
    /// the spurious `Unknown` the whole mechanism exists to remove.  It is
    /// snapshotted in [`trail::ContextState`] (restored by `pop` in lockstep
    /// with `sat.pop()`), zeroed only by `Solver::reset`, and never touched by
    /// `invalidate_results`.
    ///
    /// Nonzero means "the search space is restricted": see
    /// [`Solver::blocking_clauses_present`].
    pub(super) model_blocking_active: usize,
    /// Blocking clauses added for `Unrepresentable` refutations (the
    /// evaluator's width limit – not a certified-bad exclusion).
    /// Snapshot in `ContextState` in lockstep with
    /// `model_blocking_active`, so a `pop` retracting the clauses
    /// retracts the count.  While nonzero, the `Unsat`-after-blocking
    /// downgrade stays in force (upstream #40); at zero, every live
    /// block excludes only provable assertion-violators and an `Unsat`
    /// over them is a genuine `Unsat`.
    pub(super) model_blocks_nongenuine: usize,
    /// Exact model values for the nonlinear-real variables that [`Model`]
    /// cannot hold – the `(get-model)` side-channel for algebraic witnesses
    /// (`√2`-style values with no rational form). Populated ONLY all-or-nothing
    /// and only by a real cell decomposition's `Sat` (see `check_nlsat`);
    /// cleared on entry to every nonlinear dispatch and invalidated by
    /// `invalidate_results` with the rest of the last check's state.
    pub(super) nl_algebraic_values: FxHashMap<TermId, nixie_theories::nl_witness::NlWitnessValue>,
    /// `dt.size!` variables whose model entries the CURRENT build actually
    /// re-derived from a reconstructed value (`rederive_size_measures`).
    /// The collision gate consults this: a size side is only in scope when
    /// its value is authoritative (a failed derivation leaves the tableau
    /// default, which is noise for this purpose).
    pub(super) dt_derived_size_vars: FxHashSet<TermId>,
    /// Test-only event log: one entry per ground candidate model, recording
    /// whether `self.model` was still populated when `check_core` reached the
    /// case-split / array-axiom repair paths.
    ///
    /// The repairs read the candidate model to decide what needs repairing
    /// (`instantiate_array_axioms` reads it to skip axiom instances the
    /// candidate already satisfies), and the refutation gate used to run
    /// *before* them and clear it. Nothing observable from outside
    /// distinguishes "the repairs ran on a live model" from "the repairs ran
    /// on `None` and degenerated into eager instantiation", so the ordering
    /// is pinned here instead. (Upstream #40.)
    #[cfg(test)]
    pub(super) repair_paths_saw_model: Vec<bool>,
    /// Arrangement-split refinement rounds used (see
    /// `refine_arrangement_splits`); capped by `MAX_ARRANGEMENT_ROUNDS`.
    pub(super) arrangement_rounds: u32,
    /// Rounds of the lazy congruence-gap repair used by the current check.
    /// Budgeted: the repair's care-splits perturb the search, and on goals
    /// the plain search already decides (`wisas/xs_8_13`, ~7 s `unsat`) an
    /// unbounded loop turned it into a timeout.  The budget trades back.
    pub(super) congruence_gap_repair_rounds: u32,
    /// Static formula features collected from `self.assertions` at the start of
    /// the most recent [`Solver::check_core`] – the nixie port of Z3's
    /// `ast/static_features`.  `None` before the first check (or after the goal
    /// changed via [`Solver::invalidate_results`]); feature-driven knob
    /// decisions (VSIDS, the difference-logic bound-propagation family) re-read
    /// it on every check.  See [`self::static_features`].
    pub(super) last_features: Option<StaticFeatures>,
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
pub(super) fn encode_depth_limit() -> u32 {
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

    /// Record a nullary `define-fun` alias (`name ≡ body`) for the solver's
    /// unit-equality representative machinery, without asserting anything.
    ///
    /// The Context no longer asserts `(= name body)` (quadratic ingestion on
    /// macro-heavy inputs; the equality is definitionally satisfiable and the
    /// parser inlines every use), but the unit-equality representative
    /// fold (`fold_unit_eq_reps`) still
    /// wants later assertions that carry the raw `body` DAG to fold onto the
    /// named representative – this feeds it exactly the entry the asserted
    /// equality used to produce.
    pub fn note_define_fun_alias(&mut self, name: TermId, body: TermId, manager: &mut TermManager) {
        let eq = manager.mk_eq(name, body);
        self.note_unit_eq_alias(eq, manager);
        self.define_fun_equations.push(eq);
    }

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
        let freeze_collapse = crate::solver::freeze_collapse_enabled();
        let sat_config = SatConfig {
            restart_strategy: config.restart_strategy,
            enable_bve: freeze_collapse,
            enable_equiv_substitution: freeze_collapse,
            enable_inprocessing: config.enable_inprocessing
                && crate::env::get_os("NIXIE_SMT_NO_INPROC").is_none(),
            inprocessing_interval: crate::env::get("NIXIE_SMT_INPROC_INT")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(config.inprocessing_interval),
            // CDCL(T) branching: VSIDS in both stable and focused modes (z3's
            // `smt_context` runs EVSIDS throughout).  cadical's
            // focused-mode VMTF bursts lose focus on theory-propagated
            // variables; measured 91:45 for VSIDS-everywhere vs
            // VMTF-focused on a 150-file QF_UF sample.
            // Debug/measurement override (NIXIE_SAT_VMTF_FOCUS=1): run the
            // cadical default VMTF-focused branching in the CDCL(T) path.
            // The default stays `false` (the measured 91:45 QF_UF decision);
            // this knob exists so that decision can be re-measured after
            // search-core changes without a rebuild.
            focused_vmtf: crate::env::get("NIXIE_SAT_VMTF_FOCUS").is_ok_and(|v| v == "1"),
            external_branching: if config.enable_domain_first_branching {
                Some(priority_heuristic)
            } else {
                None
            },
            ..SatConfig::default()
        };

        // Note: The following features are controlled by the SAT solver's preprocessor
        // and clause management systems. We pass the configuration but the actual
        // implementation is in nixie-sat:
        // - Clause minimization (via RecursiveMinimizer)
        // - Clause subsumption (via SubsumptionChecker)
        // - Variable elimination (via Preprocessor::variable_elimination)
        // - Blocked clause elimination (via Preprocessor::blocked_clause_elimination)
        // - Symmetry breaking (via SymmetryBreaker)

        Self {
            blastable_memo: core::cell::RefCell::new(FxHashSet::default()),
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
            branch_priority,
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
            arith: ArithSolver::mixed(),
            bv: BvSolver::new(),
            diff: nixie_theories::DiffLogicSolver::new(true),
            registered_theories: RegisteredTheories::default(),
            derived_reasons: theory_manager::DerivedReasons::default(),
            #[cfg(feature = "std")]
            #[cfg(feature = "nlsat")]
            nlsat: None,
            mbqi: MBQIIntegration::new(),
            unowned_quantifier_seen: false,
            debug_tag: None,
            ematch_engine: EmatchingEngine::new(EmatchingConfig::default()),
            has_quantifiers: false,
            next_skolem_id: 0,
            last_iface_repair_vocab: 0,
            next_distinct_id: 0,
            has_injective_distinct: false,
            injective_distinct_specs: Vec::new(),
            colocated_split_done: FxHashSet::default(),
            distinct_guard_clauses: FxHashSet::default(),
            colocated_rounds: 0,
            suppress_numeric_eq_trichotomy: false,
            pending_numeric_eq_splits: Vec::new(),
            draining_numeric_eq_splits: false,
            solving: false,
            term_to_var: FxHashMap::default(),
            var_to_term: Vec::new(),
            var_to_constraint: FxHashMap::default(),
            constraint_sweep_pending: Vec::new(),
            constraint_sweep_cursor: 0,
            var_to_parsed_arith: FxHashMap::default(),
            logic: None,
            assertions: Vec::new(),
            define_fun_equations: Vec::new(),
            certificate_assertions: Vec::new(),
            bag_minted_eq_atoms: FxHashSet::default(),
            bag_declined_folds: FxHashMap::default(),
            bag_fun_defs: FxHashMap::default(),
            named_assertions: Vec::new(),
            assumption_vars: FxHashMap::default(),
            model: None,
            unsat_core: None,
            ff_certificate: None,
            certification_failure: None,
            context_stack: Vec::new(),
            trail: Vec::new(),
            theory_processed_up_to: 0,
            produce_unsat_cores: false,
            has_false_assertion: false,
            polarities: FxHashMap::default(),
            polarity_aware: true, // Enable polarity-aware encoding by default
            theory_aware_branching: true, // Enable theory-aware branching by default
            proof: if proof_enabled {
                Some(Proof::new())
            } else {
                None
            },
            simplifier: Simplifier::new(),
            statistics: Statistics::new(),
            check_deadline: None,
            check_theory_conflict_ceiling: 0,
            bv_terms: FxHashSet::default(),
            has_bv_ring_ops: false,
            has_bv_wide_mul: false,
            bv_elim_var_occurrences: FxHashMap::default(),
            bv_elim_deferred: Vec::new(),
            bv_preprocess_at_count: usize::MAX,
            bv_preprocess_cache: None,
            deferred_bv_asserts: Vec::new(),
            deferred_flush_pending: false,
            deferred_eliminations: Vec::new(),
            has_bv_uf_interface: false,
            bv_unified: false,
            bv_order_specs: Vec::new(),
            bv_order_built: Vec::new(),
            bv_order_guarded: FxHashSet::default(),
            all_assertions_bv_fragment: true,
            arith_abstracted_big_const: false,
            arith_big_const_terms: Vec::new(),
            arith_big_const_pair_watermark: 0,
            has_bv_arith_ops: false,
            arith_terms: FxHashSet::default(),
            ite_result_terms: FxHashSet::default(),
            ite_defs: FxHashMap::default(),
            parity_generation: 0,
            parity_last_derived: 0,
            parity_rows: Vec::new(),
            parity_watermark: 0,
            parity_lemmas: FxHashSet::default(),
            fp_fold_lemmas: FxHashSet::default(),
            fp_fold_pending: false,
            fp_fold_verify: false,
            quantifier_uf_funcs: FxHashSet::default(),
            numarg_proxies: FxHashMap::default(),
            interface_const_pins: FxHashMap::default(),
            care_split_pairs: FxHashSet::default(),
            numeric_eq_split_pairs: FxHashSet::default(),
            arith_purify: purify_arith::PurifyState::new(),
            table_index_terms: FxHashSet::default(),
            table_index_domain_eqs: FxHashMap::default(),
            zero_one_terms: FxHashSet::default(),
            table_index_keys: FxHashMap::default(),
            unit_eq_rep: FxHashMap::default(),
            table_index_key_score: FxHashMap::default(),
            binary_table_results: FxHashSet::default(),
            dt_var_constructors: FxHashMap::default(),
            arith_parse_cache: FxHashMap::default(),
            arith_parse_overflow: FxHashSet::default(),
            tracked_compound_terms: FxHashSet::default(),
            encoded_terms: FxHashMap::default(),
            fp_constraint_cache: FxHashMap::default(),
            encode_depth_exceeded: false,
            set_terms_unconstrained: false,
            has_set_or_bag_terms: false,
            ff_terms_unconstrained: false,
            ff_dispatch_answered: false,
            has_array_ops: false,
            array_free_memo: core::cell::RefCell::new(FxHashSet::default()),
            certified_array_model: None,
            completion_work: Arc::default(),
            replaced_candidate: None,
            candidate_certified_as_printed: false,
            array_select_terms: Vec::new(),
            array_store_terms: Vec::new(),
            array_theory: array_theory::ArrayTheory::new(),
            array_axiom_instances: FxHashSet::default(),
            array_axioms_saturated: false,
            array_witness_mints: 0,
            array_witness_budget_exhausted: false,
            arith_defined_terms: FxHashSet::default(),
            nl_dispatch_answered: false,
            trans_dispatch_answered: false,
            trans_delta_sat: false,
            arith_const_axiom_pairs: FxHashSet::default(),
            dt_axiom_instances: FxHashSet::default(),
            ground_instance_roots: FxHashSet::default(),
            array_ite_definitions: FxHashSet::default(),
            unpinned_uf_apps: FxHashSet::default(),
            prepared_ground_instances: FxHashMap::default(),
            dt_axioms_incomplete: false,
            entailed_int_consts: FxHashMap::default(),
            entailed_int_consts_upto: 0,
            #[cfg(test)]
            mbqi_round_clauses: Vec::new(),
            last_check: None,
            settings_epoch: 0,
            case_split_terms: FxHashSet::default(),
            lia_branch_atoms: FxHashSet::default(),
            eq_collision_verifies: core::cell::Cell::new(false),
            certify_delta0: core::cell::RefCell::new(None),
            lia_branch_rounds: 0,
            case_split_rounds: 0,
            model_blocking_active: 0,
            model_blocks_nongenuine: 0,
            dt_derived_size_vars: FxHashSet::default(),
            nl_algebraic_values: FxHashMap::default(),
            #[cfg(test)]
            repair_paths_saw_model: Vec::new(),
            arrangement_rounds: 0,
            congruence_gap_repair_rounds: 0,
            last_features: None,
        }
    }

    /// Get the proof (if proof generation is enabled and the result is unsat)
    #[must_use]
    pub fn get_proof(&self) -> Option<&Proof> {
        self.proof.as_ref()
    }

    /// Get the solver statistics
    #[must_use]
    pub fn get_statistics(&self) -> &Statistics {
        &self.statistics
    }

    /// Reset the solver statistics
    pub fn reset_statistics(&mut self) {
        self.statistics.reset();
    }

    /// Check if theory-aware branching is enabled
    #[must_use]
    pub fn theory_aware_branching(&self) -> bool {
        self.theory_aware_branching
    }

    /// Register a declared constant as an MBQI ground instantiation candidate.
    ///
    /// This must be called from the context layer whenever a `declare-const`
    /// command is processed, so that trigger-free quantifiers can be
    /// instantiated with constants that exist in scope.
    pub fn register_declared_const(&mut self, term: TermId, sort: SortId) {
        self.mbqi.register_declared_const(term, sort);
    }

    /// Check satisfiability of the asserted formulas.
    ///
    /// Wraps the private `Solver::check_core` with the arithmetic-definition
    /// fixpoint.
    /// `div`/`mod`/numeric-`ite` terms are opaque atoms to the linear solver and
    /// only carry meaning once `Solver::instantiate_arith_axioms` has asserted
    /// their defining axioms.  `check_core` axiomatises everything reachable
    /// from the assertions up front, but a lemma generated *during* the search
    /// can internalise a fresh such term afterwards – an MBQI instantiation, or
    /// an array read-over-write lemma whose `ite` is Int-sorted.  Each round
    /// here supplies the missing definitions and re-solves; when no definition
    /// can be supplied (a symbolic divisor) the verdict degrades to `Unknown`
    /// rather than trusting an atom the SAT core treated as a free Boolean.
    ///
    /// # Repeating a check on an unchanged goal costs nothing
    ///
    /// One `check` is one MBQI search, and it leaves no trace of itself behind:
    /// the candidate pool, dedup filter, blind-instantiation guard and round
    /// budget are snapshotted on entry and restored on exit – see
    /// [`MBQIIntegration::restore_search_state`] for the field-by-field split
    /// between goal state and search state.
    ///
    /// Above that, a repeated query on a goal the caller has not touched is
    /// answered from the previous verdict rather than run again.  Re-running is
    /// not idempotent – the SAT solver keeps what it learned, so the second
    /// search ends on a different model, and a model-based instantiator handed a
    /// different model emits lemmas over ground terms that did not exist before
    /// – and those clauses can never be retracted, because the assertion stack
    /// never moved (task #28).  The cache is dropped by
    /// `Solver::invalidate_results`, the same hook that drops the model and
    /// unsat core beside it, and is additionally gated on a structural
    /// fingerprint of the goal; the `solver::verdict_cache` module carries the
    /// full argument for why it cannot go stale.  Everything the caller is
    /// entitled to keep across
    /// checks is kept: the asserted and lemma clauses, the Tseitin memo, the
    /// registered quantifiers, and any candidate registered outside a check.
    /// Audit accessors for the in-process false-sat circuit audit
    /// (`check_bv::nlz_audit`; see docs/handovers/2026-09-09-bv-false-sat.md).
    #[cfg(test)]
    pub(crate) fn trail_lit_value_audit(&self, lit: nixie_sat::Lit) -> nixie_sat::LBool {
        use nixie_sat::LBool;
        let v = self.sat.model_value(lit.var());
        if lit.is_neg() {
            match v {
                LBool::True => LBool::False,
                LBool::False => LBool::True,
                LBool::Undef => LBool::Undef,
            }
        } else {
            v
        }
    }

    #[cfg(test)]
    pub(crate) fn bv_debug_terms_for_audit(
        &self,
    ) -> impl Iterator<Item = (TermId, u32, &[nixie_sat::Var])> + '_ {
        self.bv.debug_bv_terms()
    }

    #[cfg(test)]
    pub(crate) fn bv_debug_bits_for_audit(&self, term: TermId) -> Option<&[nixie_sat::Var]> {
        self.bv.debug_bits(term)
    }

    /// Check satisfiability of the asserted goal set.
    pub fn check(&mut self, manager: &mut TermManager) -> SolverResult {
        self.user_state.closed = true;
        if manager.sorts.has_sequences()
            && let Some(result) = self.check_sequences(manager)
        {
            return result;
        }
        // Env-gated term sidecar for the CNF dump: NIXIE_DUMP_TERMS=<path>
        // writes term -> bits/atom-var mappings (see the NIXIE_DUMP_CNF
        // hook in nixie-sat; docs/handovers/2026-09-09-bv-false-sat.md).
        #[cfg(feature = "std")]
        if let Ok(path) = crate::env::get("NIXIE_DUMP_TERMS") {
            use std::fmt::Write as _;
            let mut out = String::new();
            for (term, width, bits) in self.bv.debug_bv_terms() {
                let _ = write!(out, "bv {term:?} w={width} bits=");
                for b in bits {
                    let _ = write!(out, "{},", b.index());
                }
                if let Some(t) = manager.get(term) {
                    let kind = match &t.kind {
                        nixie_core::ast::TermKind::Var(nm) => format!("var:{nm:?}"),
                        nixie_core::ast::TermKind::BitVecConst { .. } => "const".into(),
                        nixie_core::ast::TermKind::Ite(c, a, b) => format!("ite {c:?} {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvAdd(a, b) => format!("bvadd {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvSub(a, b) => format!("bvsub {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvAnd(a, b) => format!("bvand {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvOr(a, b) => format!("bvor {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvXor(a, b) => format!("bvxor {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvNot(a) => format!("bvnot {a:?}"),
                        nixie_core::ast::TermKind::BvShl(a, b) => format!("bvshl {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvLshr(a, b) => format!("bvlshr {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvConcat(a, b) => format!("concat {a:?} {b:?}"),
                        nixie_core::ast::TermKind::BvExtract { arg, high, low } => {
                            format!("extract {arg:?} {high} {low}")
                        }
                        nixie_core::ast::TermKind::Eq(a, b) => format!("eq {a:?} {b:?}"),
                        _ => "other".into(),
                    };
                    let _ = write!(out, " # {kind}");
                }
                let _ = writeln!(out);
            }
            for (term, var) in self.bv.debug_bool_nodes() {
                let _ = writeln!(out, "bool {term:?} var={}", var.index());
            }
            for (term, var) in self.term_to_var.iter() {
                let _ = writeln!(out, "t2v {term:?} var={}", var.index());
            }
            let _ = std::fs::write(&path, out);
            tracing::debug!("c [dump-terms] sidecar -> {path}");
            // Free-bit scan: which blasted bit vars appear in NO clause?
            // (Names the under-constrained circuits directly.)
            let mut occurrences = vec![0u32; self.sat.num_vars() + 2];
            let mut bump = |lits: &[nixie_sat::Lit]| {
                for l in lits {
                    let idx = l.var().index();
                    if idx + 1 < occurrences.len() {
                        occurrences[idx + 1] += 1;
                    }
                }
            };
            for cid in self.sat.debug_clause_ids() {
                if let Some(view) = self.sat.debug_clause_lits(cid) {
                    bump(view);
                }
            }
            let mut free_terms = 0usize;
            for (term, width, bits) in self.bv.debug_bv_terms() {
                let free: Vec<usize> = bits
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| occurrences.get(b.index() + 1).is_none_or(|&c| c == 0))
                    .map(|(i, _)| i)
                    .collect();
                if !free.is_empty() {
                    let kind = manager
                        .get(term)
                        .map(|t| format!("{:?}", t.kind))
                        .unwrap_or_default();
                    tracing::debug!(
                        "c [free-bits] {term:?} w={width} free={:?} kind={}",
                        &free[..free.len().min(8)],
                        kind
                    );
                    free_terms += 1;
                }
            }
            tracing::debug!("c [free-bits] total terms with free bits: {free_terms}");
        }
        let fingerprint = self.goal_fingerprint();
        if let Some(cached) = self.cached_verdict(&fingerprint) {
            // A cached solve spends no search work, but its publication is a
            // new query and must not inherit an expired certificate budget.
            self.completion_work =
                Arc::new(array_completion_certify::CompletionWork::cached_query());
            self.check_deadline = (self.config.timeout_ms > 0)
                .then(|| {
                    nixie_time::Instant::now()
                        .checked_add(core::time::Duration::from_millis(self.config.timeout_ms))
                })
                .flatten();
            return cached;
        }

        self.model_euf_snapshot = None;
        self.mbqi.publication_candidate = None;
        self.completion_work = Arc::default();
        self.certified_array_model = None;
        self.replaced_candidate = None;
        self.candidate_certified_as_printed = false;
        self.begin_check_budget();
        self.certification_failure = None;
        #[cfg(feature = "std")]
        {
            self.user_state.cp_proof = None;
        }
        self.user_state.recording =
            self.config.proof || self.config.certification_mode == CertificationMode::Certified;
        // Seed only after all assertions have contributed their actual ground
        // inhabitants, and before the search-state checkpoint. Early seeding
        // needlessly enlarges constructor-table universes; late seeding would
        // be rolled back and minted anew on every repeated query.
        self.seed_quantifier_domains(manager);
        let mbqi_checkpoint = self.mbqi.search_checkpoint();
        let mut raw_result = self.check_with_arith_refinement(manager);
        if raw_result == SolverResult::Sat {
            self.recover_ground_model_definitions(manager);
        }
        if raw_result != SolverResult::Unsat {
            let original_candidate = (raw_result == SolverResult::Sat)
                .then(|| self.model.clone())
                .flatten();
            if self.certify_sat_by_array_completion(manager) {
                self.replaced_candidate = original_candidate
                    .map(|model| array_completion_certify::ReplacedCandidate { model });
                raw_result = SolverResult::Sat;
            }
        }
        if raw_result == SolverResult::Sat
            && (!self.functional_collision_lemmas(manager, false).is_empty()
                || !self.unpinned_function_model_is_consistent(manager))
        {
            raw_result = SolverResult::Unknown;
            self.model = None;
            self.unsat_core = None;
            self.certification_failure = Some("unverified function interpretation".into());
        }
        if self.user_state.active() {
            if raw_result == SolverResult::Sat && !self.validate_user_model(manager) {
                raw_result = SolverResult::Unknown;
            }
            if self.config.certification_mode == CertificationMode::Certified || self.config.proof {
                raw_result = self.certify_cp_result(raw_result, manager);
            }
            // CP exports have their own checked artifact; the generic proof
            // object does not encode client declarations.
            self.proof = None;
            if raw_result == SolverResult::Unknown {
                self.model = None;
                self.unsat_core = None;
            }
        }
        self.mbqi.restore_search_state(&mbqi_checkpoint);
        let result = self.certify_result(raw_result, manager);
        self.remember_verdict(result);
        result
    }

    /// The body of [`Self::check`], minus the caching and the MBQI search-state
    /// restore that wrap it.  Split out so both cover every exit, including the
    /// honesty gates' early returns.
    fn check_with_arith_refinement(&mut self, manager: &mut TermManager) -> SolverResult {
        /// Refinement rounds allowed before conceding.  Each round strictly
        /// grows `arith_defined_terms`, and the loop exits as soon as it stops
        /// growing, so this is only a guard against pathological growth.
        const MAX_ARITH_DEFINITION_ROUNDS: usize = 4;

        self.debug_check_invariants("check: entry");
        let mut result = self.check_core(manager);
        for _ in 0..MAX_ARITH_DEFINITION_ROUNDS {
            // Nothing left to refine.  `break` rather than `return`: the gates
            // below are the single exit for a `Sat` verdict, and returning here
            // would skip them.
            if result != SolverResult::Sat || !self.arith_defs_incomplete(manager) {
                break;
            }
            let defined_before = self.arith_defined_terms.len();
            self.instantiate_arith_axioms(manager);
            if self.arith_defined_terms.len() == defined_before {
                // Nothing new could be defined: the offending term has no linear
                // axiomatisation (a symbolic divisor).  Fall through to the gate.
                break;
            }
            result = self.check_core(manager);
        }
        // Honesty gate (soundness): the Tseitin encoder can refuse a sub-term
        // *during* the search as well.  MBQI instantiation results and
        // E-matching lemmas are encoded mid-loop, never pass the assert-time
        // depth pre-check, and `encode_depth`'s own cap then fires *after*
        // `check_core` consulted `encode_depth_exceeded` at its top.  A
        // truncated encoding only ever drops clauses, so an `Unsat` stays
        // sound, but a `Sat` may rest on constraints the truncation lost and
        // must degrade to `Unknown`.
        if result == SolverResult::Sat && self.encode_depth_exceeded {
            if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                tracing::debug!("[qround] Sat downgraded: encode depth exceeded");
            }
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        // All exit paths must account for any unguarded quantifier left by a
        // capped or declined rewrite, including early ground/model routes.
        if result == SolverResult::Sat
            && self.unowned_quantifier_seen
            && !self.certify_quantified_sat(manager)
        {
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): see `set_terms_unconstrained`. Until the
        // set theory is wired into Nelson-Oppen, a `Sat` over set atoms is not
        // a model of anything.
        if result == SolverResult::Sat && self.set_terms_unconstrained {
            if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                tracing::debug!("[qround] Sat downgraded: set terms unconstrained");
            }
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): see `ff_terms_unconstrained`. An FF term
        // that reached the CDCL(T) layer has no engine behind it.
        if result == SolverResult::Sat && self.ff_terms_unconstrained && !self.ff_dispatch_answered
        {
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        // `nl_dispatch_answered`: the nonlinear dispatcher encoded the
        // very terms this gate is about (symbolic-divisor division has a
        // guarded defining clause there; products are native), under its
        // own trust rules – the linear path's "undefined term = free
        // Boolean" hazard does not apply to its verdicts.
        if result == SolverResult::Sat
            && self.arith_defs_incomplete(manager)
            && !self.nl_dispatch_answered
        {
            if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                tracing::debug!("[qround] Sat downgraded: arith defs incomplete");
            }
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        // Honesty gate (soundness): a linear constraint was parsed with a
        // too-big `IntConst` abstracted to a free tableau column.  The
        // abstraction is exact for refutations (a conflict over the column
        // holds for every value, in particular the constant's true value),
        // so the `Unsat` verdicts that reach here are sound – but a `Sat`
        // is only a model of the *abstracted* system, whose column value is
        // some `Rational64` rather than the constant itself.  Accept it
        // exclusively through an independently verified concrete model (the
        // `model_certify` evaluator is `BigInt`-exact); keep the honest
        // `Unknown` otherwise (the Verus `uHi` pins are why this matters:
        // without the abstraction the whole goal used to be `unknown`, and
        // without this gate the abstraction would print unverified models).
        if result == SolverResult::Sat
            && self.arith_abstracted_big_const
            && !self.certify_quantified_sat(manager)
            // The MBQI certifier is FRAGMENT-LIMITED: a mixed Int/Real
            // goal is declined by both its engines without ever being
            // evaluated (the real engine refuses integer-sorted symbols,
            // the integer engine reals) – a DECLINE, not a refutation.
            // The value-only exact certificate
            // ([`Self::model_certifies_assertions`], the pure-BV
            // dispatch's Sat contract) evaluates the ORIGINAL assertions
            // under the model with the true big constants and fails
            // closed on anything it cannot decide: a pass is a positive
            // verification, which is exactly what this gate exists to
            // demand of the big-const abstraction (item 96's J5-(a)
            // class – measured: the armed search's candidates on the
            // ray members carry z3-valid models the fragment decline was
            // discarding).
            && !self.model_certifies_assertions(manager)
        {
            // A REFUTED candidate (some assertion concretely FALSE under
            // the published model – the dive-leaf divergence class, item
            // 89's map) is blocked-and-retried like any other refuted
            // model: the block excludes only this assignment's projection,
            // and the next candidate may carry the good model.  A DECLINE
            // (`Undecided`) is never blocked – excluding an undecided
            // region can discard the good model.  Bounded like the BV
            // pending rounds; budget out ⇒ the honest `Unknown` this gate
            // always owned.
            const MAX_J5_BLOCK_ROUNDS: u32 = 8;
            let mut certified = false;
            for _ in 0..MAX_J5_BLOCK_ROUNDS {
                match self.model_certificate_status(manager) {
                    crate::solver::model_eval::CertStatus::Pass => {
                        certified = true;
                        break;
                    }
                    crate::solver::model_eval::CertStatus::Refuted => {
                        if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                            tracing::debug!("[qround] J5 refuted candidate: blocking + re-solve");
                        }
                        if !self.block_refuted_model_and_rebase() {
                            break; // the block budget or projection failed
                        }
                        result = self.check_core(manager);
                        if result != SolverResult::Sat {
                            break; // the blocks closed the space or budgeted out
                        }
                    }
                    crate::solver::model_eval::CertStatus::Undecided => break,
                }
            }
            if !certified {
                if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                    tracing::debug!(
                        "[qround] Sat downgraded: arith big-const abstraction uncertified"
                    );
                }
                self.model = None;
                self.unsat_core = None;
                return SolverResult::Unknown;
            }
        }
        // Honesty gate (soundness): the datatype axiom budget ran out, so the
        // formula was solved against a strict subset of the datatype theory.
        // `Unsat` from a subset of the axioms is still `Unsat`; a `Sat` is a
        // guess and is reported as `Unknown`.
        if result == SolverResult::Sat && self.dt_axioms_incomplete {
            if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                tracing::debug!("[qround] Sat downgraded: dt axioms incomplete");
            }
            self.model = None;
            self.unsat_core = None;
            return SolverResult::Unknown;
        }
        self.debug_check_invariants("check: exit");
        result
    }

    /// Negate every decision literal on the current trail into a blocking
    /// clause, so the CDCL search never revisits this exact decision
    /// assignment.  Returns `false` if there is nothing to block (level 0 or no
    /// true decisions).  Used when an incomplete theory accepts a trail that
    /// concrete evaluation refutes: rather than give up with `Unknown`, block
    /// the spurious model and keep searching (bounded by `model_block_rounds`).
    /// Internalize `(= x y)` atoms for pairs whose tentative arrangement
    /// merge the theory refuted during the last search
    /// ([`TheoryManager::take_arrangement_splits`]), so the next search can
    /// *decide* those arrangements instead of accepting one that was never
    /// jointly checked.  The refutation rests on search-branch facts, so no
    /// clause may be asserted – only the branching dimension is added
    /// (`mk_eq` + `encode_depth`, the same internalization
    /// `pre_encode_care_graph_atoms` performs up front).  Returns `true`
    /// when at least one new atom was created and the caller should re-solve.
    /// Colliding argument pairs of the live injective-map `distinct`
    /// encodings, read off the candidate model: two arguments of one
    /// encoding the model assigns the *same* value.
    ///
    /// This is the encoding's post-model honesty gate.  The certificate
    /// gate cannot do this job – it deliberately evaluates `Distinct` as
    /// undetermined (its arithmetic-model rationale), and the e-graph
    /// guarantees nothing about *tableau* co-locations – so the spec
    /// registry (`injective_distinct_specs`) is checked directly against
    /// the values the model would print.  Value terms are hash-consed
    /// constants, so `TermId` equality *is* value equality here.
    ///
    /// Empty whenever no injective encoding is live (the common case: one
    /// iteration over an empty registry).
    fn injective_distinct_collisions(&self, manager: &TermManager) -> Vec<(TermId, TermId)> {
        let true_id = manager.mk_true();
        let Some(model) = self.model.as_ref() else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (result_term, args) in &self.injective_distinct_specs {
            // Only a model in which this `distinct` term is TRUE demands
            // pairwise-distinct arguments.  A false `distinct` colliding is
            // exactly its meaning – not a dishonesty.
            if model.get(*result_term) != Some(true_id) {
                continue;
            }
            // Chain-shaped, not star-shaped: group the arguments by their
            // (colliding) value, then emit *consecutive* pairs in canonical
            // TermId order.  A strict trichotomy row composes by
            // transitivity, so k−1 chain clauses distinctify a k-member
            // collision group; a star (or clique) of C(k,2)-shaped pairs is
            // redundant work that measurably derails the re-descent.
            let mut by_value: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
            for &arg in args {
                let Some(&value) = model.assignments().get(&arg) else {
                    // No printed value: the model builder's distinct-default
                    // for unconstrained UF arguments covers it.
                    continue;
                };
                by_value.entry(value).or_default().push(arg);
            }
            for mut group in by_value.into_values() {
                if group.len() < 2 {
                    continue;
                }
                group.sort_unstable_by_key(|t| t.raw());
                for w in group.windows(2) {
                    out.push((w[0], w[1]));
                }
            }
        }
        out
    }

    /// The honesty half of the gate: with the round budget exhausted, a
    /// colliding candidate is downgraded to `Unknown` – never printed as
    /// `Sat` (measured: a cap-exhausted n = 60 run answered `sat` with a
    /// colliding model before this gate existed).
    fn downgrade_if_injective_model_dishonest(&mut self, manager: &TermManager) -> bool {
        if self.injective_distinct_collisions(manager).is_empty() {
            return false;
        }
        self.model = None;
        self.unsat_core = None;
        self.certification_failure =
            Some("injective-distinct model collision: separation rounds exhausted".into());
        true
    }

    /// The soft co-located split round (see the call site in `check_core`).
    ///
    /// For each *new* pair, emit one trichotomy clause
    /// `(= x y) ∨ x < y ∨ x > y` via [`Self::add_arith_trichotomy_clause`]
    /// (which also internalizes the equality atom and phases the strict
    /// literals along the acyclic term-order orientation, so the emerging
    /// arrangement is a consistent tournament rather than a pile of cycles
    /// the arithmetic solver must reject one conflict at a time).
    ///
    /// Returns `true` when at least one clause was added – the caller then
    /// resumes the search from the live trail.  `false` (nothing new, or the
    /// round cap) leaves the candidate to the honesty gates downstream,
    /// which answer `Unknown` rather than print a dishonest model.
    fn refine_colocated_splits(
        &mut self,
        manager: &mut TermManager,
        pairs: Vec<(TermId, TermId)>,
    ) -> bool {
        let pairs_len = pairs.len();
        /// Round cap.  Each round adds at least one new clause
        /// (deduplicated), so the loop is monotone and terminates on the
        /// clause count alone; this cap bounds the *rebuild + re-descent*
        /// cost of pathological churn.  At 256 pairs per search (see
        /// `nelson_oppen_combine`) that covers ~65k pairs – n = 200 free
        /// arguments converge, far larger arities fall through to the
        /// honesty gates, which answer `Unknown` rather than print a
        /// dishonest model.
        const MAX_COLOCATED_ROUNDS: u32 = 256;
        if self.colocated_rounds >= MAX_COLOCATED_ROUNDS {
            return false;
        }
        let mut added = false;
        for (a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.colocated_split_done.insert(pair) {
                continue;
            }
            // The clause is emitted into the *current* SAT scope, so a later
            // `pop` retracts it; journal the dedup key so the same pop
            // re-arms the pair (same discipline as
            // `NumericEqSplitPairAdded`).
            self.trail
                .push(crate::solver::trail::TrailOp::ColocatedSplitPairAdded { pair });
            self.add_arith_trichotomy_clause(pair.0, pair.1, manager);
            // Orient the fresh clause's strict literals along the pair's
            // canonical order, so the chain of proposals is born acyclic.
            // `add_arith_trichotomy_clause`'s own orientation hint is gated
            // to array-bearing problems (its originating family); without an
            // orientation here, a pure-LIA chain arrives as a random
            // tournament and the arithmetic solver pays one conflict per
            // cycle to sort it out.  Phase hints only – both literals stay
            // in the valid clause, every branch reachable.
            let lt_term = manager.mk_lt(pair.0, pair.1);
            let gt_term = manager.mk_gt(pair.0, pair.1);
            if let Some(&lt_var) = self.term_to_var.get(&lt_term)
                && let Some(&gt_var) = self.term_to_var.get(&gt_term)
            {
                self.sat.set_deterministic_phase(lt_var, true);
                self.sat.set_deterministic_phase(gt_var, false);
            }
            added = true;
        }
        if added {
            self.colocated_rounds += 1;
        }
        let _ = pairs_len;
        added
    }

    fn refine_arrangement_splits(
        &mut self,
        manager: &mut TermManager,
        pairs: Vec<(TermId, TermId)>,
    ) -> bool {
        /// Round cap: each round internalizes at least one *new* atom
        /// (deduplicated via `care_split_pairs`), so the loop is monotone;
        /// the cap bounds pathological churn.
        const MAX_ARRANGEMENT_ROUNDS: u32 = 64;
        if self.arrangement_rounds >= MAX_ARRANGEMENT_ROUNDS {
            return false;
        }
        let mut added = false;
        for (a, b) in pairs {
            let pair = if a < b { (a, b) } else { (b, a) };
            if !self.care_split_pairs.insert(pair) {
                continue;
            }
            let eq_term = manager.mk_eq(pair.0, pair.1);
            let eq_lit = self.encode(eq_term, manager);
            // cvc5 parity: prefer trying the merge first – a true polarity
            // feeds the merge to EUF, where either congruence fires usefully
            // or the diseq side of the pair's context refutes it.
            self.sat.set_preferred_phase(eq_lit.var(), true);
            self.trail.push(TrailOp::CareSplitAdded {
                a: pair.0,
                b: pair.1,
            });
            added = true;
        }
        if added {
            self.arrangement_rounds += 1;
        }
        added
    }

    /// Return the incremental theory solvers to their base scope, keeping every
    /// fact the next search round is entitled to and dropping every fact that
    /// belonged to a search *branch*.
    ///
    /// # The leak this closes
    ///
    /// [`TheoryManager`] opens exactly one theory scope per SAT decision level
    /// (`push_theory_scope`) and unwinds them from its own `level_stack` on
    /// backtrack.  A CDCL(T) search that ends `Sat` **never backtracks**, so it
    /// returns with the EUF / arithmetic / bit-vector solvers several scopes
    /// deep, holding every assertion the winning branch made.  A fresh manager –
    /// built for the next MBQI round, or for the next `check` – starts with
    /// `level_stack == vec![0]`, and from that instant those scopes are
    /// *unreachable*: `on_backtrack(l)` pops only while `level_stack.len() > l +
    /// 1`, which is already false.  The branch's facts are committed for the
    /// lifetime of the `Solver`.
    ///
    /// That is a soundness hazard, not merely a leak.  The MBQI round that
    /// follows exists precisely to *retract* the branch the previous round chose:
    /// it adds an instantiation lemma such as `f(1) = 100 ⇒ x ≠ 1`, whose unit
    /// form drops the SAT trail to the root.  The next round then asserts `x ≠ 1`
    /// into a tableau that still contains the leaked `x = 1`, the arithmetic
    /// solver refutes it at decision level 0, and `solve_with_theory` answers
    /// `Unsat` on a satisfiable goal – before conflict analysis runs, so no
    /// honesty net is even consulted.
    ///
    /// # What the next round is entitled to
    ///
    /// Exactly the facts implied by the **root-level** SAT trail: the original
    /// ground assertions, plus every quantifier instance / e-matching lemma MBQI
    /// chose to keep.  The kept lemmas are universally justified instantiations,
    /// so they are sound at the base scope – and they are not stored in the
    /// theory solvers at all.  They live in the SAT clause database, where
    /// [`Self::encode`] put them and `nixie_sat::Solver::add_clause` committed
    /// their unit consequences at the root.  What must *not* survive is the
    /// third category: assertions that were merely a search-branch decision.
    ///
    /// # Why reset-and-replay rather than popping the leaked scopes
    ///
    /// Popping down to the base scope looks more surgical, and it was tried: it
    /// makes the MBQI loop diverge on `tests/mbqi_sat_certification.rs`.  The
    /// reason is that popping addresses only half of the desynchronisation.  The
    /// SAT trail and the theory scope stack must be re-aligned *together*, and
    /// the SAT side is already at the root (`add_clause` calls
    /// `backtrack_to_root` for a unit lemma without notifying the theory layer).
    /// Unwinding the theory scopes alone leaves the next round replaying the
    /// whole trail – decisions included – into what it believes is the base
    /// scope, which commits the *new* branch's facts permanently instead of the
    /// old one's: the same defect, one round later, and now unrecoverable.
    ///
    /// Dropping the trail to the root and re-deriving the theory state from it is
    /// the alignment that actually holds.  `solve_with_theory` restarts with
    /// `theory_processed == 0` and replays the entire trail through
    /// `TheoryManager::on_assignment`, so the three solvers are repopulated –
    /// through the ordinary assert path, re-interning terms and re-registering
    /// theory variables as they go – from exactly the constraints that are active
    /// now.  Nothing is re-encoded, so the clause database and the
    /// [`Self::encoded_terms`] memo are untouched and the clause count plateaus
    /// across rounds (`scope_rebase_tests::clause_count_plateaus_across_rounds`).
    ///
    /// This is the same reset-and-replay strategy the array-axiom refinement
    /// rounds and [`TheoryManager::resync_theory_state`] already rely on; the
    /// solvers support only level-scoped `pop`, never point removal of a single
    /// mid-scope assertion, so it is also the only available way to retract a
    /// fact that a leaked scope has put out of reach.
    ///
    /// # The one seam for theory-state teardown
    ///
    /// Four sites need the theory solvers returned to a state that reflects only
    /// what is currently asserted, and all four call this function: `check`'s
    /// entry, the array-axiom refinement boundary, the MBQI round boundary, and
    /// [`Self::pop`].  They are deliberately *not* allowed to hand-roll the set
    /// – see the comment in `pop`, where an open-coded copy of it drifted (it
    /// omitted `bv.reset()`).  [`Self::reset`] is the one exception: it performs
    /// a strictly larger teardown that also drops the quantifier engines, the
    /// term/variable tables and every side cache, so it does not reduce to this.
    ///
    /// # Invariant: theory-variable registrations are re-derived, never carried
    ///
    /// The encoder registers theory variables directly into these long-lived
    /// solvers as it internalises a term – `Solver::register_arith_atom` calls
    /// `ArithSolver::intern`, the `Var` arm of `encode_depth` calls it and
    /// `BvSolver::new_bv`.  Those registrations are wiped by the resets here, so
    /// the invariant this function relies on is:
    ///
    /// > every theory-variable registration a later round needs is re-performed
    /// > by the trail replay, not inherited from before the rebase.
    ///
    /// It holds because the theory solvers are told about a term only through
    /// an assertion, and every assertion path re-registers what it mentions:
    /// `ArithSolver::assert_{eq,le,ge,lt,gt}` call `intern` on each term of the
    /// linear expression they are given, `TheoryManager::process_constraint`
    /// re-interns EUF nodes through `intern_term_for_congruence` (plus
    /// `intern_arith_shared_terms` for the arithmetic operands), and
    /// `bit_blast_bv_pair` re-blasts both operands – falling back to
    /// `BvSolver::new_bv` for a leaf – before every BV check.  The replay runs
    /// `on_assignment` over the *whole* trail, so each of those paths is taken
    /// again for every atom that is still asserted.
    ///
    /// The encoder-side memos (`Solver::arith_terms`, `Solver::bv_terms`,
    /// `Solver::tracked_compound_terms`) are *not* cleared, and deliberately so:
    /// they gate assert-time work – journalling a `TrailOp`, walking a compound
    /// term – and not the theory-solver registration, which the replay owns.
    /// Clearing them would re-journal trail operations for assertions that are
    /// already on the trail.  The consequence to be aware of is the converse: a
    /// term in `arith_terms` that appears in *no* asserted constraint (so the
    /// replay never re-interns it) loses its `ArithSolver` variable and hence
    /// its model value.  That is a model-completeness matter, not a soundness
    /// one – such a term is unconstrained by construction, so any value
    /// satisfies it, `Model` completion supplies one, and the candidate model is
    /// still put through `Solver::model_refutes_assertions` before any `Sat`.
    fn rebase_theory_state(&mut self) {
        // Root-level facts stay on the trail; only the decisions go.
        self.sat.backtrack_to_root();
        self.euf.reset();
        self.arith.reset();
        // The bit-vector solver additionally accumulates unit facts at its own
        // base level (`assert_const` pinning `x = 5`), which are not wired into
        // `Solver::push` / `pop` at all and would otherwise outlive both the
        // check and a user `pop` – a stale `x = 5` refuting a later `(= x 6)`.
        //
        // A *unified* BV generation is the exception (Option A stage 1 of the
        // BV-circuit unification campaign, `bv_unified`): its tables name
        // vars of this SAT core, whose base-scope circuit clauses are
        // permanent, so the memo stays truthful across rebases and only the
        // embedded path's per-probe state is dropped.  Wiping here would
        // orphan every linked atom into the pending-unlinked honesty gate
        // and re-duplicate their circuits on the next link pass.
        self.reset_bv_theory_for_round();
        self.diff.reset();
        // The tableau these explanations were read out of is gone, and so are
        // the equalities they justified; keeping them would let a later conflict
        // cite literals belonging to a retracted scope.  This also returns the
        // absolute scope-depth counter to zero, matching the solvers.
        self.derived_reasons.clear();
    }

    /// Reset the BV theory solver for a search-round boundary (the rebase
    /// sites and the refinement rounds in `check_core`).
    ///
    /// A *unified* BV generation keeps its tables across rounds: they name
    /// main-core vars whose base-scope circuits are permanent, so the memo
    /// stays truthful and the round's re-drive must not orphan it.  A lazy
    /// generation takes the historical full reset (`assert_const` unit
    /// residue and per-probe learned clauses are real hazards there).
    fn reset_bv_theory_for_round(&mut self) {
        if self.bv_unified {
            self.bv.reset_embedded_state();
        } else {
            self.bv.reset();
        }
    }
    fn intern_compound_uf_args_into_arith(&mut self, manager: &TermManager) {
        /// Bound on the number of fresh interface terms per call: the pass
        /// is O(apps × parse) and a pathological lemma set should not
        /// dominate the round.
        const MAX_NEW_INTERFACE_TERMS: usize = 256;

        // Re-run only when the encoded vocabulary grew since the last
        // repair.  A forced re-check of an unchanged goal re-runs the whole
        // search with exactly the same terms; re-walking (and re-parsing
        // every compound argument) on each redo is pure overhead.
        let vocab_size = self.var_to_term.len() + self.var_to_constraint.len();
        if vocab_size == self.last_iface_repair_vocab {
            return;
        }
        self.last_iface_repair_vocab = vocab_size;

        // Candidates come from the encoded vocabulary – the terms reachable
        // from the SAT-variable table and the encoded atom constraints – the
        // same terms the theory manager's eager EUF intern registers as
        // application arguments – so this pass can run *before* the
        // `TheoryManager` constructor takes the theory borrows.
        let mut candidates: Vec<TermId> = Vec::new();
        let mut roots: Vec<TermId> = Vec::new();
        for &term in &self.var_to_term {
            roots.push(term);
        }
        for constraint in self.var_to_constraint.values() {
            let (l, r) = match constraint {
                Constraint::Eq(l, r)
                | Constraint::Lt(l, r)
                | Constraint::Le(l, r)
                | Constraint::Gt(l, r)
                | Constraint::Ge(l, r)
                | Constraint::Diseq(l, r) => (*l, *r),
                _ => continue,
            };
            roots.push(l);
            roots.push(r);
        }
        collect_apply_args(&roots, manager, &mut candidates);
        candidates.sort_unstable();
        candidates.dedup();
        let already: FxHashSet<TermId> = self.arith.interface_terms().iter().copied().collect();
        let mut fresh = 0usize;
        for arg in candidates {
            if fresh >= MAX_NEW_INTERFACE_TERMS {
                break;
            }
            // Leaves need no definition (a plain variable is interned on
            // first use; a constant is pinned by the existing machinery).
            let Some(node) = manager.get(arg) else {
                continue;
            };
            if matches!(
                node.kind,
                TermKind::Var(_) | TermKind::IntConst(_) | TermKind::RealConst(_)
            ) {
                continue;
            }
            // Only arithmetic-sorted arguments live in the linear solver.
            if node.sort != manager.sorts.int_sort && node.sort != manager.sorts.real_sort {
                continue;
            }
            if already.contains(&arg) {
                continue;
            }
            // Parse the argument's linear structure: arg = Σ cᵢ·tᵢ + k.
            // The `overflow` flag is the parser's exact-arithmetic bail (a
            // coefficient outside the rational range): such an argument is
            // not linearly definable here, so skip it.
            let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            let mut constant = num_rational::BigRational::zero();
            let mut overflow = false;
            if self
                .extract_linear_terms(
                    arg,
                    Rational64::one(),
                    &mut terms,
                    &mut constant,
                    manager,
                    &mut overflow,
                )
                .is_none()
                || overflow
            {
                continue;
            }
            // The definitional row's RHS must fit the tableau's bound type;
            // an exact-but-wide constant has no row to write.
            // `i64::MIN` numerators are excluded: the value fits, but its
            // negation (which row normalization performs) does not.
            let narrow = |c: &num_rational::BigRational| -> Option<Rational64> {
                let n = num_traits::ToPrimitive::to_i64(c.numer())?;
                let d = num_traits::ToPrimitive::to_i64(c.denom())?;
                if n == i64::MIN {
                    return None;
                }
                Some(Rational64::new(n, d))
            };
            let Some(constant) = narrow(&constant) else {
                continue;
            };
            if terms.is_empty() {
                // A pure constant (the parse collapsed it): nothing to
                // relate to other interface terms.
                continue;
            }
            // Definitional row: arg − Σ cᵢ·tᵢ = k.  The reason term is the
            // argument itself; it names no SAT atom, and the empty
            // `DerivedReasons` entry below keeps any certificate citing the
            // row contribution-free (same convention as the const pins).
            let mut row: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            row.push((arg, Rational64::one()));
            for (t, c) in terms {
                row.push((t, -c));
            }
            self.arith.assert_eq(&row, constant, arg);
            self.derived_reasons.record(arg, Vec::new());
            fresh += 1;
        }
    }

    /// Get a SAT variable for a term, then check satisfiability
    /// Debug aid for the qlock deep-conflict investigation. When the env var
    /// `NIXIE_TRACE_DECISIONS` is set, emit one line per SAT variable mapping it
    /// to the coarse kind of its term: `nixie-varlegend <var> <kind>`. Join on
    /// `<var>` with the `nixie-dec ... <var> ...` lines the SAT engine emits per
    /// decision (see `nixie_sat::Solver::trace_decision`) to see whether the
    /// search is branching on inequality atoms (`ineq`) or only on boolean
    /// structure (`bool`). No-op otherwise.
    #[cfg(feature = "std")]
    fn dump_var_legend_if_tracing(&self, manager: &TermManager) {
        if !crate::env::get("NIXIE_TRACE_DECISIONS")
            .is_ok_and(|v| !v.is_empty() && v != "0" && !v.eq_ignore_ascii_case("false"))
        {
            return;
        }
        for (var_idx, &term) in self.var_to_term.iter().enumerate() {
            let tag = manager
                .get(term)
                .map(|t| Self::term_kind_tag(&t.kind))
                .unwrap_or("none");
            tracing::debug!("nixie-varlegend\t{var_idx}\t{tag}");
        }
    }

    #[cfg(not(feature = "std"))]
    fn dump_var_legend_if_tracing(&self, _manager: &TermManager) {}

    /// Coarse term-kind bucket for the decision legend. The split that matters
    /// for the qlock/QF_IDL case is `ineq` (the DL conflict-relevant atoms)
    /// versus everything else.
    #[cfg(feature = "std")]
    fn term_kind_tag(kind: &TermKind) -> &'static str {
        match kind {
            TermKind::Lt(_, _) | TermKind::Le(_, _) | TermKind::Gt(_, _) | TermKind::Ge(_, _) => {
                "ineq"
            }
            TermKind::Eq(_, _) | TermKind::Distinct(_) => "eq",
            TermKind::True
            | TermKind::False
            | TermKind::Var(_)
            | TermKind::Not(_)
            | TermKind::And(_)
            | TermKind::Or(_)
            | TermKind::Xor(_, _)
            | TermKind::Implies(_, _)
            | TermKind::Ite(_, _, _) => "bool",
            TermKind::IntConst(_)
            | TermKind::RealConst(_)
            | TermKind::Neg(_)
            | TermKind::Add(_)
            | TermKind::Sub(_, _)
            | TermKind::Mul(_)
            | TermKind::Div(_, _)
            | TermKind::Mod(_, _) => "arith",
            _ => "other",
        }
    }

    /// Whether every assertion is built purely from Bool constants and
    /// Boolean connectives (the fast path's dispatch predicate; see the
    /// fast-path block in [`Self::check_core`]). A conservative structural
    /// walk over the assertions as written – any theory atom, any
    /// non-Bool-sorted sub-term, any quantifier rejects. Evaluated fresh at
    /// every check, so later assertions re-route to the general path.
    fn goal_is_pure_boolean(&self, manager: &TermManager) -> bool {
        !self.has_quantifiers
            && self
                .assertions
                .iter()
                .all(|&a| term_is_pure_boolean(a, manager))
    }

    fn check_core(&mut self, manager: &mut TermManager) -> SolverResult {
        // `check_core` has many early returns, so the flag is set here and
        // cleared by the thin wrapper below rather than at each exit.
        self.solving = true;
        let verdict = self.check_core_solving(manager);
        self.solving = false;
        // Nothing may be left queued across the boundary: every `encode`
        // drains, and the encoder only queues while `solving` is set.
        debug_assert!(self.pending_numeric_eq_splits.is_empty());
        verdict
    }

    fn check_core_solving(&mut self, manager: &mut TermManager) -> SolverResult {
        // Per-check: the flag describes THIS check's verdict only.
        self.nl_dispatch_answered = false;
        self.ff_dispatch_answered = false;
        self.array_axioms_saturated = false;
        self.array_witness_mints = 0;
        self.array_witness_budget_exhausted = false;
        self.fp_fold_pending = false;
        self.fp_fold_verify = false;
        // Per-goal theory-lemma log (certified mode reads it after the
        // search; see `solver/certification.rs`).
        self.derived_reasons.clear_theory_lemmas();
        // Per-search case-split bookkeeping: each CDCL search starts with a
        // fresh dedup set and round counter.  The case-split lemmas are added
        // at the current SAT assertion scope, so they are retracted by `pop`;
        // resetting here (rather than only on full `reset`) keeps the dedup set
        // consistent with the live clauses across a `push`/`check`/`pop` and a
        // later `check`, so a term a popped scope already split is re-split if
        // the live formula still needs it.  See [`int_case_split`].
        self.case_split_terms.clear();
        self.case_split_rounds = 0;
        // Check for trivial unsat (false assertion)
        if self.has_false_assertion {
            self.build_unsat_core_trivial_false();
            return SolverResult::Unsat;
        }

        if self.assertions.is_empty() && !self.user_state.active() {
            self.model = Some(Model::new());
            return SolverResult::Sat;
        }

        // Collect static formula features once for this goal (cached on
        // `self.last_features`, dropped by `invalidate_results` whenever the
        // assertion stack moves).  This is the nixie port of Z3's
        // `ast/static_features` walk; the feature-driven knob decisions below
        // – the difference-logic bound-propagation family gate and the VSIDS
        // branching heuristic – read it instead of the declared logic string,
        // because the logic string is only the coarse half of Z3's router
        // (CFG_LOGIC); the real configuration comes from the formula (CFG_AUTO).
        //
        // Z3's `CFG_AUTO` uses the declared logic to pick the setup *family*
        // and lets features refine the knobs within it, so a DL knob applies
        // when the formula is difference-logic-shaped AND the logic is a DL
        // logic (or is absent – the `setup_unknown(st)` path, classified purely
        // from features).  See `solver::static_features` for the mapping to
        // `smt_setup.cpp`.  The `Copy` predicates are read inside a block so
        // the `&mut` borrow of `self.last_features` ends before
        // `apply_feature_routing` takes `&mut self`.
        // Reuse the feature walk so non-FP goals pay no additional DAG scan.
        // Supported FP goals are decided before legacy pattern checks.
        let has_fp = self
            .last_features
            .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions))
            .has_fp_terms();
        if has_fp && let Some(result) = self.dispatch_fp_hybrid(manager) {
            return result;
        }

        let ufidl_shape = {
            let features = self
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions));
            // VSIDS is a pure branching heuristic – always sound – so it may
            // follow the features (Z3's `setup_QF_UFIDL(st)` shape: difference
            // logic + uninterpreted functions).  The declared logic still gates
            // the family when present (`is_dl_logic`), the `CFG_AUTO` split.
            // (The bound-propagation `is_dl_family` gate stays logic-driven in
            // `TheoryManager::new` – it is soundness-sensitive and nixie's
            // derived-reason variant is only validated on declared-DL input.)
            //
            // The feature signal is collected on the *preprocessed* assertions
            // (after `assert` runs `purify_numeric_uf_args`, `ite`-elim, …), so
            // a numeric constant purified into a fresh `__nixie_numarg_N`
            // variable turns a difference atom `(+ x c) ≤ k` into the
            // 2-variable `(+ x __nixie_numarg) ≤ k`, which `is_diff_atom`
            // correctly rejects.  That obscures the DL shape of real QF_UFIDL
            // inputs (e.g. the mathsat `vhard` family) and would drop VSIDS,
            // regressing them ~10⁴×.  Because VSIDS is sound, the gate falls
            // back to the declared logic as a second signal: a declared
            // `QF_UFIDL`/`UFIDL` (the validated DL+UF family) also gets VSIDS –
            // exactly the pre-feature logic-string route – so no real QF_UFIDL
            // input loses the heuristic to a purification artifact.
            features.has_uf()
                && (features.is_diff_logic()
                    || matches!(self.logic.as_deref(), Some("QF_UFIDL") | Some("UFIDL")))
        };
        self.apply_feature_routing(ufidl_shape);

        // Honesty gate (soundness): if the Tseitin encoder refused a
        // sub-formula because it was pathologically deep, the encoding is
        // incomplete and any model built over it is untrustworthy.
        //
        // This gate is deliberately the *first* thing after the two trivial
        // verdicts above.  `assert` sets the flag by skipping the deep term
        // entirely (see `encode.rs`), and every stage between here and the
        // CDCL(T) loop – the axiom instantiators, the five early-conflict
        // collectors, and the nonlinear/FP/string model attempts – walks those
        // same assertion terms.  Several of those walks recurse natively, so
        // running any of them on a term already known to exceed the encoder's
        // safe depth crashes the process instead of reaching this answer: a
        // flat `(str.++ x1 … x5000)` aborted here via
        // `check_string_constraints` -> `eval_ground_bool`, on a 1 MiB stack,
        // long before the gate was consulted.
        //
        // Cost of the earlier position: one of those collectors could have
        // refuted the assertion set outright, and an `Unsat` derived from a
        // partial encoding is still sound.  That precision is given up
        // knowingly – it only applies to inputs that carry an assertion deeper
        // than `ENCODE_DEPTH_LIMIT`, which the gate was already going to
        // answer `Unknown` for unless a collector happened to refute them
        // first, and "answers `Unknown`" beats "aborts the process".
        if self.encode_depth_exceeded {
            return SolverResult::Unknown;
        }

        // FP constant folding through EUF class pins: guarded *valid* lemmas
        // `(a = lit1) ∧ (b = lit2) → (fp.op(rm,a,b) = fold(lit1,lit2))` (and
        // the predicate / real-conversion forms) for every ground operation
        // whose operands pin.  Closes the unsat direction the pattern checks
        // miss (`x = c ∧ y = fp.add x x ∧ y = c2`), one round per check; see
        // `solver/fp_fold.rs`.  Runs BEFORE `instantiate_arith_axioms`: the
        // `RealToFp` fold's guard atoms mention `div`-bearing real
        // expressions, and minting them after the ar pass would leave the
        // terms axiom-less – the arith honesty gate and the
        // `arith_defs_incomplete` downgrade then turn every would-be verdict
        // into `Unknown`.
        self.fp_fold_pending = self.instantiate_fp_folds(manager);

        // Supply the defining axioms of every internalised `div` / `mod` /
        // numeric-`ite` term before any stage inspects the arithmetic atoms:
        // without them those terms are free variables and both the honesty gate
        // and the CDCL(T) loop below would reason about a formula that has lost
        // the terms' semantics.
        self.instantiate_arith_axioms(manager);

        // Lift the mod-2 signature of the asserted integer equalities into
        // ground xor lemmas (parity obstructions across Bool/Int views).
        // Runs once per assertion generation, not per theory check.
        self.derive_parity_lemmas(manager);

        // Supply the defining axioms of every datatype term as well.  Without
        // them a selector, a tester and a constructor application are three
        // unrelated free symbols to the CDCL(T) core, and even
        // `(= (head l) 10) ∧ (= (head l) 11)` came back `sat`.
        self.instantiate_dt_axioms(manager);

        // Check string constraints for early conflict detection. Each scan
        // of this family walks every assertion's DAG; when the goal's
        // static features say the theory is absent (no string/fp/dt/array
        // term anywhere) the walk provably collects nothing, so the gate
        // skips it outright – inert by construction and the difference
        // between a per-check full-assertion sweep and a flag read for
        // every goal that isn't using the theory.
        let early_scan_features = {
            let features = self
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions));
            (
                features.has_string_terms(),
                features.has_fp_terms(),
                features.has_dt_terms(),
                features.has_array_terms(),
                features.num_eqs > 0,
            )
        };
        let (goal_has_string, goal_has_fp, goal_has_dt, goal_has_array, goal_has_eqs) =
            early_scan_features;

        // Check string constraints for early conflict detection
        if goal_has_string && self.check_string_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check floating-point constraints for early conflict detection
        if goal_has_fp && self.check_fp_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check datatype constraints for early conflict detection
        if goal_has_dt && self.check_dt_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check array constraints for early conflict detection
        if goal_has_array && self.check_array_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Check bitvector constraints for early conflict detection
        if self.check_bv_constraints(manager) {
            return SolverResult::Unsat;
        }

        // For NIA/NRA logics: dispatch all assertions to the full polynomial
        // solver first (NiaSolver or NlsatSolver). This gives a definitive
        // SAT/UNSAT for most benchmark problems without the CDCL(T) loop.
        // The nonlinear cell-decomposition dispatch is behind the `nlsat`
        // feature; without it this goal falls through to the relaxation
        // engine below and then to the search, whose honesty gate
        // (`arith_atoms_need_theory`) answers `unknown` for the nonlinear
        // atoms no theory could take. (Upstream v0.3.3.)
        // The eager finite-field dispatch (QF_FF Phase 3): pure
        // conjunctive goals over one or more prime fields are decided
        // whole-problem here, model validated exactly before `Sat`; a
        // declined goal falls through to CDCL(T), whose honesty gate
        // answers `unknown` rather than guessing.
        // Transcendental goals (exp/log/sin/cos/atan/sqrt) go to the
        // delta-ICP dispatcher BEFORE the polynomial engines: the NL
        // translator treats a transcendental subterm as an opaque variable
        // and must not see these goals at all.
        if let Some(trans_result) = self.dispatch_trans_solver(manager) {
            return trans_result;
        }

        #[cfg(feature = "nlsat")]
        if let Some(ff_result) = self.dispatch_ff_solver(manager) {
            match ff_result {
                SolverResult::Sat => {
                    self.nl_dispatch_answered = true;
                    // Ownership belongs to this check only. The persistent
                    // presence flag must survive later mixed-theory assertions.
                    self.ff_dispatch_answered = true;
                    return SolverResult::Sat;
                }
                SolverResult::Unsat => return SolverResult::Unsat,
                SolverResult::Unknown => {}
            }
        }
        #[cfg(feature = "nlsat")]
        if let Some(nl_result) = self.dispatch_nl_solver(manager) {
            match nl_result {
                SolverResult::Sat => {
                    self.nl_dispatch_answered = true;
                    return SolverResult::Sat;
                }
                SolverResult::Unsat => {
                    self.nl_dispatch_answered = true;
                    return SolverResult::Unsat;
                }
                SolverResult::Unknown => {}
            }
        }

        // The NIA-over-LP relaxation engine is `std`-gated, not `nlsat`-gated,
        // so it runs in BOTH builds – with the feature OFF
        // it is the only nonlinear decider left. It declines Real-sorted
        // variables outright, so QF_NRA goals pass through untouched.
        #[cfg(feature = "std")]
        {
            let is_nia =
                crate::solver::logic_contract::lookup(self.logic.as_deref().unwrap_or("ALL"))
                    .ok()
                    .flatten()
                    .is_some_and(|spec| spec.arith && spec.nonlinear && spec.integer)
                    || (self
                        .assertions
                        .iter()
                        .any(|&a| nla_relax::term_is_nonlinear_pub(a, manager))
                        && self
                            .assertions
                            .iter()
                            .all(|&a| nla_relax::term_is_integer_sorted_pub(a, manager)));
            if is_nia && let Some(nl_result) = self.dispatch_nla_relaxation(manager) {
                match nl_result {
                    SolverResult::Sat => return SolverResult::Sat,
                    SolverResult::Unsat => return SolverResult::Unsat,
                    SolverResult::Unknown => {}
                }
            }
        }

        // Check nonlinear arithmetic constraints for early conflict detection
        // (static pattern matching, complementary to the dispatch above).
        // The static nonlinear UNSAT pattern detector is part of the `nlsat`
        // feature cluster (it lives in `check_nlsat`); without the feature
        // the honesty gate below owns the verdict. (Upstream v0.3.3 keeps the
        // detector compiled in; this fork's cluster is one module.)
        #[cfg(feature = "nlsat")]
        if self.check_nonlinear_constraints(manager) {
            return SolverResult::Unsat;
        }

        // Positive FP path (completeness without sacrificing soundness): before
        // conceding `Unknown` on FP atoms below, try to construct and *verify* a
        // concrete floating-point model.  `try_fp_model_sat` pins every FP-sorted
        // term to a bit-exact IEEE-754 value and only reports success when every
        // assertion evaluates to `true` under it, so the resulting `Sat` is a
        // genuine model witness rather than a guess.
        if self.fp_atoms_need_theory(manager)
            && self.try_fp_model_sat(manager)
            && !self.downgrade_if_injective_model_dishonest(manager)
        {
            return SolverResult::Sat;
        }

        // Honesty gate (soundness): there is no complete String / FP theory
        // wired into the CDCL(T) core – `encode.rs` maps string and FP atoms to
        // fresh SAT variables, and the checks above only detect a fixed set of
        // definite conflicts.  If any such atom survives without a proven
        // conflict, we must answer `Unknown` instead of letting the SAT core
        // treat it as a free Boolean, which would report a spurious `Sat` for
        // formulas like `(= s "abc") ∧ (str.contains s "xyz")` or
        // `fp.lt x y ∧ fp.lt y x`.
        if self.string_atoms_need_theory(manager) {
            // Before conceding, try to construct and verify a concrete string
            // model. A verified witness is a sound `Sat` certificate; otherwise
            // keep the honest `Unknown`.
            if self.ground_string_model_sat(manager)
                && !self.downgrade_if_injective_model_dishonest(manager)
            {
                return SolverResult::Sat;
            }
            {
                return SolverResult::Unknown;
            }
        }
        if self.fp_atoms_need_theory(manager) {
            // Fold clauses were asserted this check: the formula may be
            // refutable through them (the value-mark conflicts live in the
            // CDCL(T) search's EUF layer, not in this early phase), so the
            // early `Unknown` would abandon a decidable goal.  The same
            // holds for predicates with a SAME-CLASS refutation candidate
            // (`fp.lt (fp.abs a) (fp.abs b)` under `(= a b)` – congruence
            // merges the operands in-search and the strict comparison
            // conflicts).  Fall through to the search; any `Sat` it returns
            // must first survive `try_fp_model_sat` (see the
            // `SatResult::Sat` arm) – the free-Boolean fp atoms mean a raw
            // search `Sat` proves nothing.
            if self.fp_fold_pending || self.fp_predicates_have_congruence_candidates(manager) {
                self.fp_fold_verify = true;
            } else {
                return SolverResult::Unknown;
            }
        }

        // Honesty gate (soundness): an arithmetic comparison / equality atom that
        // could not be turned into a linear constraint (it contains Div/Mod, a
        // nonlinear product, or an out-of-range constant) has no theory
        // constraint attached – `encode.rs` left it as a free Boolean.  Trusting
        // the SAT layer to guess a truth value for such an atom yields a
        // spurious Sat/Unsat.  If the nonlinear dispatch above could not decide
        // the problem and such an atom survives, answer `Unknown`.
        if self.arith_atoms_need_theory(manager) {
            {
                return SolverResult::Unknown;
            }
        }

        // Pure QF_BV fast path (Z3's `qfbv` pipeline shape): when every
        // assertion lives in the quantifier-free Bool+BV fragment, blast the
        // whole formula into the BV solver's embedded SAT instance and decide
        // it with a single run, instead of the lazy atom-replay interaction
        // loop below (which re-solves a ~100 k-clause instance per probe and
        // only ever sees the real constraints one atom assignment at a time).
        // `None` = outside the fragment or cannot decide honestly: fall
        // through to the general CDCL(T) loop.
        if let Some(result) = self.dispatch_pure_bv_solve(manager) {
            return result;
        }

        // Stage-4 routing (`bv_dispatch_unified`): the goal above was
        // declined *because of the routing*, so the unified general path
        // owns it – but the dispatch's equivalence-preserving preprocessor
        // (solve-eqs, ring elimination, SOM/poly-identity rewriting) has no
        // unified equivalent, and without it whole families become
        // search-hard (multiplier-verification identities: the wienand
        // distributivity shape timed out).  The rewrite of the assertion
        // set is *implied by* the originals (the dispatch's own `Unsat`
        // verdicts rest on that), so asserting it alongside is sound in
        // both directions: implied units can only strengthen refutation,
        // and every model of the originals satisfies the rewrites.  E.g.
        // the wienand identity folds to `false` and refutes on the spot.
        let defer_active = Self::bv_defer_blast_enabled() && !self.deferred_bv_asserts.is_empty();
        if defer_active && !self.bv_dispatch_unified() {
            // The deferral's asserts were admitted under the unified routing;
            // if that routing is off at check (env flip), fall back to raw.
            self.flush_deferred_bv_asserts_raw(manager);
        }
        if self.bv_dispatch_unified()
            && !self.has_bv_wide_mul
            && !self.bv_terms.is_empty()
            && self.all_assertions_bv_fragment
            && (self.bv_preprocess_at_count != self.assertions.len() || defer_active)
            && crate::env::get("NIXIE_BV_NO_PARITY").is_err()
        {
            self.bv_preprocess_at_count = self.assertions.len();
            let pp = self.bv_preprocess_assertions(manager);
            if crate::env::get("NIXIE_PRE_TRACE").is_ok() {
                tracing::debug!(
                    "[defer] stage4 runs, rewritten={} deferred={}",
                    pp.rewritten.len(),
                    self.deferred_bv_asserts.len()
                );
            }
            // Folded-identity delivery, take two: the rewrites are implied
            // by the originals *jointly*, so a rewrite set that is
            // trivially contradictory – one variable pinned to two distinct
            // constants, or a bare `false` – refutes the goal with a
            // level-0 conflict as soon as those units are emitted,
            // regardless of the literal-only emission gate below.
            // That gate exists for trajectory stability (verbose implied
            // clauses reshaped three boundary goals), but it also drops the
            // two *unit pins* that carry the folded refutation: a
            // `wienand-cav2008/distrib*` goal collapses to `v = 1 ∧ v = 0`
            // at every width, yet its `Fresh__N` plumbing tail hands the
            // ring pass one `const = var` equation, so
            // `used_ring_elimination` disables non-literal emission
            // wholesale and the search drowns in the raw multiplier miter
            // (10 s-cap timeouts vs Z3's 15 ms preprocess-time refutation,
            // `solve-eqs-elim-vars 14`, zero conflicts).  When the whole
            // set is trivially unsat the rewrites cannot reshape any
            // trajectory – the refutation is immediate – so the gate is
            // bypassed and the units emitted (the three protected goals
            // are solvable, so their sets never take this branch, and
            // their path is bit-identical).  Emission (rather than an
            // early return) also keeps the deferral bookkeeping and the
            // `has_false_assertion` tail running, and leaves the level-0
            // conflict in the SAT core for later same-set checks after a
            // pop (`deferred_incremental_sequence_matches`).
            let trivially_unsat =
                bv_preprocess::rewrite_set_trivially_unsat(&pp.rewritten, manager).is_some();
            if trivially_unsat && crate::env::get("NIXIE_PRE_TRACE").is_ok() {
                tracing::debug!(
                    "[defer] stage4 rewrite set trivially unsat – emitting the refutation units"
                );
            }
            // Every rewrite the preprocessor emits is implied by the
            // originals, so asserting them alongside is sound in both
            // directions: the plain solve-eqs pass substitutes
            // definitions, and the ring pass isolates a variable only over
            // an ODD coefficient (a unit of Z/2^w) in an equation that is
            // linear in it – the equation then *determines* the variable,
            // so the substituted assertions are consequences of the
            // original set.  (The historical full gate on ring rewrites
            // rested on "ring elimination divides by non-units", which has
            // been false since the pass was introduced – its pivots were
            // always odd-only; the false-sat the gate reacted to was the
            // *linearity* bug, fixed by the no-other-monomial check.
            // What the full un-gating cost: three 25 s-boundary goals on
            // the 509-file re-screen regressed to `unknown` – implied but
            // verbose clauses reshape the search trajectory – so when the
            // ring pass participated, only its *literal* rewrites are
            // asserted (a `false` consequence refutes on the spot, which
            // is exactly the `cohencu` shape; everything else keeps the
            // pre-ring assertion set and therefore the old trajectory).
            let ring_participated = pp.used_ring_elimination;
            for &r in &pp.rewritten {
                if !defer_active && ring_participated && !trivially_unsat {
                    let is_literal = manager
                        .get(r)
                        .is_some_and(|t| matches!(t.kind, TermKind::True | TermKind::False));
                    if !is_literal {
                        continue;
                    }
                }
                self.emit_assertion_clauses(r, manager);
                self.link_or_blast_bv_circuits(r, manager);
            }
            // With the deferral active these rewrites are the *only* circuit
            // set (the raw asserts were never emitted); drop the deferral so
            // later checks do not re-flush.
            if defer_active {
                self.deferred_bv_asserts.clear();
                self.deferred_flush_pending = false;
                self.deferred_eliminations = pp.eliminations.clone();
            }
            // Honesty gate, take two: the deferral's emission happens *after*
            // the gate read at the top of `check_core`, and an encoder that
            // refuses a pathologically deep sub-formula would otherwise
            // leave unconstrained atoms behind a `Sat` verdict.
            if defer_active && self.encode_depth_exceeded {
                return SolverResult::Unknown;
            }
            if self.has_false_assertion {
                self.build_unsat_core_trivial_false();
                return SolverResult::Unsat;
            }
        } else if defer_active {
            // The stage-4 gate refused (fragment broke, no-parity set, or the
            // preprocess cache is current): the deferred assertions must not
            // stay unencoded – raw emission restores assert-time semantics.
            self.flush_deferred_bv_asserts_raw(manager);
        }

        // Equality-logic transitivity preprocessing (Sparse method, Bryant &
        // Velev). Self-gates to pure equality logic; for families like
        // `eq_diamond` it makes the search polynomial instead of 2^N. When it
        // applies, the SAT core plus these clauses is a *complete* decision
        // procedure for the formula, so we solve with plain SAT and skip the
        // CDCL(T) loop entirely (the EUF theory would otherwise still emit the
        // chain-conflict clauses that cause the exponential blowup). No-op for
        // any formula with functions, arithmetic, bit-vectors, arrays, strings,
        // or quantifiers.
        if !self.user_state.active() && self.equality_transitivity_preprocess(manager) {
            return self.solve_equality_via_sat(manager);
        }

        // Seam 1 of 2: rebuild all three incremental theory solvers from the
        // live assertion set before this check starts searching.
        //
        // The previous `check` on this solver ended either `Sat` – in which case
        // it never backtracked and left the theory solvers several decision
        // scopes deep, holding that check's branch facts – or `Unsat`, which
        // returns from `solve_with_theory` without unwinding either.  Nothing
        // between two `check` calls pops those scopes: `Solver::pop` is the only
        // other place that clears them, and a script need never call it.  An
        // interposed `(check-sat)` could therefore change the answer of the next
        // one, which is exactly what `tests/scope_leak_hazard.rs` demonstrates.
        //
        // See `rebase_theory_state` for why this is a reset-and-replay rather
        // than a scope unwind, and for the BV solver's own (older) reason to be
        // reset here: its base-level unit facts are not wired into
        // `Solver::push` / `pop` and would leak across a user scope as well.
        self.rebase_theory_state();

        // z3-style axiom-based arithmetic↔EUF equality sharing: add triangle
        // axioms `(t = c) ⟺ (t ≤ c ∧ t ≥ c)` for the fresh `ite`-result terms
        // vs the integer constants in the formula.  This lets CDCL + the arith
        // consistency check drive theory combination soundly (atom-backed merge
        // reasons), complementing the model-based merging in `final_check`.
        // Must run after all assertions are encoded so the arith term set is
        // complete.
        self.axiomatize_arith_constant_equalities(manager);

        // Eager finite-domain splits on equality-ite table indices (0..N with
        // N small).  Gives CDCL concrete `(= idx k)` atoms so flattened table
        // covering clauses unit-propagate – critical for tool-generated QF_LIA
        // lookup problems where the first SAT model otherwise disagrees with
        // arithmetic and trips the model-refutation honesty gate.
        self.eager_table_index_case_split(manager);
        self.eager_binary_result_case_split(manager);
        // Connect `(> idx c)` / `(> r 0)` atoms to domain equalities so nested
        // ite guards fire by unit propagation once CDCL picks a value.
        self.link_table_index_comparisons(manager);

        // Theory-aware decision hint: prioritize finite-domain value atoms.
        // An enumeration leaf is an `Eq` whose one side is a variable, so a
        // goal with no equality anywhere (the graph corpus: pure clauses)
        // cannot produce a single bump – skip the full per-assertion
        // subterm walk. Inert: `num_eqs` counts equalities of every sort.
        if goal_has_eqs {
            self.bump_finite_domain_enumerations(manager);
        }

        // Ensure arith trichotomy for ALL numeric equalities/disequalities,
        // including those inside `let` bindings (array select results).
        self.ensure_numeric_equality_splits(manager);

        // One deadline for every refinement round in this public check.
        #[cfg(feature = "std")]
        let deadline = self.check_deadline;

        // Order-encoding fallback (Option A stage 2, `bv_unified`): any
        // `distinct` spec still pending gets its pairwise encoding here, at
        // base scope, before the search and the theory-manager borrow.
        self.materialise_pending_order_specs(manager);

        // Pre-encode care-graph equality atoms (cvc5-style `ensureLiteral`)
        // so CDCL can branch on shared-term arrangements during the single
        // search, before borrowing the theory solvers out to the TheoryManager.
        self.pre_encode_care_graph_atoms(manager);

        // Eager integer case-split lemmas (the z3 `arith_eq_adapter` /
        // cvc5 `ensureLiteral` half of the architecture; see
        // [`int_case_split`]): every int-sorted UF argument whose finite
        // range the level-0 interval fixpoint derives gets its
        // `(or (= t lo) .. (= t hi))` clause asserted BEFORE the search, so
        // CDCL branches on the arrangement from conflict #1 instead of
        // reaching an unchecked candidate.  Ranges that need the LP fallback
        // (the reactive half) cannot be derived here - the simplex is empty
        // pre-search - and stay with [`Solver::refine_int_case_split`].
        self.assert_eager_int_case_splits(manager);

        // Debug: dump the SAT-var -> term-kind legend before the theory
        // solvers are borrowed out to `theory_manager` (after which `self` is
        // partially borrowed for the whole CDCL search). See
        // `dump_var_legend_if_tracing`.
        self.dump_var_legend_if_tracing(manager);

        // Pure integer difference-logic routing, gated the way Z3 gates it
        // (`setup_QF_IDL`: the declared logic plus the structural
        // `is_in_diff_logic(st)` check): a QF_IDL input whose arith atoms are
        // all difference-shaped, integer-sorted, quantifier- and UF-free with
        // no `ite` results runs the dense DL core as the ONLY arithmetic
        // engine – atoms are not duplicated into the simplex tableau.  The
        // first atom the DL engines reject breaks purity at runtime and
        // replays into the simplex (see `TheoryManager::break_dl_purity`),
        // so this is a routing hint, not a soundness assumption.  Undeclared
        // logics keep the general path (Z3's `CFG_UNKNOWN` falls back to the
        // generic theories too); the structural checks then keep mixed
        // API-level inputs off the route as well.
        let pure_dl = {
            let features = self
                .last_features
                .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions));
            // Z3's `setup_QF_IDL` gates the dense difference engine on
            // `st.is_dense()`; measured here, that split LOSES the qlock
            // family (751-constant graphs, well inside the dense node
            // budget): qlock-4-10-11.base runs 1.8s unsat on the pure dense
            // route vs timeout on both the simplex path and a sparse-engine
            // route.  So the pure dense route serves every QF_IDL input
            // whose vocabulary fits; the first atom over the
            // [`DenseDlCore`] node/weight budget degrades purity and
            // replays into the simplex (see `break_dl_purity`), which
            // covers the genuinely-too-large sparse graphs (gryzzles).
            let route = self.logic.as_deref() == Some("QF_IDL")
                && features.is_diff_logic()
                && features.has_int
                && !features.has_real
                && !features.has_uf()
                && features.num_quantifiers == 0
                && self.ite_result_terms.is_empty();
            if crate::env::get("NIXIE_DL_TRACE").is_ok() {
                tracing::debug!(
                    "nixie-dl-route\troute={} is_diff_logic={} dense={} has_int={} has_real={} has_uf={} quant={} ite_results={} consts={}",
                    route,
                    features.is_diff_logic(),
                    features.is_dense(),
                    features.has_int,
                    features.has_real,
                    features.has_uf(),
                    features.num_quantifiers,
                    self.ite_result_terms.len(),
                    features.num_uninterpreted_constants
                );
            }
            route
        };

        // Sparse difference engine route: the declared DL logics the dense
        // integer core does not cover (QF_RDL's reals, QF_UFIDL's UF
        // combination), plus QF_IDL itself – where it serves as a
        // conflict-lemma layer AFTER the pure dense route degraded (an
        // over-budget vocabulary broke purity and replayed into the
        // simplex; Z3's `theory_diff_logic` role in a combination).
        // Conflict-check-only, no propagation.  The structural
        // `is_diff_logic` gate at routing time still holds for the whole
        // input, so the sparse engine only ever sees difference atoms.
        // Measured neutral on the degraded families (gryzzles TO with or
        // without it); kept because it is Z3's shape for declared DL
        // logics and validated by the full suite + parity.
        let sparse_dl = self
            .logic
            .as_deref()
            .is_some_and(|l| matches!(l, "QF_RDL" | "QF_UFIDL" | "UFIDL" | "QF_IDL"));

        // Pure-DL completeness: an arithmetic disequality the encoder's
        // structural trichotomy walk missed (an `Eq` under `xor`/`=>`-antecedent
        // or otherwise outside `add_arith_diseq_split`'s descent) reaches the
        // difference engine unrepresented – the closure can then only build
        // models that violate it, and the honest answer degrades to Unknown.
        // Ensure every numeric equality in the assertions carries its
        // trichotomy clause so a false `Eq` always forces a strict split the
        // DL engines can consume.  (Idempotent across `check`s: the clause
        // set is a tautology per equality, and `pure_dl` excludes the
        // quantified goals whose MBQI rounds the clause budget pins.)
        if pure_dl {
            self.ensure_numeric_equality_splits(manager);
        }

        // Pure-Boolean fast path: nothing theory-shaped was encoded – no
        // SAT var maps to a theory constraint, no BV/arith/array/datatype/
        // float/string terms exist, no quantifier rounds are pending – so
        // the `TheoryManager` the general path constructs below would be
        // pure per-backtrack glue (measured ~11 % of a certified run on a
        // propositional re-encode: EUF `pop`/congruence bookkeeping on a
        // formula with no theory atoms). Solve the SAT instance directly.
        //
        // Soundness: the predicate is evaluated fresh at every `check_core`
        // from the structural state the encoder just produced, so a later
        // assertion that introduces theory content re-routes to the general
        // path on the next check. With no constrained vars the theory
        // callbacks provably never fire (`on_assignment` early-returns for
        // unconstrained vars; EUF/arith/BV have no atoms to replay), so
        // detaching them cannot change the verdict – only the per-conflict
        // overhead. Model building (`build_model`) and unsat cores read the
        // same SAT model/database the general path would. Blocking clauses
        // (a search restriction, not lemmas) keep `check_sat_only`'s
        // honesty caveat: an Unsat over a restricted database is Unknown.
        if !self.user_state.active() && self.goal_is_pure_boolean(manager) {
            // Statistics parity: `Statistics::propagations` counts search
            // work the caller can observe (the general path's theory
            // callbacks bump it per assignment notification). Feed the
            // SAT core's delta in so `:statistics` and the verdict-cache
            // tests keep the same contract with no manager attached.
            let props_before = self.sat.stats().propagations;
            match self.sat.solve() {
                SatResult::Unsat => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    if self.blocking_clauses_present() && self.model_blocks_nongenuine > 0 {
                        self.model = None;
                        self.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // Blocks whose refutations were all GENUINE exclude
                    // only assignments that provably violate the
                    // assertions (the projection covers every variable
                    // the refutation read – see `model_refutation_kind`),
                    // so an `Unsat` over assertions+blocks is an `Unsat`
                    // of the assertions themselves.  The blanket
                    // downgrade (upstream #40) applied this rule to
                    // width-limit blocks too, discarding genuine
                    // refutations (the LRA gap survey's second residual
                    // class).
                    self.build_unsat_core();
                    return SolverResult::Unsat;
                }
                SatResult::Unknown => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    return SolverResult::Unknown;
                }
                SatResult::Sat => {
                    self.statistics.propagations +=
                        self.sat.stats().propagations.saturating_sub(props_before);
                    self.build_model(manager);
                    return SolverResult::Sat;
                }
            }
        }

        // Interface repair (see `intern_compound_uf_args_into_arith`): run
        // before the constructor takes the theory borrows.  The candidate
        // arguments come from the encoded vocabulary (`term_to_var`), the
        // same terms the constructor's eager EUF intern is about to register
        // as application arguments – so compound linear arguments get their
        // definitional arithmetic rows before the first search misses the
        // congruence they enable.  With no uninterpreted function anywhere
        // in the goal there are no application arguments to repair, so the
        // vocabulary walk is provably empty – skip it (a full
        // var-table walk per check otherwise, on every UF-free goal).
        let goal_has_uf = self
            .last_features
            .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions))
            .has_uf();
        if goal_has_uf {
            self.intern_compound_uf_args_into_arith(manager);
        }

        // Run SAT solver with theory integration
        let zero_term = manager.mk_int(0);
        let mut theory_manager = TheoryManager::new(
            manager,
            &mut self.euf,
            &mut self.arith,
            &mut self.bv,
            &mut self.diff,
            &mut self.registered_theories,
            &mut self.array_theory,
            &self.bv_terms,
            &self.var_to_constraint,
            &self.var_to_parsed_arith,
            &self.term_to_var,
            &self.var_to_term,
            &self.numarg_proxies,
            &self.interface_const_pins,
            zero_term,
            &self.ite_result_terms,
            &mut self.derived_reasons,
            self.config.theory_mode,
            &mut self.statistics,
            self.check_theory_conflict_ceiling,
            self.config.max_decisions,
            self.config.max_bv_embedded_checks,
            self.has_bv_arith_ops,
            self.has_array_ops,
            Some(&self.encoded_terms),
            self.check_deadline,
            self.logic.as_deref(),
            pure_dl,
            sparse_dl,
            self.has_injective_distinct,
            &self.injective_distinct_specs,
        );

        // MBQI loop for quantified formulas
        let max_mbqi_iterations = 100;
        let mut mbqi_iteration = 0;
        // The quantifier-free assertions, registered once per search for
        // the completed-structure assertion gate (see
        // `MBQIIntegration::ground_assertions_hold`): the persistent
        // structure is an interpretation candidate whose quantifier story
        // the nested checker certifies – its *ground* story must be
        // checked just as explicitly before `Satisfied` may print `sat`
        // (the completed-vs-asserted divergence class the sixteenth
        // follow-up decoded).
        self.mbqi.note_goal(&self.assertions);
        self.mbqi.set_ground_assertions(
            self.assertions
                .iter()
                .copied()
                .filter(|&a| !nixie_core::tactic::contains_quantifier(a, manager))
                .collect(),
        );
        // Consecutive MBQI rounds that produced nothing (no instantiation,
        // no certification).  The bail below fires on a *streak* rather
        // than a total: productive rounds – ones whose nested-check
        // counterexamples became forcing instances – are what close
        // definitional-axiom models (the set-family diagonal pins land
        // around rounds 8-12), while a re-checked goal's unproductive
        // rounds are pure cost.  A streak bound lets convergence run and
        // caps waste.
        let mut unproductive_mbqi_streak = 0;
        let mut insts_before = self.mbqi.stats().total_instantiations;

        // Lazy array-axiom and late membership-congruence refinement rounds.
        // Bounded independently of MBQI; exhausting this cap yields Unknown.
        let max_theory_refinement_rounds = 256;
        let mut theory_refinement_rounds = 0;
        // Unified-BV pending-link rounds (see the `Sat` exit): each round
        // links every late-minted BV atom found by the previous search, so
        // one round is the common case; the cap guards against a
        // pathological minting source.
        let mut bv_pending_rounds: u32 = 0;

        // NOTE: there is deliberately NO wall-clock gate on the non-convex
        // integer case-split refinement below.  The refinement is the only
        // thing standing between a QF_UFLIA/QF_UFIDL candidate `Sat` and the
        // non-convex Nelson-Oppen hole (an integer UF argument pinned to a
        // small finite domain needs its `(or (= t lo) .. (= t hi))` lemma
        // before CDCL can branch on the arrangement); gating it on
        // `Instant::elapsed()` made the *verdict* a function of machine load
        // – measured on QF_UFLIA/wisas/xs_8_13.smt2: identical invocations of
        // the same binary flipped 7×`sat` / 1×`unsat`, and forcing the two
        // arms gave 5×`sat` (budget 0) vs 5×`unsat` (budget ∞).  A skipped
        // closing round is a potentially-wrong `sat`, which per AGENTS.md is
        // the one outcome this codebase may never trade for speed.  The
        // refinement's own cost is bounded deterministically
        // (`MAX_CASE_SPLIT_ROUNDS`, `PER_ROUND_CAP`); an overall unaffordable
        // search is the user's resource limit's business (`timeout_ms` →
        // honest `unknown`), never a silent verdict flip.

        loop {
            // Enforce the wall-clock timeout between MBQI rounds.  Mid-`solve`
            // enforcement lives in the theory callbacks (see TheoryManager).
            #[cfg(feature = "std")]
            if let Some(d) = deadline {
                if nixie_time::Instant::now() >= d {
                    return SolverResult::Unknown;
                }
            }

            // Freeze-set collapse: freeze every theory-mapped variable
            // before the (possibly first) solve – its pre-search passes and
            // the inprocessing schedule then skip these, transforming only
            // Boolean-structure vars.  Idempotent set insertion covers atoms
            // asserted since the previous check.
            if crate::solver::freeze_collapse_enabled() {
                let vars: Vec<_> = self.var_to_constraint.keys().copied().collect();
                self.sat.freeze_theory_vars(vars);
            }
            let sat_result = if self.user_state.active() {
                let mut callback = user_propagation::UserCallback::new(
                    &mut theory_manager,
                    &mut self.user_state,
                    manager,
                );
                let result = self.sat.solve_with_theory(&mut callback);
                if callback.invalid {
                    SatResult::Unknown
                } else {
                    result
                }
            } else {
                self.sat.solve_with_theory(&mut theory_manager)
            };
            // If a genuine theory conflict was suppressed because the conflict
            // limit was hit, the theory manager reported `Sat` to the SAT solver
            // to force it to stop searching.  That `Sat` is a resource-exhaustion
            // signal, NOT a proof of satisfiability: the model on the table may
            // violate a theory constraint whose conflict we refused to report.
            // We must answer `Unknown` rather than trust such a `Sat`.
            //
            // `unjustified_conflict` is the same shape for a different cause:
            // a theory refuted the assignment but the manager could not build a
            // clause for it (no reason literal could be blamed), so the conflict
            // was aborted instead of being emitted as the empty clause.  A
            // dropped conflict never justifies `Sat` either.
            let resource_exhausted =
                theory_manager.resource_exhausted() || theory_manager.unjustified_conflict();
            // Drain the arrangement-split requests here (before any `&mut
            // self`/`&mut manager` use below) so the manager's borrows end at
            // this point, exactly as they do on the paths that rebuild it.
            let arrangement_pairs = theory_manager.take_arrangement_splits();
            let colocated_split_pairs = theory_manager.take_colocated_split_pairs();
            match sat_result {
                SatResult::Unsat => {
                    // Soundness gate: a model-blocking clause (see
                    // `model_blocking`) is a restriction of the search space,
                    // not a consequence of the assertions – the gate that
                    // triggered it fires on the *evaluator's* width limit as
                    // well as on a genuine violation.  "No model outside the
                    // excluded region" is therefore not `unsat`, and there is
                    // no core to hand over: the resolution proof rests on
                    // clauses no assertion entails, so `unsat_core` is cleared
                    // rather than built.  (Upstream #40.)
                    //
                    // Accepted cost: a *genuine* refutation found after
                    // blocking started also surfaces as `Unknown`.  That is
                    // precision, not soundness, and the verdict lattice stays
                    // `Unknown -> {Sat, Unknown}`.
                    if self.blocking_clauses_present() {
                        self.model = None;
                        self.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    self.build_unsat_core();
                    // After a theory/Boolean conflict has been turned into an
                    // unsat core: the core must name assertions that still
                    // exist in this context (see `check_unsat_core`).
                    self.debug_check_invariants("check_core: after unsat-core construction");
                    return SolverResult::Unsat;
                }
                SatResult::Unknown => {
                    return SolverResult::Unknown;
                }
                SatResult::Sat => {
                    #[cfg(debug_assertions)]
                    if crate::env::get("NIXIE_SCAN_VIOL").is_ok() {
                        theory_manager.debug_scan_theory_model_violations("check_core Sat");
                        theory_manager.debug_scan_congruence_gaps(8);
                    }
                    if resource_exhausted {
                        // Item 96's CDCL-visible branch channel: when the
                        // exhaustion is a PURE arith abstention (the theory's
                        // internal search gave up – the branch-walk ray –
                        // nothing was suppressed), the theory may have
                        // requested branch atoms.  Minting them and
                        // re-solving teaches CDCL the branching dimension
                        // the internal B&B lacks (Z3's architecture);
                        // every OTHER exhaustion cause (dropped conflicts,
                        // errors, the deadline) must keep poisoning `Sat`
                        // for the instance's life – the rebase below would
                        // clear the sticky flags, so those causes skip the
                        // channel and concede `Unknown` as before.
                        let may_branch_round = theory_manager.abstention_exhausted()
                            && !theory_manager.unjustified_conflict()
                            && self.config.max_conflicts == 0;
                        if may_branch_round && self.refine_lia_branch_requests(manager) {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            self.rebase_theory_state();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.array_theory,
                                &self.bv_terms,
                                &self.var_to_constraint,
                                &self.var_to_parsed_arith,
                                &self.term_to_var,
                                &self.var_to_term,
                                &self.numarg_proxies,
                                &self.interface_const_pins,
                                zero_term,
                                &self.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                &mut self.statistics,
                                self.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.has_bv_arith_ops,
                                self.has_array_ops,
                                Some(&self.encoded_terms),
                                self.check_deadline,
                                self.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.has_injective_distinct,
                                &self.injective_distinct_specs,
                            );
                            continue;
                        }
                        // A real theory conflict was dropped at the conflict
                        // limit; never fabricate Sat over a suppressed conflict.
                        self.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // FP fold fall-through (see the FP honesty gate in
                    // `check_core`): the search ran with fp atoms as free
                    // Booleans, so its `Sat` is only a candidate.  Accept it
                    // exclusively through a verified concrete model – the
                    // same bit-exact witness the early path uses – and keep
                    // the honest `Unknown` otherwise.  Runs before the
                    // refinement loops so every round's `Sat` is gated.
                    if self.fp_fold_verify
                        && (!self.try_fp_model_sat(manager)
                            || self.downgrade_if_injective_model_dishonest(manager))
                    {
                        self.model = None;
                        self.unsat_core = None;
                        {
                            return SolverResult::Unknown;
                        }
                    }
                    // Complete late set-membership congruence, then perform
                    // lazy array-axiom instantiation: the syntactic array
                    // pre-checks and EUF congruence do not implement a
                    // complete array decision procedure, so a candidate `Sat`
                    // may violate read-over-write / extensionality.  Watch the
                    // array terms in this candidate model and assert every
                    // axiom instance it does not already satisfy as a lemma,
                    // then re-solve.  Only genuine array models survive.
                    let dt_refined = match self.refine_datatype_classes(manager) {
                        Ok(refined) => refined,
                        Err(()) => {
                            self.model = None;
                            self.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                    };
                    let set_refined = match if dt_refined {
                        Ok(false)
                    } else {
                        self.refine_set_membership(manager)
                    } {
                        Ok(refined) => refined,
                        Err(()) => {
                            self.model = None;
                            self.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                    };
                    // A set lemma may backtrack the candidate. Read array
                    // model facts only on a round where that did not happen.
                    let array_refined = !dt_refined
                        && !set_refined
                        && self.has_array_ops
                        && self.instantiate_array_axioms(manager);
                    if array_refined {
                        self.statistics.array_refinement_rounds =
                            self.statistics.array_refinement_rounds.saturating_add(1);
                    }
                    // Distinct-semantics guard clauses: for a live
                    // injective-`distinct` spec, every encoded
                    // `(= t_i t_j)` atom between two of its arguments is
                    // falsified by `¬result ∨ ¬(t_i = t_j)` – a VALID
                    // clause (distinct true ⟹ pairwise distinct).  With
                    // the asserted top-level distinct, `result` is a
                    // level-0 unit, so ordinary unit propagation falsifies
                    // every existing guard atom at the START of the next
                    // descent – exactly the atoms the conflict census
                    // found CDCL learning one conflict at a time (the RoW
                    // guard equalities `eq(v,v)`: 23 k of 58 k classified
                    // theory lemmas on memory-alias-s0-large; see
                    // docs/studies/2026-09-07-memory-alias-arrangement-gap.md).
                    // Bounded by the atoms that already exist (created by
                    // the refinement's asserted instances), never C(n,2);
                    // both operand orders probed (hash-consing interns
                    // them distinctly).
                    if self.has_injective_distinct {
                        for &(result, ref args) in &self.injective_distinct_specs {
                            let Some(&rv) = self.term_to_var.get(&result) else {
                                continue;
                            };
                            let not_result = Lit::neg(rv);
                            for wi in 0..args.len() {
                                for wj in (wi + 1)..args.len() {
                                    for (a, b) in [(args[wi], args[wj]), (args[wj], args[wi])] {
                                        let Some(eq) = manager.find_interned(
                                            &TermKind::Eq(a, b),
                                            manager.sorts.bool_sort,
                                        ) else {
                                            continue;
                                        };
                                        let Some(&ev) = self.term_to_var.get(&eq) else {
                                            continue;
                                        };
                                        if self.distinct_guard_clauses.insert(eq) {
                                            self.trail.push(TrailOp::DistinctGuardClauseAdded {
                                                term: eq,
                                            });
                                            let _ = self.sat.add_clause([not_result, Lit::neg(ev)]);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // The refinement loop reported "no instance the
                    // candidate model violates" (or there are no array
                    // operations at all): the element-wise agreement the
                    // Context-level array honesty gate asks for has been
                    // checked axiom by axiom.  Only the budget-exhausted
                    // exit keeps this `false` (see the field's doc).
                    self.array_axioms_saturated = !dt_refined
                        && !array_refined
                        && !set_refined
                        && !self.array_witness_budget_exhausted;
                    if !array_refined && self.array_witness_budget_exhausted {
                        self.model = None;
                        self.unsat_core = None;
                        return SolverResult::Unknown;
                    }
                    if dt_refined || array_refined || set_refined {
                        theory_refinement_rounds += 1;
                        if theory_refinement_rounds >= max_theory_refinement_rounds {
                            // Could not saturate set/array axioms within the
                            // round budget: do not fabricate a verdict.
                            //
                            // The model goes with it (upstream #40): since
                            // the refutation gate moved *below* this path,
                            // the candidate on the table here may be one
                            // the gate would have rejected, and a rejected
                            // model must not stay readable behind an
                            // `Unknown`.
                            self.model = None;
                            self.unsat_core = None;
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        // A read-over-write lemma is an `ite` over the two
                        // array values; at Int/Real sort that `ite` is a new
                        // opaque arithmetic atom, so define it before the
                        // re-solve or the lemma carries no numeric meaning.
                        self.instantiate_arith_axioms(manager);
                        // Array witnesses can return datatypes. Install their
                        // constructor constraints before accepting another model.
                        self.instantiate_dt_axioms(manager);
                        // Re-solve with the freshly asserted theory lemmas from
                        // a clean state.  `add_clause` backtracked the SAT core
                        // to root for the unit lemmas, but the incremental
                        // theory solvers still hold the facts committed by the
                        // just-refuted candidate model (e.g. a stale
                        // `select = 6`) – including any left in scopes this
                        // round's search never unwound.
                        self.rebase_theory_state();
                        // After backtracking to root and resetting the
                        // theory solvers: the SAT-variable <-> term tables
                        // and the Tseitin memo are *not* reset here, so
                        // they must still describe the same variables the
                        // replayed search will re-derive.
                        self.debug_check_invariants("check_core: after array-lemma backtrack");
                        // Re-solve with the freshly asserted array lemmas.
                        let zero_term = manager.mk_int(0);
                        theory_manager = TheoryManager::new(
                            manager,
                            &mut self.euf,
                            &mut self.arith,
                            &mut self.bv,
                            &mut self.diff,
                            &mut self.registered_theories,
                            &mut self.array_theory,
                            &self.bv_terms,
                            &self.var_to_constraint,
                            &self.var_to_parsed_arith,
                            &self.term_to_var,
                            &self.var_to_term,
                            &self.numarg_proxies,
                            &self.interface_const_pins,
                            zero_term,
                            &self.ite_result_terms,
                            &mut self.derived_reasons,
                            self.config.theory_mode,
                            &mut self.statistics,
                            self.check_theory_conflict_ceiling,
                            self.config.max_decisions,
                            self.config.max_bv_embedded_checks,
                            self.has_bv_arith_ops,
                            self.has_array_ops,
                            Some(&self.encoded_terms),
                            self.check_deadline,
                            self.logic.as_deref(),
                            pure_dl,
                            sparse_dl,
                            self.has_injective_distinct,
                            &self.injective_distinct_specs,
                        );
                        continue;
                    }
                    // Non-convex arrangement refinement: the tentative
                    // arrangement round in the last `model_based_combination`
                    // refuted pair(s) the search never got to decide (no
                    // `(= x y)` atom existed).  Internalize those atoms and
                    // re-solve so CDCL decides the arrangement; a true
                    // polarity merges into EUF (congruence fires or the
                    // context refutes it), a false polarity prunes it.
                    // Ground arrangements are required even when the goal
                    // also contains quantifiers. Exhaustion is Unknown.
                    if !arrangement_pairs.is_empty() {
                        if !self.refine_arrangement_splits(manager, arrangement_pairs) {
                            self.model = None;
                            self.unsat_core = None;
                            return SolverResult::Unknown;
                        }
                        self.rebase_theory_state();
                        let zero_term = manager.mk_int(0);
                        theory_manager = TheoryManager::new(
                            manager,
                            &mut self.euf,
                            &mut self.arith,
                            &mut self.bv,
                            &mut self.diff,
                            &mut self.registered_theories,
                            &mut self.array_theory,
                            &self.bv_terms,
                            &self.var_to_constraint,
                            &self.var_to_parsed_arith,
                            &self.term_to_var,
                            &self.var_to_term,
                            &self.numarg_proxies,
                            &self.interface_const_pins,
                            zero_term,
                            &self.ite_result_terms,
                            &mut self.derived_reasons,
                            self.config.theory_mode,
                            &mut self.statistics,
                            self.check_theory_conflict_ceiling,
                            self.config.max_decisions,
                            self.config.max_bv_embedded_checks,
                            self.has_bv_arith_ops,
                            self.has_array_ops,
                            Some(&self.encoded_terms),
                            self.check_deadline,
                            self.logic.as_deref(),
                            pure_dl,
                            sparse_dl,
                            self.has_injective_distinct,
                            &self.injective_distinct_specs,
                        );
                        continue;
                    }

                    // If no quantifiers, we're done
                    if !self.has_quantifiers {
                        // Unified BV generation (Option A stage 1, `bv_unified`):
                        // adopt the main core's model for BV value reads, then
                        // refuse a `Sat` while late-minted BV atoms still lack
                        // their circuits – their semantics are enforced by
                        // *nothing* in this round.  Building the missing links
                        // adds base-scope clauses, so the next search round
                        // enforces them; a bounded round budget keeps a
                        // pathological minting source from looping forever
                        // (budget out ⇒ honest `Unknown`).
                        if self.bv_unified {
                            self.bv.adopt_model_snapshot(self.sat.model());
                            if self.bv.has_pending_unlinked() {
                                if bv_pending_rounds >= 8 {
                                    self.model = None;
                                    self.unsat_core = None;
                                    {
                                        return SolverResult::Unknown;
                                    }
                                }
                                bv_pending_rounds += 1;
                                let linked = self.link_pending_bv_atoms(manager);
                                if linked > 0 {
                                    self.sat.backtrack_to_root();
                                    self.euf.reset();
                                    self.arith.reset();
                                    self.reset_bv_theory_for_round();
                                    self.diff.reset();
                                    let zero_term = manager.mk_int(0);
                                    theory_manager = TheoryManager::new(
                                        manager,
                                        &mut self.euf,
                                        &mut self.arith,
                                        &mut self.bv,
                                        &mut self.diff,
                                        &mut self.registered_theories,
                                        &mut self.array_theory,
                                        &self.bv_terms,
                                        &self.var_to_constraint,
                                        &self.var_to_parsed_arith,
                                        &self.term_to_var,
                                        &self.var_to_term,
                                        &self.numarg_proxies,
                                        &self.interface_const_pins,
                                        zero_term,
                                        &self.ite_result_terms,
                                        &mut self.derived_reasons,
                                        self.config.theory_mode,
                                        &mut self.statistics,
                                        self.check_theory_conflict_ceiling,
                                        self.config.max_decisions,
                                        self.config.max_bv_embedded_checks,
                                        self.has_bv_arith_ops,
                                        self.has_array_ops,
                                        Some(&self.encoded_terms),
                                        self.check_deadline,
                                        self.logic.as_deref(),
                                        pure_dl,
                                        sparse_dl,
                                        self.has_injective_distinct,
                                        &self.injective_distinct_specs,
                                    );
                                    continue;
                                }
                                // Nothing was linkable: every pending atom is a
                                // shape `encode_bool_node` cannot define – the
                                // same shapes the lazy path's bit-blasters
                                // refuse, so today's architecture enforced
                                // them no more than we do.  Fall through.
                            }
                            #[cfg(debug_assertions)]
                            self.debug_verify_unified_circuits(manager);
                        }
                        self.build_model(manager);
                        if !self.deferred_eliminations.is_empty()
                            && let Some(model) = self.model.as_mut()
                        {
                            // Rewritten-only search: eliminated variables
                            // hold defaults until replayed from their
                            // definitions (without this, the refutes gate
                            // below compares an unreconstructed model
                            // against the original assertions and blocks
                            // into `Unknown` – the first deferred `sat`).
                            let elims = core::mem::take(&mut self.deferred_eliminations);
                            // `build_model` completed the eliminated
                            // variables with sort defaults (they carry no
                            // circuits in the rewritten-only core); clear
                            // those before the replay, whose
                            // skip-if-assigned would otherwise keep them.
                            for (var, _) in &elims {
                                model.remove(*var);
                            }
                            Self::bv_reconstruct_eliminations(model, &elims, manager);
                            self.deferred_eliminations = elims;
                        }
                        #[cfg(test)]
                        self.repair_paths_saw_model.push(self.model.is_some());
                        // ORDER (upstream #40): the repair paths below run
                        // *before* the `model_refutes_assertions` gate, which
                        // used to sit right here and bail out.
                        //
                        // Both repairs exist precisely to fix a candidate
                        // model that does not hold up – the case-split lemmas
                        // force the search to branch on a value the LP was
                        // free to collide, the array lemmas retract a
                        // `select` the candidate got wrong – so bailing out
                        // first made them unreachable for the very models
                        // they were written for.  Every gate they sit behind
                        // is unchanged; only the order is.
                        //
                        // `self.model` therefore stays *set* through both:
                        // `instantiate_array_axioms` reads it to decide which
                        // axiom instances the candidate already satisfies, and
                        // a `None` there is read as "nothing is satisfied",
                        // degenerating the round into eager instantiation of
                        // every candidate instance.  Clearing moved to the
                        // final `Unknown` exit below.
                        // Non-convex LIA refinement: an integer UF argument
                        // pinned to a small finite domain by arithmetic bounds is
                        // invisible to Nelson–Oppen equality sharing (the
                        // disjunction is never entailed case-by-case), so the
                        // CDCL core has no atom to branch on its value and a
                        // genuine `unsat` is wrongly reported `sat`.  Emit an
                        // explicit `(or (= t lo) … (= t hi))` lemma for each
                        // such term and re-solve.  See
                        // [`Solver::refine_int_case_split`].  Gated on the
                        // first solve being fast: the refinement re-solves the
                        // whole problem from scratch, so on a slow (hard)
                        // instance we skip it rather than blow the time budget.
                        // Co-located split refinement – the separation
                        // mechanism for the injective-map `distinct`
                        // encoding.  The last search round's final checks
                        // found interface pairs the e-graph holds apart that
                        // the arithmetic tableau co-locates: the candidate
                        // model is not yet honest, so before anything is
                        // declared `Sat`, give CDCL the arrangement lemmas it
                        // lacks.  One *valid trichotomy clause* per pair
                        // (`(= x y) ∨ x < y ∨ x > y`) is emitted – crucially
                        // including the strict disjuncts, which is what the
                        // bare `(= x y)` internalization of the DL-family
                        // channel below never added for these pairs: without
                        // it, a decided-false equality left arithmetic
                        // unaware of the disequality, the tableau re-co-located
                        // the pair in every later candidate, and the loop
                        // stalled into a sound `Unknown` (measured at n = 40
                        // free variables; the root cause is recorded in
                        // docs/studies/2026-09-distinct-theory-owned-sorts.md).
                        // With the clause, CDCL commits each arrangement
                        // monotonically: `=` true merges into EUF (congruence
                        // refutes or accepts), `=` false forces a strict
                        // disjunct and the tableau separates – permanently,
                        // because the clause persists across rounds.
                        if !colocated_split_pairs.is_empty()
                            && self.refine_colocated_splits(manager, colocated_split_pairs)
                        {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.array_theory,
                                &self.bv_terms,
                                &self.var_to_constraint,
                                &self.var_to_parsed_arith,
                                &self.term_to_var,
                                &self.var_to_term,
                                &self.numarg_proxies,
                                &self.interface_const_pins,
                                zero_term,
                                &self.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                &mut self.statistics,
                                self.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.has_bv_arith_ops,
                                self.has_array_ops,
                                Some(&self.encoded_terms),
                                self.check_deadline,
                                self.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.has_injective_distinct,
                                &self.injective_distinct_specs,
                            );
                            continue;
                        }

                        if self.refine_int_case_split(manager) {
                            // Re-solve with the freshly asserted case-split
                            // lemmas from a clean state.  `add_clause` left the
                            // SAT core at the candidate model's trail; the
                            // incremental theory solvers still hold that
                            // model's facts, which cannot be surgically undone
                            // (only level-scoped pops), so we drop the trail to
                            // root and reset the three theory solvers.  The fresh
                            // `TheoryManager` then re-drives them from scratch.
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.array_theory,
                                &self.bv_terms,
                                &self.var_to_constraint,
                                &self.var_to_parsed_arith,
                                &self.term_to_var,
                                &self.var_to_term,
                                &self.numarg_proxies,
                                &self.interface_const_pins,
                                zero_term,
                                &self.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                &mut self.statistics,
                                self.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.has_bv_arith_ops,
                                self.has_array_ops,
                                Some(&self.encoded_terms),
                                self.check_deadline,
                                self.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.has_injective_distinct,
                                &self.injective_distinct_specs,
                            );
                            continue;
                        }
                        // Care-graph equality atoms are now pre-encoded up front
                        // (see `pre_encode_care_graph_atoms`) so CDCL branches on
                        // the shared-term arrangement during the single search;
                        // no post-Sat restart is needed here.
                        // Final congruence honesty gate – the
                        // trajectory-independent closure of the non-convex
                        // Nelson-Oppen gap.  The arrangement round's coverage
                        // (caps, pair enumeration, model grouping) is a
                        // property of the trajectory that reached this
                        // candidate: a clause-DB perturbation can steer the
                        // search onto a candidate the round's coverage misses
                        // and reopen a false-SAT the round had closed (pete
                        // cxs-bp under trie-vivify).  This check fires on the
                        // gap itself: a model where one function's arguments
                        // map to equal values but results differ cannot be
                        // extended to a real interpretation, so the honest
                        // verdict is `Unknown` – placed AFTER the refinement
                        // chain (int case split, arrangement splits, array
                        // axioms) so the productive lemma paths get every
                        // candidate first; a pre-placement starved them and
                        // exploded wisas (256 blocking rounds without
                        // learning).
                        // Soundness gate: never return `Sat` for a model
                        // that provably violates an assertion (see
                        // `model_refutes_assertions`).  This backstops the SAT
                        // core: if it commits an inconsistent trail and
                        // reports a full assignment that falsifies a Boolean
                        // clause the theory layer cannot observe, we answer
                        // `Unknown` instead of a wrong `Sat`.
                        //
                        // Recomputed here, at the point of use, rather than
                        // hoisted above the repairs: neither repair mutates
                        // `self.model`, but computing it where it is consumed
                        // is what makes "recompute after every re-solve" fall
                        // out of the loop structure instead of being a rule
                        // to remember.
                        let refutation = self.model_refutation_kind(manager);
                        if refutation != model_eval::ModelRefutation::No {
                            // Bounded blocking (upstream #40): this one
                            // assignment did not hold up, which says nothing
                            // about the *next* one.  Exclude it and re-solve
                            // rather than concede on the first unlucky
                            // candidate.  See `model_blocking` for why the
                            // resulting clause is a search restriction rather
                            // than a lemma, and for the `Unsat` downgrade that
                            // pays for it.  (This fork removed the wall-clock
                            // refinement ceiling on principle, so the round
                            // budget is the only bound.)
                            if refutation == model_eval::ModelRefutation::Unrepresentable {
                                self.model_blocks_nongenuine =
                                    self.model_blocks_nongenuine.saturating_add(1);
                            }
                            if self.block_refuted_model_and_rebase() {
                                let zero_term = manager.mk_int(0);
                                theory_manager = TheoryManager::new(
                                    manager,
                                    &mut self.euf,
                                    &mut self.arith,
                                    &mut self.bv,
                                    &mut self.diff,
                                    &mut self.registered_theories,
                                    &mut self.array_theory,
                                    &self.bv_terms,
                                    &self.var_to_constraint,
                                    &self.var_to_parsed_arith,
                                    &self.term_to_var,
                                    &self.var_to_term,
                                    &self.numarg_proxies,
                                    &self.interface_const_pins,
                                    zero_term,
                                    &self.ite_result_terms,
                                    &mut self.derived_reasons,
                                    self.config.theory_mode,
                                    &mut self.statistics,
                                    self.check_theory_conflict_ceiling,
                                    self.config.max_decisions,
                                    self.config.max_bv_embedded_checks,
                                    self.has_bv_arith_ops,
                                    self.has_array_ops,
                                    Some(&self.encoded_terms),
                                    self.check_deadline,
                                    self.logic.as_deref(),
                                    pure_dl,
                                    sparse_dl,
                                    self.has_injective_distinct,
                                    &self.injective_distinct_specs,
                                );
                                continue;
                            }
                            // Nothing left to try: the budget is spent, the
                            // feature is off, or the assignment projects onto
                            // no mapped variable.  This is the exit that owns
                            // clearing the model (see the ORDER note above).
                            self.model = None;
                            self.unsat_core = None;
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        // Lazy congruence-gap repair – runs ONLY on a
                        // candidate the refutation gate already ACCEPTED
                        // (model_refutes passed): on goals the blocking path
                        // decides productively (`wisas/xs_8_13`), firing
                        // earlier hijacked that trajectory into a timeout;
                        // on goals where nothing committed is violated but
                        // two same-function applications carry equal-valued
                        // arguments and divergent results
                        // (`wisas/xs_22_42`), the gap is the only witness
                        // and the argument-pair care-split plus its
                        // trichotomy force the decision.
                        if self.repair_congruence_gap(manager) {
                            self.sat.backtrack_to_root();
                            self.euf.reset();
                            self.arith.reset();
                            self.reset_bv_theory_for_round();
                            self.diff.reset();
                            self.rebase_theory_state();
                            let zero_term = manager.mk_int(0);
                            theory_manager = TheoryManager::new(
                                manager,
                                &mut self.euf,
                                &mut self.arith,
                                &mut self.bv,
                                &mut self.diff,
                                &mut self.registered_theories,
                                &mut self.array_theory,
                                &self.bv_terms,
                                &self.var_to_constraint,
                                &self.var_to_parsed_arith,
                                &self.term_to_var,
                                &self.var_to_term,
                                &self.numarg_proxies,
                                &self.interface_const_pins,
                                zero_term,
                                &self.ite_result_terms,
                                &mut self.derived_reasons,
                                self.config.theory_mode,
                                &mut self.statistics,
                                self.check_theory_conflict_ceiling,
                                self.config.max_decisions,
                                self.config.max_bv_embedded_checks,
                                self.has_bv_arith_ops,
                                self.has_array_ops,
                                Some(&self.encoded_terms),
                                self.check_deadline,
                                self.logic.as_deref(),
                                pure_dl,
                                sparse_dl,
                                self.has_injective_distinct,
                                &self.injective_distinct_specs,
                            );
                            continue;
                        }

                        // Injective-distinct honesty driver (QF exit): the
                        // candidate model's own collisions are proposal
                        // material too – the final-check path can miss pairs
                        // whose final checks never re-ran after the last
                        // clauses landed.  With budget left, split them and
                        // re-solve; without it, answer `Unknown` – never
                        // print a colliding model as `Sat`.
                        // model's own collisions are proposal material too –
                        // the final-check path can miss pairs whose final checks
                        // never re-ran after the last clauses landed.  With
                        // budget left, split them and re-solve; without it, the
                        // honesty gate below answers `Unknown`.
                        {
                            let collisions = self.injective_distinct_collisions(manager);
                            if !collisions.is_empty() {
                                self.model = None;
                                if self.refine_colocated_splits(manager, collisions) {
                                    self.sat.backtrack_to_root();
                                    self.euf.reset();
                                    self.arith.reset();
                                    self.reset_bv_theory_for_round();
                                    self.diff.reset();
                                    let zero_term = manager.mk_int(0);
                                    theory_manager = TheoryManager::new(
                                        manager,
                                        &mut self.euf,
                                        &mut self.arith,
                                        &mut self.bv,
                                        &mut self.diff,
                                        &mut self.registered_theories,
                                        &mut self.array_theory,
                                        &self.bv_terms,
                                        &self.var_to_constraint,
                                        &self.var_to_parsed_arith,
                                        &self.term_to_var,
                                        &self.var_to_term,
                                        &self.numarg_proxies,
                                        &self.interface_const_pins,
                                        zero_term,
                                        &self.ite_result_terms,
                                        &mut self.derived_reasons,
                                        self.config.theory_mode,
                                        &mut self.statistics,
                                        self.check_theory_conflict_ceiling,
                                        self.config.max_decisions,
                                        self.config.max_bv_embedded_checks,
                                        self.has_bv_arith_ops,
                                        self.has_array_ops,
                                        Some(&self.encoded_terms),
                                        self.check_deadline,
                                        self.logic.as_deref(),
                                        pure_dl,
                                        sparse_dl,
                                        self.has_injective_distinct,
                                        &self.injective_distinct_specs,
                                    );
                                    continue;
                                }
                                self.certification_failure = Some(
                                "injective-distinct model collision: separation rounds exhausted"
                                    .into(),
                            );
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                        }
                        self.unsat_core = None;
                        self.debug_check_invariants("check_core: before returning sat");
                        return SolverResult::Sat;
                    }

                    // Build partial model for MBQI
                    self.build_model(manager);
                    // Lazy ite-congruence repair: the final model may
                    // collide two ite abstractions' triples while keeping
                    // their result values apart (the UCLID-pred wrong-model
                    // shape).  The repair asserts the tautological
                    // congruence lemma for exactly those pairs; when it
                    // fires the candidate is not final - re-solve.

                    // Certified `sat`: for the fragments `mbqi::model_certify`
                    // covers, a *total* interpretation of every symbol can be
                    // constructed from this candidate model and checked
                    // against every assertion – quantified ones included, over
                    // their whole infinite domain.  When that check passes we
                    // hold a model in the ordinary semantic sense, so `sat`
                    // follows outright and MBQI has nothing left to add.  When
                    // it does not, nothing changes: the certifier declines and
                    // the instantiation loop below runs exactly as before.
                    if self.certify_quantified_sat(manager)
                        && !self.downgrade_if_injective_model_dishonest(manager)
                    {
                        self.unsat_core = None;
                        self.debug_check_invariants(
                            "check_core: before returning sat (certified model)",
                        );
                        return SolverResult::Sat;
                    }

                    // Run MBQI to check quantified formulas
                    let model_assignments = self
                        .model
                        .as_ref()
                        .map(|m| m.assignments().clone())
                        .unwrap_or_default();

                    // Refresh boundary-quantifier activity: a guard the SAT
                    // core committed FALSE makes the quantifier vacuously
                    // satisfied in this candidate model, so the round skips
                    // its counterexample search (its guarded instances are
                    // inert under `!q` anyway).
                    {
                        let mut inactive: FxHashSet<TermId> = FxHashSet::default();
                        for idx in 0..self.mbqi.num_quantifiers() {
                            if let Some(q) = self.mbqi.quantifier_at(idx)
                                && let Some(g) = q.guard
                            {
                                // The guard literal is committed FALSE when
                                // the variable's value contradicts the
                                // literal's sign.
                                let var_value = self.sat.model_value(g.var());
                                let lit_true = if g.is_pos() {
                                    var_value == nixie_sat::LBool::True
                                } else {
                                    var_value == nixie_sat::LBool::False
                                };
                                if !lit_true {
                                    inactive.insert(q.term);
                                }
                            }
                        }
                        self.mbqi.sync_guard_commitments(&inactive);
                    }

                    let mbqi_result = self.mbqi.check_with_model(&model_assignments, manager);
                    // A/B work unit (the rbt-class MBQI phase is otherwise
                    // unreachable at fixed conflict/decision budgets –
                    // scan #2's measurement dead-end): an explicitly armed
                    // round limit ends the solve with an honest Unknown the
                    // moment MBQI reports it exhausted.  The default
                    // `max_rounds` cap (unset flag) keeps the historical
                    // soft semantics – MBQI goes inert, search continues.
                    if matches!(mbqi_result, MBQIResult::Unknown)
                        && self.mbqi.hard_stop_when_exhausted()
                        && self.mbqi.round_limit_reached()
                    {
                        if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                            tracing::debug!(
                                "[mbqi-limit] stop: rounds={} max_hard={}",
                                self.mbqi.rounds_consumed(),
                                self.mbqi.hard_stop_when_exhausted()
                            );
                        }
                        return SolverResult::Unknown;
                    }
                    // Constructor/hint tables own these quantifiers'
                    // defining role this round: suspend their E-matching
                    // (a trigger match at a compound term mints the next
                    // compound level – the chase the tables exist to
                    // kill – while the table plus its semantic-domain
                    // pins already cover every relevant tuple).
                    for &q in self.mbqi.active_table_quantifiers() {
                        self.ematch_engine.suspend_quantifier(q);
                    }
                    // Model-repair blocking clauses (Z3's
                    // `add_blocking_clause` analogue): each clause excludes
                    // one value arrangement that demonstrably fails a
                    // quantifier – the duplicate falsifier's supporting
                    // commitments, which the evaluation consumed through
                    // ground-model pins only (see
                    // `MinedFalsifier::fully_pinned`).  Emitting the clause
                    // here forces the next candidate model to differ in at
                    // least one commitment: either produce the witness a
                    // committed-false dodge claims, or flip the commitment.
                    //
                    // Soundness: the falsification is a function of the
                    // recorded commitments alone, so any model agreeing
                    // with all of them also fails the (asserted) quantifier
                    // – the clause excludes only non-solutions.  A
                    // commitment whose atom the ground solver never
                    // internalized drops the *whole* clause (skipping it
                    // instead would strengthen the clause into a claim the
                    // commitments never made).
                    for commitments in self.mbqi.take_model_repair_clauses() {
                        let mut lits: Vec<Lit> = Vec::with_capacity(commitments.len());
                        let mut complete = true;
                        for (atom, value) in commitments {
                            let Some(&var) = self.term_to_var.get(&atom) else {
                                complete = false;
                                break;
                            };
                            // Block `atom = value`: contribute the literal
                            // that disagrees with the committed value.
                            let value_true = manager
                                .get(value)
                                .is_some_and(|t| matches!(t.kind, TermKind::True));
                            let lit = if value_true {
                                Lit::neg(var)
                            } else {
                                Lit::pos(var)
                            };
                            lits.push(lit);
                        }
                        if complete && !lits.is_empty() {
                            self.sat.add_clause(lits);
                        }
                    }
                    if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                        let tag = self.debug_tag.unwrap_or("");
                        let desc = match &mbqi_result {
                            MBQIResult::NoQuantifiers => "NoQuantifiers".to_string(),
                            MBQIResult::Satisfied => "Satisfied".to_string(),
                            MBQIResult::NewInstantiations(v) => {
                                let mut reasons = String::new();
                                if crate::env::get_os("NIXIE_DEBUG_MC").is_some() {
                                    let mut counts: FxHashMap<&str, usize> = FxHashMap::default();
                                    for inst in v {
                                        *counts
                                            .entry(match inst.reason {
                                                InstantiationReason::ModelBased => "model",
                                                InstantiationReason::EMatching => "ematch",
                                                InstantiationReason::Conflict => "conflict",
                                                InstantiationReason::Enumerative => "enum",
                                                InstantiationReason::User => "user",
                                                InstantiationReason::Theory => "theory",
                                            })
                                            .or_default() += 1;
                                    }
                                    for (k, c) in &counts {
                                        reasons.push_str(&format!(" {k}x{c}"));
                                    }
                                }
                                format!("NewInstantiations({}){reasons}", v.len())
                            }
                            MBQIResult::Conflict { .. } => "Conflict".to_string(),
                            MBQIResult::InstantiationLimit => "InstantiationLimit".to_string(),
                            MBQIResult::Unknown => "Unknown".to_string(),
                        };
                        tracing::debug!(
                            "[qround{tag}] iter={mbqi_iteration} result={desc} mc_declined={:?}",
                            self.mbqi.model_checker_last_decline()
                        );
                    }
                    match mbqi_result {
                        MBQIResult::NoQuantifiers => {
                            if self.downgrade_if_injective_model_dishonest(manager) {
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            self.unsat_core = None;
                            self.debug_check_invariants(
                                "check_core: before returning sat (no quantifiers)",
                            );
                            // Honesty gate (soundness): "no quantifiers
                            // registered" is only "no quantifiers in the
                            // goal" when nothing was left unowned.  A
                            // quantifier behind a polarity boundary is a free
                            // Boolean to the ground layer (the `not exists`
                            // false-`sat` shape), so an unowned quantifier
                            // with an empty registry must be independently
                            // certified before `sat` may be printed.
                            if self.unowned_quantifier_seen && !self.certify_quantified_sat(manager)
                            {
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            return SolverResult::Sat;
                        }
                        MBQIResult::Satisfied => {
                            // All quantifiers satisfied by the current model.
                            if self.downgrade_if_injective_model_dishonest(manager) {
                                if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                                    tracing::debug!(
                                        "[qround] Satisfied downgraded: injective-dishonest"
                                    );
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            self.unsat_core = None;
                            self.debug_check_invariants(
                                "check_core: before returning sat (mbqi fixpoint)",
                            );
                            // Honesty gate (soundness): `Satisfied` certifies
                            // the *registered* quantifiers only.  A quantifier
                            // behind a polarity boundary is a free Boolean and
                            // was never checked, so the whole assertion set
                            // must be certified against the candidate model
                            // before `sat` may be printed (funcprobs/U48
                            // false-`sat`: `f(x)=0` satisfied, `not (forall
                            // ...)` forgotten).
                            if self.unowned_quantifier_seen && !self.certify_quantified_sat(manager)
                            {
                                if crate::env::get_os("NIXIE_DEBUG_QROUNDS").is_some() {
                                    tracing::debug!(
                                        "[qround] Satisfied downgraded: unowned quantifier uncertified"
                                    );
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            return SolverResult::Sat;
                        }
                        MBQIResult::InstantiationLimit => {
                            // Too many instantiations - return unknown
                            {
                                return SolverResult::Unknown;
                            }
                        }
                        MBQIResult::Conflict {
                            quantifier: _,
                            reason,
                        } => {
                            // Turn the reason into a blocking clause – but only
                            // if *every* reason term names a literal.  Skipping
                            // the ones that do not would not weaken the clause,
                            // it would strengthen it into a claim the reason
                            // never made: that the surviving literals alone are
                            // contradictory.  When the reason cannot be
                            // expressed we add nothing and let the bounded MBQI
                            // loop run out, which costs a round rather than
                            // correctness.
                            let lits: Option<Vec<Lit>> = reason
                                .iter()
                                .map(|&t| self.term_to_var.get(&t).map(|&v| Lit::neg(v)))
                                .collect();
                            if let Some(lits) = lits
                                && !lits.is_empty()
                            {
                                self.sat.add_clause(lits);
                            }
                            // Continue loop
                        }
                        MBQIResult::NewInstantiations(instantiations) => {
                            // Collect ground sub-terms (especially Skolem
                            // applications) from instantiation results so they
                            // become MBQI candidates in subsequent rounds.
                            for inst in &instantiations {
                                self.collect_ground_candidates_from_term(inst.result, manager);
                            }

                            // Collect domain/disequality info for pigeonhole
                            let mut ph_domains: FxHashMap<TermId, (i64, i64)> =
                                FxHashMap::default();
                            let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();

                            // Add instantiation lemmas
                            for mut inst in instantiations {
                                inst.result = self.prepare_ground_instance(
                                    inst.result,
                                    self.mbqi.guard_of(inst.quantifier).is_some(),
                                    manager,
                                );
                                // Scan for pigeonhole patterns (recurses into Implies)
                                if self.mbqi.guard_of(inst.quantifier).is_none() {
                                    self.scan_for_pigeonhole(
                                        inst.result,
                                        manager,
                                        &mut ph_domains,
                                        &mut ph_diseqs,
                                    );
                                }
                                self.register_ground_instance_root(inst.result, manager);
                                let lit = self.encode(inst.result, manager);
                                // A *boundary* quantifier's instance is only
                                // valid under its own meaning: `q -> body[t]`
                                // for `q = forall x. body`.  Emit the guarded
                                // clause; spine-registered quantifiers have
                                // no guard and keep the unit clause.
                                let clause: Vec<Lit> = match self.mbqi.guard_of(inst.quantifier) {
                                    Some(g) => vec![g.negate(), lit],
                                    None => vec![lit],
                                };
                                let ok = self.sat.add_clause(clause);
                                let _ = ok;
                                self.add_arith_diseq_split(inst.result, manager);
                                self.add_arith_eq_trichotomy(inst.result, manager);
                                if self.mbqi.guard_of(inst.quantifier).is_none() {
                                    self.add_int_domain_clauses(inst.result, manager);
                                }
                            }
                            // Instantiation results can introduce fresh
                            // div/mod terms (the symbolic linear-witness
                            // lemmas build `(R - L) div a`).  Encoding them
                            // interns the terms, but the defining axioms
                            // only land when the outer refinement loop
                            // re-runs `instantiate_arith_axioms` -- which
                            // may be after the rounds that needed them.
                            // Axiomatize now: the pass is idempotent
                            // (already-defined terms are skipped), and the
                            // div identity rows are what let the equality
                            // machinery discharge the witness lemma instead
                            // of churning branch-and-bound on it.
                            self.instantiate_arith_axioms(manager);
                            // Add pigeonhole exclusion clauses
                            if !ph_diseqs.is_empty() && !ph_domains.is_empty() {
                                self.add_pigeonhole_exclusions_from(
                                    &ph_domains,
                                    &ph_diseqs,
                                    manager,
                                );
                            }

                            // E-matching phase: find additional instantiations via trigger patterns
                            let ematch_lemmas =
                                self.ematch_engine.match_round(manager).unwrap_or_default();
                            let mut new_clauses_added = 0usize;
                            let mut ematch_unsat = false;
                            for lemma in ematch_lemmas {
                                let lemma = self.prepare_ground_instance(lemma, false, manager);
                                let lit = self.encode(lemma, manager);
                                if self.sat.add_clause([lit]) {
                                    new_clauses_added += 1;
                                } else {
                                    ematch_unsat = true;
                                    break;
                                }
                            }
                            if ematch_unsat || new_clauses_added > 0 {
                                // SAT solver will process newly added clauses on next iteration
                            }
                            // Continue loop
                        }
                        MBQIResult::Unknown => {
                            // Some evaluations produced symbolic residuals.
                            // Generate blind instantiations (simplified) once
                            // to seed the solver with ground lemmas for array
                            // theory reasoning (pigeonhole, bounds, etc.).
                            if !self.mbqi.blind_tried() {
                                self.mbqi.mark_blind_tried();
                                // Clear dedup cache so that blind instantiations with
                                // corrected substitution results are not filtered out
                                // as duplicates of earlier (broken) engine results.
                                self.mbqi.clear_dedup_cache();
                                let blind = self.mbqi.generate_blind_instantiations(manager);
                                let mut ph_domains: FxHashMap<TermId, (i64, i64)> =
                                    FxHashMap::default();
                                let mut ph_diseqs: Vec<(TermId, TermId)> = Vec::new();
                                for mut inst in blind {
                                    inst.result = self.prepare_ground_instance(
                                        inst.result,
                                        self.mbqi.guard_of(inst.quantifier).is_some(),
                                        manager,
                                    );
                                    // Track domains and disequalities for pigeonhole
                                    let _ = manager.get(inst.result);
                                    if self.mbqi.guard_of(inst.quantifier).is_none() {
                                        self.scan_for_pigeonhole(
                                            inst.result,
                                            manager,
                                            &mut ph_domains,
                                            &mut ph_diseqs,
                                        );
                                    }
                                    self.register_ground_instance_root(inst.result, manager);
                                    let lit = self.encode(inst.result, manager);
                                    let clause: Vec<Lit> = match self.mbqi.guard_of(inst.quantifier)
                                    {
                                        Some(g) => vec![g.negate(), lit],
                                        None => vec![lit],
                                    };
                                    let _ = self.sat.add_clause(clause);
                                    self.add_arith_diseq_split(inst.result, manager);
                                    self.add_arith_eq_trichotomy(inst.result, manager);
                                    if self.mbqi.guard_of(inst.quantifier).is_none() {
                                        self.add_int_domain_clauses(inst.result, manager);
                                    }
                                }
                                // Add pigeonhole exclusion clauses directly
                                // from the collected domains and disequalities.
                                self.add_pigeonhole_exclusions_from(
                                    &ph_domains,
                                    &ph_diseqs,
                                    manager,
                                );
                            }
                            // After 2 Unknown rounds, try finite instantiation:
                            // for quantifiers with bounded integer guards like
                            // (i >= 0 && i <= 3), enumerate all values and add
                            // ground instances directly.
                            if mbqi_iteration == 2 {
                                let finite_insts =
                                    self.mbqi.generate_finite_domain_instantiations(manager);
                                if !finite_insts.is_empty() {
                                    let mut ph_d: FxHashMap<TermId, (i64, i64)> =
                                        FxHashMap::default();
                                    let mut ph_q: Vec<(TermId, TermId)> = Vec::new();
                                    for inst in &finite_insts {
                                        let simplified =
                                            self.mbqi.deep_simplify(inst.result, manager);
                                        let simplified = self.prepare_ground_instance(
                                            simplified,
                                            self.mbqi.guard_of(inst.quantifier).is_some(),
                                            manager,
                                        );
                                        // Skip tautologies
                                        if manager
                                            .get(simplified)
                                            .is_some_and(|t| matches!(t.kind, TermKind::True))
                                        {
                                            continue;
                                        }
                                        if self.mbqi.guard_of(inst.quantifier).is_none() {
                                            self.scan_for_pigeonhole(
                                                simplified, manager, &mut ph_d, &mut ph_q,
                                            );
                                        }
                                        self.register_ground_instance_root(simplified, manager);
                                        let lit = self.encode(simplified, manager);
                                        let clause = match self.mbqi.guard_of(inst.quantifier) {
                                            Some(g) => vec![g.negate(), lit],
                                            None => vec![lit],
                                        };
                                        let _ = self.sat.add_clause(clause);
                                        self.add_arith_diseq_split(simplified, manager);
                                        if self.mbqi.guard_of(inst.quantifier).is_none() {
                                            self.add_int_domain_clauses(simplified, manager);
                                        }
                                    }
                                    if !ph_q.is_empty() && !ph_d.is_empty() {
                                        self.add_pigeonhole_exclusions_from(&ph_d, &ph_q, manager);
                                    }
                                }
                            }
                            if unproductive_mbqi_streak >= 10 {
                                // After exhausting blind and finite domain
                                // instantiation attempts, MBQI still could not
                                // *verify* that the candidate model satisfies
                                // every quantifier (each round returned
                                // `Unknown`, i.e. symbolic residuals remained).
                                //
                                // Blindly returning Sat here would be unsound:
                                // any UNSAT quantified formula whose refutation
                                // needs an instantiation outside the enumerated
                                // candidates would be wrongly declared
                                // satisfiable.  Z3 returns `unknown` in exactly
                                // this situation.
                                //
                                // (A streak of 10 unproductive rounds, not a
                                // total: a flat total either abandoned
                                // converging goals mid-run or taxed every
                                // re-check with the full budget.)
                                //
                                // We may still soundly answer Sat in one case:
                                // when every quantifier is *trivially valid* –
                                // its body simplifies to `True` in every model
                                // (e.g. `forall x. f(x) = f(x)`).  Such
                                // quantifiers add no constraint, so the model the
                                // SAT/theory layer already found satisfies the
                                // whole formula.  Otherwise the honest answer is
                                // Unknown – never fabricate Sat for an unverified
                                // quantifier.
                                self.unsat_core = None;
                                if self.quantifiers_trivially_valid(manager) {
                                    self.build_model(manager);
                                    self.debug_check_invariants(
                                        "check_core: before returning sat (trivially valid)",
                                    );
                                    return SolverResult::Sat;
                                }
                                {
                                    return SolverResult::Unknown;
                                }
                            }
                            // Continue MBQI loop
                        }
                    }

                    // A productive round resets the bail streak.
                    // (`total_instantiations` is the monotone counter the
                    // MBQI engine maintains – using it instead of matching
                    // the moved `mbqi_result` avoids the partial-move.)
                    let produced_any = self.mbqi.stats().total_instantiations > insts_before;
                    if produced_any {
                        unproductive_mbqi_streak = 0;
                    } else {
                        unproductive_mbqi_streak += 1;
                    }
                    insts_before = self.mbqi.stats().total_instantiations;
                    mbqi_iteration += 1;
                    #[cfg(test)]
                    {
                        self.mbqi_round_clauses.push(self.sat.num_clauses());
                    }
                    if mbqi_iteration >= max_mbqi_iterations {
                        {
                            return SolverResult::Unknown;
                        }
                    }

                    // MBQI round boundary: this round encoded fresh
                    // instantiation / e-matching lemmas through `encode`, each
                    // of which may allocate SAT variables and extend the
                    // Tseitin memo.  Check before the next round consumes them.
                    // Fresh ground instances need datatype semantics before
                    // the next candidate can be accepted.
                    self.instantiate_dt_axioms(manager);
                    self.debug_check_invariants("check_core: mbqi round boundary");

                    // Seam 2 of 2: rebuild the theory solvers before the next
                    // round searches.
                    //
                    // The round that just finished ended `Sat`, so it never
                    // backtracked and left one theory scope open per decision it
                    // took, holding that branch's facts.  The lemmas encoded
                    // just above exist to *retract* that very branch, and the
                    // fresh manager below would assert their consequences on top
                    // of the facts they contradict – in scopes it cannot reach,
                    // because it numbers its own `level_stack` from zero.  That
                    // is the task-#26 false `unsat`.
                    //
                    // What the next round is entitled to survives untouched: the
                    // ground assertions and every kept instantiation / e-matching
                    // lemma live in the SAT clause database with their unit
                    // consequences committed at the root, and the replay below
                    // re-derives the theory state from exactly those.  Nothing is
                    // re-encoded, so no clause is duplicated.
                    self.rebase_theory_state();
                    // Interface repair for instantiation lemmas: a compound
                    // *linear* arithmetic term that appears only as a UF
                    // argument (the `(f3 f4 (+ f6 (- f5 f6)))` shape the
                    // e-matching/MBQI lemmas mint freely) is invisible to the
                    // arithmetic solver unless something purifies it – and
                    // `purify_numeric_uf_args` deliberately skips functions
                    // under quantifiers.  Without an arith variable, the
                    // Nelson-Oppen model-equal probe can never pair it with
                    // the equal-valued argument it collapses onto, congruence
                    // `f(.. x ..) = f(.. y ..)` never fires, and a refutable
                    // ground combination is accepted round after round (the
                    // UFLRA FFT false-loop class).  Internalize each such
                    // argument with its *definitional* row – a tautology that
                    // only names the fresh variable, constraining nothing.
                    // (Same no-UF skip as the base-scope site: with no
                    // uninterpreted functions the repair walk is provably
                    // empty.  Quantified goals mint UF-shaped lemmas only
                    // when the goal itself carries uninterpreted functions.)
                    let round_goal_has_uf = self
                        .last_features
                        .get_or_insert_with(|| StaticFeatures::collect(manager, &self.assertions))
                        .has_uf();
                    if round_goal_has_uf {
                        self.intern_compound_uf_args_into_arith(manager);
                    }
                    let zero_term = manager.mk_int(0);
                    theory_manager = TheoryManager::new(
                        manager,
                        &mut self.euf,
                        &mut self.arith,
                        &mut self.bv,
                        &mut self.diff,
                        &mut self.registered_theories,
                        &mut self.array_theory,
                        &self.bv_terms,
                        &self.var_to_constraint,
                        &self.var_to_parsed_arith,
                        &self.term_to_var,
                        &self.var_to_term,
                        &self.numarg_proxies,
                        &self.interface_const_pins,
                        zero_term,
                        &self.ite_result_terms,
                        &mut self.derived_reasons,
                        self.config.theory_mode,
                        &mut self.statistics,
                        self.check_theory_conflict_ceiling,
                        self.config.max_decisions,
                        self.config.max_bv_embedded_checks,
                        self.has_bv_arith_ops,
                        self.has_array_ops,
                        Some(&self.encoded_terms),
                        self.check_deadline,
                        self.logic.as_deref(),
                        pure_dl,
                        sparse_dl,
                        self.has_injective_distinct,
                        &self.injective_distinct_specs,
                    );
                }
            }
        }
    }

    /// Check satisfiability under assumptions
    /// Assumptions are temporary constraints that don't modify the assertion stack
    ///
    /// # Why the verdict survives the internal `pop`
    ///
    /// The assumption scope is realised as `push` / `assert` / `check` / `pop`,
    /// and [`Self::pop`] discards the results of the last check (see the private
    /// `Solver::invalidate_results`).  That rule is right for a *user* `pop`,
    /// which replaces the assertion stack, and wrong here: SMT-LIB 2.6 leaves
    /// `check-sat-assuming` in `sat` / `unsat` mode, so a following
    /// `(get-value ...)` / `(get-model)` must still read this check's model.
    ///
    /// Carrying the model across is sound because the assumption scope is a
    /// strict *extension* of the assertion stack: a model of
    /// `assertions ∧ assumptions` satisfies `assertions`, which is exactly the
    /// stack that survives the `pop`.
    ///
    /// The unsat core is carried under one condition, which is a soundness
    /// condition and not merely a bounds check.  With `:produce-unsat-cores` on
    /// every assumption is itself a tracked assertion, and `build_unsat_core`
    /// lists *every* tracked assertion – so a core computed here names an
    /// assumption index whenever any assumption was in play.  Such an index is
    /// past the end of the post-`pop` `assertions` vector: it dangles, exactly
    /// the failure the rule exists to prevent, and `invariants::check_unsat_core`
    /// rejects it.  Conversely a core that survives the range check is one that
    /// named no assumption at all, which makes it a core of the surviving stack.
    /// So: keep it when every index still resolves, drop it otherwise – and
    /// `(get-unsat-core)` then answers the standard "not available" error rather
    /// than a set that is not unsatisfiable on its own.
    ///
    /// The proof is deliberately *not* carried.  A refutation of
    /// `assertions ∧ assumptions` is not a refutation of `assertions`, so
    /// letting `(get-proof)` report it would be the same error the unsat-core
    /// condition above rules out, minus the index that makes it detectable.
    pub fn check_with_assumptions(
        &mut self,
        assumptions: &[TermId],
        manager: &mut TermManager,
    ) -> SolverResult {
        // Save current state
        self.push();

        // Assert all assumptions
        for &assumption in assumptions {
            self.assert(assumption, manager);
        }

        // Check satisfiability
        let result = self.check(manager);

        // Take the verdict out before the `pop` drops it, then restore it (see
        // the doc comment for why each half is or is not allowed to survive).
        let model = self.model.take();
        let unsat_core = self.unsat_core.take();
        let certification_failure = self.certification_failure.take();

        // Restore state
        self.pop();

        self.model = model;
        self.certification_failure = certification_failure;
        let num_assertions = self.assertions.len() as u32;
        self.unsat_core =
            unsat_core.filter(|core| core.indices.iter().all(|&i| i < num_assertions));
        self.debug_check_invariants("after check_with_assumptions");

        result
    }

    /// Whether a complete interpretation satisfying *every* assertion can be
    /// built from the current candidate model and verified.
    ///
    /// This is the honest route from "the ground search is satisfied" to `sat`
    /// on a quantified goal: [`crate::mbqi::model_certify::certify`] answers
    /// `true` only with a total interpretation in hand that it has checked
    /// against every assertion, quantifiers included, over the whole of their
    /// domain.  A `false` answer claims nothing and leaves the caller's
    /// existing behaviour – ultimately `unknown` – in place.
    pub(crate) fn completed_publication_candidate(
        &self,
    ) -> Option<&crate::mbqi::model_completion::CompletedModel> {
        self.mbqi.publication_candidate.as_ref()
    }

    fn certify_quantified_sat(&mut self, manager: &TermManager) -> bool {
        let Some(model) = self.model.as_ref() else {
            return false;
        };
        let assignments = model.assignments().clone();
        crate::mbqi::model_certify::certify(&self.assertions, &assignments, manager)
    }

    /// Sound sufficient check used only at the MBQI incompleteness fallback.
    ///
    /// Returns `true` iff every assertion that carries a quantifier is
    /// *trivially valid* – i.e. it simplifies to `True` in every model.  In
    /// that case the quantifiers add no constraint and the model already found
    /// by the SAT/theory layer satisfies the whole formula, so answering `Sat`
    /// is sound.  Any quantified assertion we cannot prove trivially valid
    /// makes this return `false`, so the solver conservatively answers
    /// `Unknown` instead of fabricating an unverified `Sat`.
    fn quantifiers_trivially_valid(&mut self, manager: &mut TermManager) -> bool {
        let assertions = self.assertions.clone();
        for assertion in assertions {
            // Quantifier-free assertions are already satisfied by the model the
            // SAT/theory search produced (that is why we reached the Sat
            // branch); only quantified assertions need a validity proof.
            if nixie_core::tactic::contains_quantifier(assertion, manager)
                && !self.term_is_valid(assertion, manager)
            {
                return false;
            }
        }
        true
    }

    /// Returns `true` only when `term` is *valid* (True in every model).
    ///
    /// This is a sound (never over-claiming) syntactic check: a term is valid
    /// when it simplifies to `True`, when it is `forall x. body` with a valid
    /// body, or when it is a conjunction of valid terms.  Every other shape –
    /// including a universal whose body is merely satisfiable – yields `false`.
    fn term_is_valid(&mut self, term: TermId, manager: &mut TermManager) -> bool {
        let simplified = self.mbqi.deep_simplify(term, manager);
        match manager.get(simplified).map(|t| t.kind.clone()) {
            Some(TermKind::True) => true,
            Some(TermKind::Forall { body, .. }) => self.term_is_valid(body, manager),
            Some(TermKind::And(args)) => args.iter().all(|&conj| self.term_is_valid(conj, manager)),
            _ => false,
        }
    }

    /// Check satisfiability (pure SAT, no theory integration)
    /// Useful for benchmarking or when theories are not needed
    pub fn check_sat_only(&mut self, manager: &mut TermManager) -> SolverResult {
        if sequence::contains(&self.certificate_assertions, manager) {
            return self.check(manager);
        }
        if self.user_state.active() {
            return self.check(manager);
        }
        self.user_state.closed = true;
        self.begin_check_budget();
        // Trivial verdicts first, mirroring `check_core`: an asserted `False`
        // never reaches the SAT core as a clause (`assert` records the flag
        // and returns), so solving the clause set alone would miss it and
        // report a wrong `Sat` for e.g. `{false}`.
        if self.has_false_assertion {
            return self.certify_result(SolverResult::Unsat, manager);
        }
        if self.assertions.is_empty() && !self.user_state.active() {
            self.model = Some(Model::new());
            return self.certify_result(SolverResult::Sat, manager);
        }
        // Honesty gate (soundness): an assertion the encoder refused because
        // it nests deeper than `ENCODE_DEPTH_LIMIT` contributed *no clauses at
        // all*, so even the pure-SAT view of the problem is incomplete – a
        // verdict over the remaining clauses would be a guess about a formula
        // this solver never saw.  Same rule as `check_core`'s top gate.
        if self.encode_depth_exceeded {
            {
                return SolverResult::Unknown;
            }
        }

        let raw_result = match self.sat.solve() {
            SatResult::Sat => {
                self.build_model(manager);
                SolverResult::Sat
            }
            SatResult::Unsat => {
                // Model-blocking clauses are a search restriction, not
                // lemmas: an Unsat over a restricted database is not `unsat`
                // (see `model_blocking`; upstream #40).
                if self.blocking_clauses_present() {
                    self.model = None;
                    self.unsat_core = None;
                    return SolverResult::Unknown;
                }
                SolverResult::Unsat
            }
            SatResult::Unknown => SolverResult::Unknown,
        };
        self.certify_result(raw_result, manager)
    }

    /// Build the model after SAT solving, which can be used to efficiently extract minimal unsat cores
    pub fn enable_assumption_based_cores(&mut self) {
        self.produce_unsat_cores = true;
        // Assumption variables would be created during assertion
        // to enable fine-grained core extraction
    }

    /// Minimize an unsat core using greedy deletion
    /// This creates a minimal (but not necessarily minimum) unsatisfiable subset
    pub fn minimize_unsat_core(&mut self, manager: &mut TermManager) -> Option<UnsatCore> {
        if !self.produce_unsat_cores {
            return None;
        }

        // Get the current unsat core
        let core = self.unsat_core.clone()?;
        if core.is_empty() {
            return Some(core);
        }

        // Extract the assertions in the core
        let core_assertions: Option<Vec<_>> = core
            .indices
            .iter()
            .map(|&idx| {
                let assertion = *self.assertions.get(idx as usize)?;
                let name = self
                    .named_assertions
                    .iter()
                    .find(|na| na.index == idx)
                    .and_then(|na| na.name.clone());
                Some((idx, assertion, name))
            })
            .collect();

        let Some(mut core_assertions) = core_assertions else {
            // Refuse a stale or malformed artifact; never index past the
            // current scope or expose it via the caller's raw-core fallback.
            self.unsat_core = None;
            return None;
        };

        // Try to remove each assertion one by one
        let mut i = 0;
        while i < core_assertions.len() {
            // Create a temporary solver with all assertions except the i-th one
            let mut temp_solver = Solver::new();
            temp_solver.set_logic(self.logic.as_deref().unwrap_or("ALL"));

            // Add all assertions except the i-th one
            for (j, &(_, assertion, _)) in core_assertions.iter().enumerate() {
                if i != j {
                    temp_solver.assert(assertion, manager);
                }
            }

            // Check if still unsat
            if temp_solver.check(manager) == SolverResult::Unsat {
                // Still unsat without this assertion - remove it
                core_assertions.remove(i);
                // Don't increment i, check the next element which is now at position i
            } else {
                // This assertion is needed
                i += 1;
            }
        }

        // Build the minimized core
        let mut minimized = UnsatCore::new();
        for (idx, _, name) in core_assertions {
            minimized.indices.push(idx);
            if let Some(n) = name {
                minimized.names.push(n);
            }
        }

        Some(minimized)
    }

    /// The algebraic side-channel (see the field doc). Consulted by the
    /// model renderer before the ordinary `Model`; empty = not in play.
    #[must_use]
    pub fn nl_algebraic_values(
        &self,
    ) -> &FxHashMap<TermId, nixie_theories::nl_witness::NlWitnessValue> {
        &self.nl_algebraic_values
    }

    /// One constant's exact algebraic value, if the side-channel pins it.
    #[must_use]
    pub fn nl_algebraic_value(
        &self,
        term: TermId,
    ) -> Option<&nixie_theories::nl_witness::NlWitnessValue> {
        self.nl_algebraic_values.get(&term)
    }

    /// Get the model (if sat)
    #[must_use]
    pub fn model(&self) -> Option<&Model> {
        self.model.as_ref()
    }

    /// Congruence-closed function-application entries from the EUF solver for
    /// the given function symbol id (crate-internal use only).
    ///
    /// Each entry's argument and result classes have already been canonicalized
    /// through the union-find, so callers building a `FuncInterp` get congruence
    /// applied for free (e.g. `f(a)` and `f(b)` collapse when `a = b`).  The
    /// `func_id` is the EUF function symbol id, which for an `Apply` term is the
    /// underlying value of the function-name `Spur` (`spur.into_inner().get()`).
    #[must_use]
    pub(crate) fn euf_function_entries(
        &self,
        func_id: u32,
    ) -> Vec<nixie_theories::euf::FuncAppEntry> {
        self.model_euf().function_application_entries(func_id)
    }

    /// The member lists of every congruence class of the E-graph state the
    /// model reads, built in one pass. Every entry of
    /// [`euf_function_entries`](Self::euf_function_entries) names its
    /// classes by the representatives this snapshot is indexed by, so one
    /// snapshot serves all the functions a model reading asks for.
    pub(crate) fn euf_class_members(&self) -> nixie_theories::euf::ClassMembers {
        self.model_euf().class_member_snapshot()
    }

    fn model_euf(&self) -> &EufSolver {
        self.model_euf_snapshot.as_deref().unwrap_or(&self.euf)
    }

    pub(crate) fn euf_class_terms(&self, term: TermId) -> Vec<TermId> {
        let euf = self.model_euf();
        let Some(node) = euf.term_to_node(term) else {
            return vec![term];
        };
        euf.class_members(euf.find_immutable(node))
            .into_iter()
            .filter_map(|node| euf.node_term(node))
            .collect()
    }
    pub(crate) fn euf_interned_terms(&self) -> Vec<TermId> {
        let euf = self.model_euf();
        euf.all_node_indices()
            .filter_map(|node| euf.node_term(node))
            .collect()
    }

    /// Check satisfiability with resource limits.
    pub fn check_with_limits(
        &mut self,
        manager: &mut TermManager,
        limits: &crate::resource_limits::ResourceLimits,
    ) -> core::result::Result<SolverResult, crate::resource_limits::ResourceExhausted> {
        use crate::resource_limits::ResourceMonitor;
        let mut monitor = ResourceMonitor::new(limits.clone());
        if let Some(reason) = monitor.check() {
            return Err(reason);
        }
        let orig_max_conflicts = self.config.max_conflicts;
        let orig_max_decisions = self.config.max_decisions;
        if let Some(max_c) = limits.max_conflicts {
            if self.config.max_conflicts == 0 || max_c < self.config.max_conflicts {
                self.config.max_conflicts = max_c;
            }
        }
        if let Some(max_d) = limits.max_decisions {
            if self.config.max_decisions == 0 || max_d < self.config.max_decisions {
                self.config.max_decisions = max_d;
            }
        }
        let result = self.check(manager);
        self.config.max_conflicts = orig_max_conflicts;
        self.config.max_decisions = orig_max_decisions;
        monitor.conflicts = self.statistics.conflicts;
        monitor.decisions = self.statistics.decisions;
        monitor.restarts = self.statistics.restarts;
        monitor.theory_checks =
            self.statistics.theory_propagations + self.statistics.theory_conflicts;
        if result == SolverResult::Unknown {
            if let Some(reason) = monitor.check() {
                return Err(reason);
            }
        }
        Ok(result)
    }

    /// Assert multiple terms at once
    /// This is more efficient than calling assert() multiple times
    pub fn assert_many(&mut self, terms: &[TermId], manager: &mut TermManager) {
        for &term in terms {
            self.assert(term, manager);
        }
    }

    /// Get the number of assertions in the solver
    #[must_use]
    pub fn num_assertions(&self) -> usize {
        self.assertions.len()
    }

    /// Get the number of variables in the SAT solver
    #[must_use]
    pub fn num_variables(&self) -> usize {
        self.term_to_var.len()
    }

    /// Check if the solver has any assertions
    #[must_use]
    pub fn has_assertions(&self) -> bool {
        !self.assertions.is_empty()
    }

    /// Get the current context level (push/pop depth)
    #[must_use]
    pub fn context_level(&self) -> usize {
        self.context_stack.len()
    }

    /// Whether unified-path assertions defer their blast to the next check
    /// (`NIXIE_BV_DEFER_BLAST=1`; default off – experimental).
    pub(super) fn bv_defer_blast_enabled() -> bool {
        // Memoized: consulted per assertion; env reads are linear scans.
        #[cfg(feature = "std")]
        {
            static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            *FLAG.get_or_init(|| {
                matches!(crate::env::get("NIXIE_BV_DEFER_BLAST"), Ok(v) if !v.is_empty() && v != "0")
            })
        }
        #[cfg(not(feature = "std"))]
        {
            false
        }
    }

    /// Emit every deferred assertion raw (the assert-time semantics) and
    /// clear the deferral.  Window breakers and any check that cannot use
    /// the rewritten forms take this path.
    pub(super) fn flush_deferred_bv_asserts_raw(&mut self, manager: &mut TermManager) {
        if self.deferred_bv_asserts.is_empty() {
            return;
        }
        let deferred = core::mem::take(&mut self.deferred_bv_asserts);
        for d in deferred {
            self.emit_assertion_clauses(d, manager);
            self.link_or_blast_bv_circuits(d, manager);
        }
    }

    /// Mark the deferral for raw flush at the next manager-touching point:
    /// `push` has no manager argument, and the raw emission must happen at
    /// the base scope – the next `assert` (which flushes before encoding)
    /// or `check` (which flushes before anything else) does it.  A pop that
    /// returns to the base scope also re-arms it via the same flag.
    pub(super) fn defer_flush_raw(&mut self) {
        self.deferred_flush_pending = !self.deferred_bv_asserts.is_empty();
    }

    /// Push a context level
    pub fn push(&mut self) {
        self.certified_array_model = None;
        self.defer_flush_raw();
        self.bv_preprocess_cache = None;
        // The interface-repair memo compares vocabulary *sizes*; a pop can
        // shrink the vocabulary back to a size a later assert re-reaches with
        // different content, so invalidate here (usize::MAX never matches).
        self.last_iface_repair_vocab = usize::MAX;
        // A `push` opens a scope the previous verdict knew nothing about.  It
        // adds no assertion by itself, so the old model would still satisfy the
        // stack *at this instant* – but the only way to observe it is to ask
        // after the `assert`s that follow, by which time it is stale.  Dropping
        // it here rather than at the first following `assert` keeps the rule
        // stated once ("the verdict belongs to the stack it was computed on")
        // instead of depending on what the caller does next.
        self.invalidate_results();
        // A user scope ends any unified BV generation (Option A stage 1):
        // circuits added above the base scope would be retracted by the
        // matching `sat.pop()` while the BV memo entries stayed, the
        // pop-decapitation hazard of the embedded solver all over again.
        // Scope-journalled memo retraction is stage-2 work; until then,
        // scoped sessions keep the lazy embedded path from the first push.
        self.end_bv_unified_generation();
        self.all_assertions_bv_fragment = false;
        self.context_stack.push(ContextState {
            set_terms_unconstrained: self.set_terms_unconstrained,
            ff_terms_unconstrained: self.ff_terms_unconstrained,
            num_assertions: self.assertions.len(),
            num_vars: self.var_to_term.len(),
            has_false_assertion: self.has_false_assertion,
            trail_position: self.trail.len(),
            num_mbqi_quantifiers: self.mbqi.num_quantifiers(),
            unowned_quantifier_seen: self.unowned_quantifier_seen,
            arith_abstracted_big_const: self.arith_abstracted_big_const,
            num_ematch_quantifiers: self.ematch_engine.num_quantifiers(),
            has_quantifiers: self.has_quantifiers,
            quantifier_uf_funcs: self.quantifier_uf_funcs.clone(),
            has_bv_arith_ops: self.has_bv_arith_ops,
            has_array_ops: self.has_array_ops,
            encode_depth_exceeded: self.encode_depth_exceeded,
            dt_axioms_incomplete: self.dt_axioms_incomplete,
            array_theory_scope: self.array_theory.snapshot(),
            model_blocking_active: self.model_blocking_active,
            model_blocks_nongenuine: self.model_blocks_nongenuine,
        });
        self.sat.push();
        // No EUF / arithmetic scope is opened here on purpose.
        //
        // It used to be, and it was an *untracked* scope: it bypassed
        // `TheoryManager::push_theory_scope`, so the absolute depth counter in
        // `derived_reasons` did not see it, and the matching `Solver::pop`
        // resets the two solvers wholesale rather than popping (see the comment
        // there for why a single pop retracted an arbitrary search scope).  A
        // push with no pop, invisible to the one counter that tracks the true
        // depth, is exactly the shape of defect `rebase_theory_state` exists to
        // remove.
        //
        // Dropping it is behaviour-preserving: every `check` now rebases the
        // three theory solvers at its entry and re-derives their state from the
        // SAT trail, so nothing between this `push` and the next verdict can
        // observe the scope, and `pop` resets regardless.
        #[cfg(feature = "nlsat")]
        if let Some(nlsat) = &mut self.nlsat {
            nlsat.push();
        }
        self.debug_check_invariants("after push");
    }

    /// Pop a context level using trail-based undo
    pub fn pop(&mut self) {
        self.certified_array_model = None;
        self.defer_flush_raw();
        self.bv_preprocess_cache = None;
        // Same reasoning as `push`: the size-based memo must not survive a
        // scope retraction.
        self.last_iface_repair_vocab = usize::MAX;
        // Retracting a scope changes the parity-lemma basis (assertions of
        // the scope disappear; their rows and lemmas go with the trail ops).
        self.parity_generation = self.parity_generation.wrapping_add(1);
        if let Some(state) = self.context_stack.pop() {
            // The verdict on the table was computed against the scope being
            // retracted.  Its unsat core indexes an `assertions` vector this
            // call is about to truncate, so keeping it hands
            // `minimize_unsat_core` a dangling index (it panicked outright on
            // `(push)(assert)(check-sat)(pop)(get-unsat-core)`) and trips
            // `invariants::check_unsat_core` in the debug net below.  See
            // `invalidate_results` for the rule.
            self.invalidate_results();

            // Undo all operations in the trail since the push
            while self.trail.len() > state.trail_position {
                if let Some(op) = self.trail.pop() {
                    match op {
                        TrailOp::AssertionAdded { index } => {
                            if self.assertions.len() > index {
                                self.assertions.truncate(index);
                            }
                            if self.certificate_assertions.len() > index {
                                self.certificate_assertions.truncate(index);
                            }
                        }
                        TrailOp::NumericEqSplitPairAdded { pair } => {
                            // The trichotomy clause this entry deduped was
                            // emitted into the popped SAT scope and is gone
                            // with it; drop the key so a later check re-emits
                            // it (the memo's "persists forever" assumption
                            // only holds within one scope).
                            self.numeric_eq_split_pairs.remove(&pair);
                        }
                        TrailOp::ArithConstAxiomPairAdded { pair } => {
                            // Same contract for the triangle axioms of
                            // `axiomatize_arith_constant_equalities`.
                            self.arith_const_axiom_pairs.remove(&pair);
                        }
                        TrailOp::VarCreated { var: _, term } => {
                            // Remove the term-to-var mapping
                            self.term_to_var.remove(&term);
                        }
                        TrailOp::ConstraintAdded { var } => {
                            // Remove the constraint.  Every site that records a
                            // parsed linear constraint for a variable also
                            // records this op for the same variable, so the two
                            // maps are retracted together – a surviving
                            // `var_to_parsed_arith` entry would keep feeding a
                            // retracted inequality to the arithmetic solver.
                            self.var_to_constraint.remove(&var);
                            self.var_to_parsed_arith.remove(&var);
                        }
                        TrailOp::FalseAssertionSet => {
                            // Reset the flag
                            self.has_false_assertion = false;
                        }
                        TrailOp::NamedAssertionAdded { index } => {
                            // Remove the named assertion
                            if self.named_assertions.len() > index {
                                self.named_assertions.truncate(index);
                            }
                        }
                        TrailOp::BvTermAdded { term } => {
                            // Remove the bitvector term
                            self.bv_terms.remove(&term);
                        }
                        TrailOp::ArithTermAdded { term } => {
                            // Remove the arithmetic term
                            self.arith_terms.remove(&term);
                        }
                        TrailOp::DtVarConstructorAdded { term } => {
                            // Forget the constructor this variable was pinned
                            // to; keeping it would make a later, unrelated
                            // constructor equality look mutually exclusive with
                            // a retracted one and force a wrong `unsat`.
                            self.dt_var_constructors.remove(&term);
                        }
                        TrailOp::TrackedCompoundAdded { term } => {
                            // Re-open this compound term for traversal: the
                            // theory-variable registrations the walk performed
                            // are themselves undone above, so the memo must go
                            // too or the sub-terms would never be re-registered.
                            self.tracked_compound_terms.remove(&term);
                        }
                        TrailOp::ArrayAxiomInstanceAdded { term } => {
                            // The lemma clause for this instance is retracted
                            // with the scope's clauses, so its dedup entry must
                            // go as well – otherwise a later scope would never
                            // re-assert an axiom it still needs.
                            self.array_axiom_instances.remove(&term);
                        }
                        TrailOp::ArithDefinedTermAdded { term } => {
                            // The defining lemmas for this `div`/`mod`/`ite`
                            // term are retracted with the scope's clauses, so
                            // the mark must go too: keeping it would let the
                            // honesty gate trust an atom whose meaning has just
                            // been dropped from the SAT core.
                            self.arith_defined_terms.remove(&term);
                        }
                        TrailOp::ParityScanAdded {
                            rows_len,
                            watermark,
                        } => {
                            // Take back the rows harvested in the popped
                            // scope and restore the assertion watermark so
                            // only assertions of the popped scope are
                            // re-scanned later.
                            self.parity_rows.truncate(rows_len);
                            self.parity_watermark = watermark;
                        }
                        TrailOp::ParityLemmaAdded { term } => {
                            // The unit clause is retracted with the popped
                            // SAT scope; forget the dedup entry so a later
                            // scope re-emits the lemma if it still holds.
                            self.parity_lemmas.remove(&term);
                        }
                        TrailOp::FpFoldLemmaAdded { term } => {
                            // Same contract as the parity lemmas: the fold
                            // clause is retracted with the popped SAT scope;
                            // forget the dedup entry so a later scope can
                            // re-emit the (still valid) lemma.
                            self.fp_fold_lemmas.remove(&term);
                        }
                        TrailOp::ArithConstAxiomAdded { term, const_val } => {
                            // The triangle clauses for this `(term, const)` pair
                            // are retracted with the scope's clauses; drop the
                            // dedup mark so a later `check` re-axiomatizes it.
                            self.arith_const_axiom_pairs.remove(&(term, const_val));
                        }
                        TrailOp::CareSplitAdded { a, b } => {
                            self.care_split_pairs.remove(&(a, b));
                        }
                        TrailOp::DistinctSpecAdded => {
                            self.injective_distinct_specs.pop();
                        }
                        TrailOp::ColocatedSplitPairAdded { pair } => {
                            self.colocated_split_done.remove(&pair);
                        }
                        TrailOp::DistinctGuardClauseAdded { term } => {
                            // The clause is retracted with the popped SAT scope; the dedup
                            // key goes with it.
                            self.distinct_guard_clauses.remove(&term);
                        }
                        TrailOp::EncodedTermAdded { term, previous } => {
                            // Take back exactly this one memo write.  `None`
                            // means the term's whole encoding was emitted inside
                            // this scope (forget it, so the next `encode`
                            // re-emits); `Some` means only the implication
                            // direction that *widened* the coverage was (restore
                            // the narrower coverage, whose clauses predate the
                            // push and survive `sat.pop()`).
                            match previous {
                                Some(entry) => {
                                    self.encoded_terms.insert(term, entry);
                                }
                                None => {
                                    self.encoded_terms.remove(&term);
                                }
                            }
                        }
                        TrailOp::UnpinnedUfAppAdded { term } => {
                            self.unpinned_uf_apps.remove(&term);
                        }
                        TrailOp::ArrayIteDefined { term } => {
                            self.array_ite_definitions.remove(&term);
                        }
                        TrailOp::GroundInstancePrepared { term, conditional } => {
                            self.prepared_ground_instances.remove(&(term, conditional));
                        }
                        TrailOp::GroundInstanceRootAdded { term } => {
                            self.ground_instance_roots.remove(&term);
                        }
                        TrailOp::DtAxiomInstanceAdded { term } => {
                            // Same reasoning as the array axioms: the lemma
                            // clause is retracted with the scope's clauses, so
                            // its dedup entry must go too or a later scope would
                            // never re-assert a datatype axiom it still needs.
                            self.dt_axiom_instances.remove(&term);
                        }
                    }
                }
            }

            // Use state to restore other fields
            self.assertions.truncate(state.num_assertions);

            // Every entailed-constant entry was justified by *some* assertion,
            // and the truncation above may have retracted it.  Dropping the map
            // wholesale (rather than journalling each entry) keeps a popped
            // `(assert (= n 5))` from making a later quantifier's `(< i n)`
            // look like the concrete bound `i <= 4` – an unsound expansion.
            // The next quantified assertion re-folds the surviving assertions,
            // so the only cost is one linear re-scan per `pop`.
            self.entailed_int_consts.clear();
            self.entailed_int_consts_upto = 0;
            self.var_to_term.truncate(state.num_vars);
            self.has_false_assertion = state.has_false_assertion;
            // Undo the `select`/`store` index entries encoded in this scope
            // (Stage 5 array theory).  Encode runs at `assert` time, so these
            // are not individual `TrailOp`s; the scope snapshot retracts them.
            self.array_theory.pop(state.array_theory_scope);
            // The blocking clauses are retracted by `self.sat.pop()` above;
            // roll the counter back in lockstep (see the field doc).
            self.model_blocking_active = state.model_blocking_active;
            self.model_blocks_nongenuine = state.model_blocks_nongenuine;
            // The FF tripwire is restored, not invariant: the dispatch
            // legitimately clears it when it answers a validated `Sat`,
            // and a `pop` must not inherit that cleared state into the
            // outer scope where the terms are unowned again (the next
            // `check` re-runs assert encoding from the trail anyway).
            self.ff_terms_unconstrained = state.ff_terms_unconstrained;

            // Quantifier reasoning state: MBQI and the e-matching engine turn a
            // registered quantifier into hard ground lemmas, so a quantifier
            // whose only asserting scope has been popped must stop being
            // instantiated (it produced a false `unsat` otherwise).  Both
            // registries are append-only, so the push-time counts restore them
            // exactly.
            self.mbqi.truncate_quantifiers(state.num_mbqi_quantifiers);
            self.ematch_engine
                .truncate_quantifiers(state.num_ematch_quantifiers);
            self.has_quantifiers = state.has_quantifiers;
            self.quantifier_uf_funcs
                .clone_from(&state.quantifier_uf_funcs);
            self.unowned_quantifier_seen = state.unowned_quantifier_seen;
            self.arith_abstracted_big_const = state.arith_abstracted_big_const;

            // Sticky encoder flags derived from the retracted assertions.
            self.has_bv_arith_ops = state.has_bv_arith_ops;
            self.has_array_ops = state.has_array_ops;
            self.encode_depth_exceeded = state.encode_depth_exceeded;
            self.dt_axioms_incomplete = state.dt_axioms_incomplete;
            // The set gate is raised by an assertion whose set constraints
            // this reduction does not cover. Retract the assertion and the
            // gap goes with it, so the flag has to come back down – it was
            // snapshotted on `push` and, until now, never restored, which
            // left every later `Sat` in the outer scope reading `Unknown`.
            // Conservative rather than wrong, but it made a `push`/`pop` pair
            // permanently poison the session.
            self.set_terms_unconstrained = state.set_terms_unconstrained;

            // The Tseitin memo is retracted per entry, by the
            // `TrailOp::EncodedTermAdded` arm of the undo loop above – not
            // cleared wholesale, as it once was.  The clear was justified by
            // "`sat.pop()` retracts the definitional clauses of everything in
            // the memo", which holds only for entries written *inside* the
            // scope: an entry written outside keeps its clauses and (because
            // `TrailOp::VarCreated` is journalled) its SAT variable, so dropping
            // it made the next `encode` walk the term again and re-emit
            // byte-identical clauses that `nixie_sat::Solver::add_clause` cannot
            // recognise as duplicates – one extra copy of the encoding per
            // `(push)(pop)` pair, growing without bound (task #28).  See
            // `Solver::memoize_encoding` for why the journalled `previous` value
            // makes the per-entry retraction exact.
            self.sat.pop();

            // Drop the incremental theory state instead of popping one scope off
            // it, through the *same seam* the search-time rebase uses.
            //
            // Their scope stacks are NOT aligned with the assertion scopes: the
            // CDCL(T) search pushes one theory scope per *decision level* and
            // `TheoryManager::resync_theory_state` rebuilds the stack from
            // scratch, so after a `check` the depth bears no relation to the
            // depth `Solver::push` left behind.  A single `pop` here therefore
            // retracted an arbitrary search scope and left facts derived from the
            // retracted assertions committed – an MBQI instantiation lemma
            // (`f(7) = 1`) survived its scope and refuted the satisfiable
            // `(= (f k) 2)` that followed the `pop`.
            //
            // Resetting is safe because the theory state is fully re-derived on
            // every `check`: `Solver::check` builds a fresh `TheoryManager` and
            // `solve_with_theory` replays the *entire* SAT trail through it, so
            // each solver is repopulated from exactly the constraints that are
            // active in the current context – which is precisely what
            // [`Self::rebase_theory_state`] documents and does.
            //
            // Routing through it (rather than repeating three of its five lines
            // here) is what keeps the two teardowns from drifting: this site used
            // to reset `euf` and `arith` and clear `derived_reasons` but *not*
            // reset `bv`, so a bit-vector unit fact pinned at the BV solver's own
            // base level (`assert_const` for `x = 5`) outlived the scope that
            // asserted it, until the next `check`'s rebase happened to clear it.
            // The `sat.backtrack_to_root()` the rebase performs first is a no-op
            // here: `sat.pop()` above already ends at decision level 0, and
            // `Trail::backtrack_to_with_callback` returns immediately when asked
            // for a level it is already at – in particular it does not disturb
            // the propagation head that `sat.pop()` deliberately rewound.
            self.rebase_theory_state();
            #[cfg(feature = "nlsat")]
            if let Some(nlsat) = &mut self.nlsat {
                nlsat.pop();
            }

            #[cfg(debug_assertions)]
            self.debug_assert_scope_restored(&state);
            // Structural counterpart to the scope check above: the undo trail
            // must have left the term/variable maps, the side tables and the
            // remaining context snapshots mutually consistent.
            self.debug_check_invariants("after pop");
        }
    }

    /// Reset the solver
    pub fn reset(&mut self) {
        self.certified_array_model = None;
        self.user_state = user_propagation::UserState::default();
        self.sat.reset();
        // The database (and every blocking clause in it) is gone with the
        // `sat.reset()` above.
        self.model_blocking_active = 0;
        self.euf.reset();
        self.arith.reset();
        // `Theory::reset` on the BV solver ends any unified generation from
        // the theory side; the solver-side flag follows here.
        self.bv.reset();
        self.bv_unified = false;
        self.bv_preprocess_at_count = usize::MAX;
        self.bv_preprocess_cache = None;
        self.deferred_bv_asserts.clear();
        self.deferred_flush_pending = false;
        self.deferred_eliminations.clear();
        self.bv_order_specs.clear();
        self.distinct_guard_clauses.clear();
        self.bv_order_built.clear();
        self.bv_order_guarded.clear();
        self.all_assertions_bv_fragment = true;
        self.arith_abstracted_big_const = false;
        self.arith_big_const_terms.clear();
        self.arith_big_const_pair_watermark = 0;
        self.has_bv_uf_interface = false;
        self.diff.reset();
        self.derived_reasons.clear();
        // Quantifier reasoning state must be cleared too: leaving the previous
        // problem's quantifiers, e-matching triggers, Skolem candidates, and the
        // `has_quantifiers` flag in place would make a subsequent `check` apply
        // stale quantifiers (and take the MBQI path) for a brand-new formula –
        // a correctness defect.  Rebuild the engines from scratch.
        self.mbqi = MBQIIntegration::new();
        self.ematch_engine = EmatchingEngine::new(EmatchingConfig::default());
        self.has_quantifiers = false;
        self.quantifier_uf_funcs.clear();
        self.numarg_proxies.clear();
        self.interface_const_pins.clear();
        self.unowned_quantifier_seen = false;
        #[cfg(feature = "nlsat")]
        {
            self.nlsat = None;
        }
        self.term_to_var.clear();
        self.var_to_term.clear();
        self.var_to_constraint.clear();
        self.var_to_parsed_arith.clear();
        self.assertions.clear();
        self.define_fun_equations.clear();
        self.certificate_assertions.clear();
        self.bag_minted_eq_atoms.clear();
        self.named_assertions.clear();
        self.invalidate_results();
        self.context_stack.clear();
        self.trail.clear();
        self.logic = None;
        // `reset` clears the logic without going through `set_logic`, so it owes
        // the same announcement every setter in `solver::config` makes.
        self.settings_changed();
        self.theory_processed_up_to = 0;
        self.has_false_assertion = false;
        self.has_bv_arith_ops = false;
        self.polarities.clear();
        self.bv_terms.clear();
        self.arith_terms.clear();
        self.ite_result_terms.clear();
        self.ite_defs.clear();
        self.parity_generation = self.parity_generation.wrapping_add(1);
        self.parity_last_derived = self.parity_generation;
        self.parity_rows.clear();
        self.parity_watermark = 0;
        self.parity_lemmas.clear();
        self.care_split_pairs.clear();
        self.table_index_terms.clear();
        self.table_index_domain_eqs.clear();
        self.zero_one_terms.clear();
        self.table_index_keys.clear();
        self.unit_eq_rep.clear();
        self.table_index_key_score.clear();
        self.binary_table_results.clear();
        self.dt_var_constructors.clear();
        self.arith_parse_cache.clear();
        self.tracked_compound_terms.clear();
        self.encoded_terms.clear();
        self.fp_constraint_cache.clear();
        self.encode_depth_exceeded = false;
        self.has_array_ops = false;
        self.array_select_terms.clear();
        self.array_store_terms.clear();
        self.array_theory.reset();
        self.array_axiom_instances.clear();
        self.arith_defined_terms.clear();
        self.arith_const_axiom_pairs.clear();
        self.dt_axiom_instances.clear();
        self.ground_instance_roots.clear();
        self.array_ite_definitions.clear();
        self.unpinned_uf_apps.clear();
        self.prepared_ground_instances.clear();
        self.dt_axioms_incomplete = false;
        // The assertions that entailed these constants are gone; a survivor
        // would license a finite-range expansion the new formula never asserts.
        self.entailed_int_consts.clear();
        self.entailed_int_consts_upto = 0;
        self.case_split_terms.clear();
        self.case_split_rounds = 0;
        self.debug_check_invariants("after reset");
        // Registered theories follow the same discipline as the built-ins.
        for theory in self.registered_theories.iter_mut() {
            theory.reset();
        }
    }

    /// Register a theory solver that integrates through
    /// [`Theory`](nixie_theories::Theory) alone (issue #59).
    ///
    /// The theory hears every term the SAT core asserts, with its polarity,
    /// through [`Theory::assert_true`] / [`Theory::assert_false`] (only for
    /// terms it [`Theory::can_handle`]); its [`Theory::push`], [`Theory::pop`]
    /// and [`Theory::reset`] follow the search's scopes; and its
    /// [`Theory::check`] runs at every final check, after the built-in
    /// theories' own. A check's `Unsat` over the theory's terms becomes a
    /// conflict clause through the path every theory's does; an `Unknown`
    /// makes the answer `Unknown`, never a `Sat` the theory did not give.
    ///
    /// Nothing in the theory manager changes for a theory added this way;
    /// `docs/ARCHITECTURE.md` §5 reproduces this example.
    ///
    /// # Example
    ///
    /// A theory with a budget: satisfiable until it has been shown more than
    /// `max` atoms, then honest about not knowing – and so is the solver.
    ///
    /// ```
    /// use nixie_core::ast::{TermId, TermManager};
    /// use nixie_solver::{Solver, SolverResult};
    /// use nixie_theories::{Theory, TheoryCheckResult, TheoryId};
    ///
    /// struct AtomBudget {
    ///     max: usize,
    ///     shown: Vec<TermId>,
    ///     marks: Vec<usize>,
    /// }
    ///
    /// impl Theory for AtomBudget {
    ///     fn id(&self) -> TheoryId {
    ///         TheoryId::Bool
    ///     }
    ///     fn name(&self) -> &str {
    ///         "atom-budget"
    ///     }
    ///     fn can_handle(&self, _term: TermId) -> bool {
    ///         true
    ///     }
    ///     fn assert_true(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
    ///         self.shown.push(term);
    ///         Ok(TheoryCheckResult::Sat)
    ///     }
    ///     fn assert_false(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
    ///         self.shown.push(term);
    ///         Ok(TheoryCheckResult::Sat)
    ///     }
    ///     fn check(&mut self) -> nixie_core::Result<TheoryCheckResult> {
    ///         Ok(if self.shown.len() > self.max {
    ///             TheoryCheckResult::Unknown // never a `Sat` it cannot back
    ///         } else {
    ///             TheoryCheckResult::Sat
    ///         })
    ///     }
    ///     fn push(&mut self) {
    ///         self.marks.push(self.shown.len());
    ///     }
    ///     fn pop(&mut self) {
    ///         if let Some(mark) = self.marks.pop() {
    ///             self.shown.truncate(mark);
    ///         }
    ///     }
    ///     fn reset(&mut self) {
    ///         self.shown.clear();
    ///         self.marks.clear();
    ///     }
    /// }
    ///
    /// let mut solver = Solver::new();
    /// solver.register_theory(Box::new(AtomBudget {
    ///     max: 0,
    ///     shown: Vec::new(),
    ///     marks: Vec::new(),
    /// }));
    /// assert_eq!(
    ///     solver.registered_theories().collect::<Vec<_>>(),
    ///     vec!["atom-budget"]
    /// );
    ///
    /// let mut manager = TermManager::new();
    /// let x = manager.mk_var("x", manager.sorts.int_sort);
    /// let zero = manager.mk_int(0);
    /// solver.assert(manager.mk_gt(x, zero), &mut manager);
    /// // One atom shown, budget 0: the theory does not know, and neither
    /// // does the solver.
    /// assert_eq!(solver.check(&mut manager), SolverResult::Unknown);
    /// ```
    pub fn register_theory(&mut self, theory: Box<dyn nixie_theories::Theory>) {
        self.registered_theories.push(theory);
    }

    /// Whether this solver routes pure QF_BV goals through the unified
    /// main core instead of the eager embedded dispatch.
    ///
    /// [`SolverConfig::bv_dispatch_unified`] decides: `Some(b)` is this
    /// solver's own setting, `None` the `NIXIE_BV_DISPATCH_UNIFIED` knob's
    /// value (default on – see `bv_unified::bv_dispatch_default`). Per
    /// solver, so two solvers in one process can route differently
    /// (issue #55).
    #[must_use]
    pub fn bv_dispatch_unified(&self) -> bool {
        self.config
            .bv_dispatch_unified
            .unwrap_or_else(Self::bv_dispatch_default)
    }

    /// The theories registered through [`Solver::register_theory`], by name.
    pub fn registered_theories(&self) -> impl Iterator<Item = &str> {
        self.registered_theories.iter().map(|t| t.name())
    }

    /// Get solver statistics (SAT counters plus the theory propagation
    /// count from the CDCL(T) layer's own statistics).
    #[must_use]
    pub fn stats(&self) -> nixie_sat::SolverStats {
        let mut stats = self.sat.stats().clone();
        stats.theory_propagations = self.statistics.theory_propagations;
        stats
    }

    /// Absorb final counters from an out-of-band `nixie_sat::Solver` run.
    ///
    /// The CLI's DIMACS fast path solves a dedicated SAT core without this
    /// CDCL(T) solver; this forwards the counters so `--stats` (and the
    /// perf landing gate, `bench/perf_gate/run_gate.sh`) see the work that
    /// actually happened instead of zeros.
    pub fn absorb_sat_stats(&mut self, s: &nixie_sat::SolverStats) {
        self.sat.absorb_stats(s);
    }
}

/// Whether freeze-set collapse is enabled: **default on** under the relaxed
/// landing rule (sound by construction + screening with no regress – see
/// `docs/studies/2026-08-freeze-set-collapse.md`); `NIXIE_FREEZE_COLLAPSE=0`
/// disables it for A/B.
pub(crate) fn freeze_collapse_enabled() -> bool {
    // Memoized: consulted per check over the constraint vocabulary, and env
    // reads are linear scans over the environment.
    static FLAG: crate::prelude::OnceLock<bool> = crate::prelude::OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_FREEZE_COLLAPSE").as_deref() != Ok("0"))
}

mod assert_fold;
mod branch_priority;
mod bv_elim_uncnstr;
mod bv_preprocess;
mod dispatch_pure_bv;
mod fp_hybrid;
#[cfg(test)]
mod scope_rebase_tests;
#[cfg(test)]
mod tests;
