//! Main CDCL(T) SMT Solver module
mod ff_presence;
mod sequence;

pub(super) mod arith_axioms;
pub(super) mod array_axioms;
pub(crate) mod array_completion_certify;
pub(super) mod array_theory;
pub(super) mod bag_model;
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
    /// `agent/memory/studies/2026-09-14-array-index-equality-from-arithmetic.md`.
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
    /// `reason term → atom var` over `var_to_parsed_arith`, the cache behind
    /// the arithmetic row-propagation arm and its census (`TheoryManager::
    /// reason_to_var`). The solver owns it, so two solvers on one thread
    /// never share it; its key is the table's length, and every retraction
    /// of the table (`scope.rs`) marks it dirty, because a pop that re-asserts
    /// to the same length leaves a different table.
    pub(super) aprop_reason_to_var: core::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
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
    pub(super) bag_declined_folds: FxHashMap<TermId, nixie_theories::bag::FoldDecline>,
    /// Unary `define-fun` definitions usable by `bag.map`/`bag.filter`
    /// (and binary ones by `bag.fold`): the function's interned name to
    /// its [`BagFunDef`]. The reduction inlines the body per element –
    /// exactly the parser's call-site substitution – so its images and
    /// the user's `(f x)` spellings are the same terms. Definitions are
    /// script-global (SMT-LIB forbids redefinition), so entries are never
    /// removed.
    pub(super) bag_fun_defs: FxHashMap<nixie_core::interner::Spur, nixie_theories::bag::BagFunDef>,
    /// Named assertions for unsat core tracking
    pub(super) named_assertions: Vec<NamedAssertion>,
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
    /// `agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).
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
    ///   (see `agent/memory/studies/2026-09-14-array-index-entailed-equal-to-a-constant.md`).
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
    /// `agent/memory/handoffs/2026-09-array-theory-plan.md`): every `select(array, index)` term
    /// internalised by the encoder, recorded as `(select_term, array, index)`.
    /// Populated at encode time and retracted on `pop`/`reset` via the trail.
    /// Pure bookkeeping for now – no propagation – so Stages 2–5 can react to
    /// reads/writes during the CDCL search instead of collecting them afresh
    /// each lazy-refinement round.
    pub(super) array_select_terms: Vec<(TermId, TermId, TermId)>,
    /// Same as [`array_select_terms`] for `store(base, index, value)` terms,
    /// recorded as `(store_term, base, index, value)`.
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
    /// Whether the certificate conjunct being evaluated read a value from
    /// the live tableau rather than a published constant. An evaluation
    /// returns it to the certificate instead of a thread carrying it: the
    /// flag is this solver's, reset per conjunct by the certificate and set
    /// by the live read paths (`model_eval`).
    pub(super) certify_live_read: core::cell::Cell<bool>,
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
            aprop_reason_to_var: core::cell::RefCell::new((usize::MAX, FxHashMap::default())),
            logic: None,
            assertions: Vec::new(),
            define_fun_equations: Vec::new(),
            certificate_assertions: Vec::new(),
            bag_minted_eq_atoms: FxHashSet::default(),
            bag_declined_folds: FxHashMap::default(),
            bag_fun_defs: FxHashMap::default(),
            named_assertions: Vec::new(),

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
            certify_live_read: core::cell::Cell::new(false),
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
}

/// Whether freeze-set collapse is enabled: **default on** under the relaxed
/// landing rule (sound by construction + screening with no regress – see
/// `agent/memory/studies/2026-08-freeze-set-collapse.md`); `NIXIE_FREEZE_COLLAPSE=0`
/// disables it for A/B.
pub(crate) fn freeze_collapse_enabled() -> bool {
    // Memoized: consulted per check over the constraint vocabulary, and env
    // reads are linear scans over the environment.
    static FLAG: crate::prelude::OnceLock<bool> = crate::prelude::OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_FREEZE_COLLAPSE").as_deref() != Ok("0"))
}

// The `impl Solver` halves, split out so this file holds the struct and its
// construction only (issue #64).
mod check;
mod model;
mod scope;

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
