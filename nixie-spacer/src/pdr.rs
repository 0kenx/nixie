//! Property Directed Reachability (PDR/IC3) algorithm.
//!
//! This implements the Spacer algorithm (Komuravelli, Gurfinkel, Chaki, CAV
//! 2014) for solving linear and non-linear Constrained Horn Clauses with
//! model-based projection (`nixie_core::tactic::MbpEngine`).
//!
//! Reference: Z3's `muz/spacer/spacer_context.cpp`
//!
//! ## Algorithm Overview
//!
//! 1. Normalize every rule so all predicate applications carry pairwise
//!    disjoint plain variables, and initialize `F_0(P) = Init(P)`, `R(P) = Init(P)`.
//! 2. Main loop (increasing frame level `N = 1, 2, …`):
//!    - For every query `B_1 ∧ … ∧ B_m ∧ C ⇒ false`, check `F_N(B_1) ∧ … ∧ C`.
//!    - If reachable under reach facts `R`, report `Unsafe`.
//!    - Otherwise project a proof obligation onto the first uncovered body
//!      predicate and recursively block (shrinking `F`) or derive a reach fact
//!      (growing `R`).
//!    - Once all queries are unreachable at `N`, propagate lemmas and check
//!      for a fixpoint `F_k = F_{k+1}` across all predicates → `Safe`.

mod global_guidance;
mod inc_smt;
mod mbp;
mod preprocess;

use crate::chc::{ChcSystem, PredId, RuleId};
use crate::frames::{FrameManager, LemmaId};
use crate::generalize::extract_cube;
use crate::pob::{PobId, PobManager};
use crate::reach::{CexState, Counterexample, ReachFactStore};
use crate::smt::{SearchLimits, SmtError, SmtSolver, canon_cur_vars, var_subst};
use inc_smt::{FrameSolver, IncCheckResult, InitSolver, RuleSolver};
use nixie_core::ast::{TermKind, collect_free_vars};
use nixie_core::{TermId, TermManager};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::sync::{Arc, atomic::AtomicBool};
use thiserror::Error;
use tracing::{debug, trace};

/// Errors that can occur during Spacer solving
#[derive(Error, Debug)]
pub enum SpacerError {
    /// The CHC system is empty
    #[error("empty CHC system")]
    EmptySystem,
    /// No query found in the system
    #[error("no query found in CHC system")]
    NoQuery,
    /// SMT solver error
    #[error("SMT solver error: {0}")]
    SolverError(String),
    /// SMT error from solver
    #[error("SMT error: {0}")]
    Smt(#[from] SmtError),
    /// Resource limit exceeded
    #[error("resource limit exceeded")]
    ResourceLimit,
    /// Internal error
    #[error("internal error: {0}")]
    Internal(String),
}

/// Maximum depth of the recursive POB-blocking search.
///
/// Blocking descends one frame level per step, so this is an upper bound on
/// `SpacerConfig::max_level`'s effect on native stack usage. It is generous
/// enough never to be hit by a realistic configuration and small enough that
/// the frames fit comfortably; exceeding it is reported as
/// [`SpacerError::ResourceLimit`], never silently ignored.
const BLOCK_RECURSION_LIMIT: usize = 100_000;

/// Result of Spacer solving
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpacerResult {
    /// Property holds - system is safe
    /// Contains inductive invariants for each predicate
    Safe,
    /// Counterexample found - system is unsafe
    Unsafe,
    /// Could not determine within resource limits
    Unknown,
}

/// Configuration for Spacer
#[derive(Debug, Clone)]
pub struct SpacerConfig {
    /// Maximum number of frames
    pub max_level: u32,
    /// Maximum number of POBs to process
    pub max_pobs: u32,
    /// Maximum number of SMT queries
    pub max_smt_queries: u32,
    /// Enable inductive generalization
    pub use_inductive_gen: bool,
    /// Enable counterexample-guided abstraction refinement
    pub use_cegar: bool,
    /// Verbosity level (0 = quiet, 1 = normal, 2 = verbose)
    pub verbosity: u32,
}

impl Default for SpacerConfig {
    fn default() -> Self {
        Self {
            max_level: 1000,
            max_pobs: 100000,
            max_smt_queries: 1_000_000,
            use_inductive_gen: true,
            use_cegar: true,
            verbosity: 0,
        }
    }
}

/// Statistics from Spacer solving
#[derive(Debug, Clone, Default)]
pub struct SpacerStats {
    /// Number of frames created
    pub num_frames: u32,
    /// Number of lemmas learned
    pub num_lemmas: u32,
    /// Number of inductive lemmas
    pub num_inductive: u32,
    /// Number of POBs processed
    pub num_pobs: u32,
    /// Number of POBs blocked
    pub num_blocked: u32,
    /// Number of SMT queries
    pub num_smt_queries: u32,
    /// Number of propagation attempts
    pub num_propagations: u32,
    /// Number of POBs subsumed
    pub num_subsumed: u32,
    /// Number of MIC (minimal inductive core) attempts
    pub num_mic_attempts: u32,
    /// Number of CTG (counterexample-guided) strengthenings
    pub num_ctg_strengthenings: u32,
    /// Number of lazy model extractions deferred
    pub num_lazy_models_deferred: u32,
    /// Number of lazy generalizations deferred
    pub num_lazy_generalizations_deferred: u32,
    /// Number of under-approximation states tracked
    pub num_under_approx_states: u32,
    /// Number of under-approximation cache hits
    pub num_under_approx_hits: u32,
    /// Number of SMT queries avoided via under-approximation
    pub num_under_approx_avoided_queries: u32,
    /// Deepest POB recursion depth reached
    pub max_depth: usize,
    /// Total solving time (microseconds)
    pub total_time_us: u64,
    /// Time spent in reachability checks (microseconds)
    pub reachability_time_us: u64,
    /// Time spent in blocking (microseconds)
    pub blocking_time_us: u64,
    /// Time spent in propagation (microseconds)
    pub propagation_time_us: u64,
    /// Time spent in generalization (microseconds)
    pub generalization_time_us: u64,
}

/// A rule normalized so every predicate application carries distinct plain
/// variables that are pairwise disjoint across body occurrences and head.
#[derive(Debug, Clone)]
struct NormRule {
    rule_id: RuleId,
    body_preds: SmallVec<[(PredId, SmallVec<[TermId; 4]>); 2]>,
    head: Option<(PredId, SmallVec<[TermId; 4]>)>,
    constraint: TermId,
}

/// The Spacer solver for Constrained Horn Clauses
pub struct Spacer<'a> {
    /// Term manager for creating formulas
    terms: &'a mut TermManager,
    /// The CHC system to solve
    system: &'a ChcSystem,
    /// Configuration
    config: SpacerConfig,
    /// Cooperative search limits (wall-clock deadline and cancel flag)
    limits: SearchLimits,
    /// Normalized rules (populated by `initialize`)
    norm_rules: Vec<NormRule>,
    /// Normalized transition/init rules indexed by head predicate
    rules_by_head: FxHashMap<PredId, Vec<usize>>,
    /// Indices of normalized query rules (`head == None`)
    query_rules: Vec<usize>,
    /// Predicates still active after preprocessing
    active_preds: Vec<PredId>,
    /// SMT logic selected for the system (`"QF_LIA"`, `"QF_LRA"`, `"QF_LIRA"`, …)
    smt_logic: &'static str,
    /// Cached concrete models of `Init(P)` for fast MIC initiation filtering
    init_models: FxHashMap<PredId, Vec<nixie_core::tactic::MbpModel>>,
    /// Append-only log of `(level, formula)` lemma additions/pushes per
    /// predicate so incremental solvers sync only newly added entries in O(1).
    lemma_log: FxHashMap<PredId, Vec<(u32, TermId)>>,
    /// Persistent incremental solvers keyed by normalized rule index
    rule_solvers: FxHashMap<usize, RuleSolver>,
    /// Persistent incremental `Init(P)` solvers keyed by predicate
    init_solvers: FxHashMap<PredId, InitSolver>,
    /// Persistent incremental `F_level(P)` blocking solvers keyed by predicate
    frame_solvers: FxHashMap<PredId, FrameSolver>,
    /// Recent parsed blocking cubes per predicate for global-guidance extrapolation
    cube_history: FxHashMap<PredId, Vec<global_guidance::ParsedCube>>,
    /// Already-tested conjecture cubes per predicate (dedup)
    tried_conjectures: FxHashMap<PredId, FxHashSet<TermId>>,
    /// Monotonic tag for fresh auxiliary-variable instantiation
    aux_counter: u64,
    /// Frame manager
    frames: FrameManager,
    /// POB manager
    pobs: PobManager,
    /// Reach facts (under-approximations per predicate)
    reach_facts: ReachFactStore,
    /// Statistics
    stats: SpacerStats,
    /// Current counterexample (if found)
    counterexample: Option<Counterexample>,
}

impl<'a> Spacer<'a> {
    /// Create a new Spacer solver
    pub fn new(terms: &'a mut TermManager, system: &'a ChcSystem) -> Self {
        Self::with_config(terms, system, SpacerConfig::default())
    }

    /// Create a new Spacer solver with configuration
    pub fn with_config(
        terms: &'a mut TermManager,
        system: &'a ChcSystem,
        config: SpacerConfig,
    ) -> Self {
        Self {
            terms,
            system,
            config,
            limits: SearchLimits::default(),
            norm_rules: Vec::new(),
            rules_by_head: FxHashMap::default(),
            query_rules: Vec::new(),
            active_preds: Vec::new(),
            smt_logic: "HORN",
            init_models: FxHashMap::default(),
            lemma_log: FxHashMap::default(),
            rule_solvers: FxHashMap::default(),
            init_solvers: FxHashMap::default(),
            frame_solvers: FxHashMap::default(),
            cube_history: FxHashMap::default(),
            tried_conjectures: FxHashMap::default(),
            aux_counter: 0,
            frames: FrameManager::new(),
            pobs: PobManager::new(),
            reach_facts: ReachFactStore::new(),
            stats: SpacerStats::default(),
            counterexample: None,
        }
    }

    /// Set a cooperative wall-clock deadline for [`Self::solve`].
    ///
    /// Checked at every PDR iteration and forwarded to every underlying SMT
    /// query; expiring it returns `Ok(SpacerResult::Unknown)`.
    pub fn set_deadline(&mut self, deadline: Option<nixie_time::Instant>) {
        self.limits.deadline = deadline;
    }

    /// Stop at the next resource check or inside the active SMT search.
    pub fn set_interrupt(&mut self, interrupt: Arc<AtomicBool>) {
        self.limits.interrupt = Some(interrupt);
    }

    /// Solve the CHC system.
    ///
    /// Any SMT `Unknown` or resource-limit encountered while solving is
    /// surfaced honestly as [`SpacerResult::Unknown`] rather than being
    /// collapsed into a (potentially unsound) Safe/Unsafe answer.
    pub fn solve(&mut self) -> Result<SpacerResult, SpacerError> {
        let started = nixie_time::Instant::now();
        let result = self.solve_inner();
        debug!(
            "Spacer: done in {:?}: levels {} pobs {} blocked {} smt {} lemmas {} reach {} mic {} \
             ctg {} max_depth {}",
            started.elapsed(),
            self.stats.num_frames,
            self.stats.num_pobs,
            self.stats.num_blocked,
            self.stats.num_smt_queries,
            self.stats.num_lemmas,
            self.stats.num_under_approx_states,
            self.stats.num_mic_attempts,
            self.stats.num_ctg_strengthenings,
            self.stats.max_depth
        );
        match result {
            Err(SpacerError::Smt(SmtError::Unknown)) | Err(SpacerError::ResourceLimit) => {
                Ok(SpacerResult::Unknown)
            }
            other => other,
        }
    }

    fn check_limits(&self) -> Result<(), SpacerError> {
        if self.limits.stopped() {
            return Err(SpacerError::ResourceLimit);
        }
        if self.stats.num_frames > self.config.max_level
            || self.stats.num_pobs > self.config.max_pobs
            || self.stats.num_smt_queries > self.config.max_smt_queries
        {
            return Err(SpacerError::ResourceLimit);
        }
        Ok(())
    }

    fn next_aux_tag(&mut self) -> u64 {
        self.aux_counter = self.aux_counter.wrapping_add(1);
        self.aux_counter
    }

    fn solve_inner(&mut self) -> Result<SpacerResult, SpacerError> {
        if self.system.is_empty() {
            return Ok(SpacerResult::Safe);
        }

        if self.system.queries().next().is_none() {
            return Err(SpacerError::NoQuery);
        }

        if !self.initialize()? {
            debug!("Spacer: CHC system failed normalization – returning Unknown");
            return Ok(SpacerResult::Unknown);
        }

        // If preprocessing proved no query is reachable from initial states,
        // the system is immediately Safe.
        if self.query_rules.is_empty() {
            return Ok(SpacerResult::Safe);
        }

        // Level 0: check whether any ground query or 0-step init query is
        // already satisfiable.
        if self.check_queries_at_level_zero()? {
            return Ok(SpacerResult::Unsafe);
        }

        // Seed 1-inductive top-level conjuncts of `Init(P)` directly at
        // `INFTY_LEVEL` so obvious init invariants need not be rediscovered.
        if self.config.use_inductive_gen {
            self.seed_inductive_init_lemmas()?;
        }

        // Advance from F_0 (= Init) to F_1.
        self.frames.next_level();
        self.stats.num_frames = self.stats.num_frames.saturating_add(1);

        // Main PDR/Spacer loop at `current_level >= 1`.
        let started = nixie_time::Instant::now();
        loop {
            self.check_limits()?;
            if tracing::enabled!(tracing::Level::TRACE) {
                self.trace_progress("level", started);
            }

            match self.check_and_block_queries()? {
                QueryCheckResult::Unsafe => return Ok(SpacerResult::Unsafe),
                QueryCheckResult::Unreachable => {
                    if self.propagate()? {
                        return Ok(SpacerResult::Safe);
                    }
                    self.frames.next_level();
                    self.stats.num_frames = self.stats.num_frames.saturating_add(1);
                }
            }
        }
    }

    /// Initialize frames, normalized rules, and initial reach facts.
    ///
    /// Returns `Ok(false)` if a rule references an unknown predicate or has an
    /// argument-arity mismatch (caller surfaces `Unknown`).
    fn initialize(&mut self) -> Result<bool, SpacerError> {
        self.norm_rules.clear();
        self.rules_by_head.clear();
        self.query_rules.clear();
        self.active_preds.clear();
        self.init_models.clear();
        self.lemma_log.clear();
        self.rule_solvers.clear();
        self.init_solvers.clear();
        self.frame_solvers.clear();
        self.cube_history.clear();
        self.tried_conjectures.clear();

        for pred in self.system.predicates() {
            self.frames.get_or_create(pred.id);
        }

        // Collect rule snapshots up front to release the immutable borrow on `self.system`.
        let raw_rules: Vec<(
            RuleId,
            SmallVec<[(PredId, SmallVec<[TermId; 4]>); 2]>,
            Option<(PredId, SmallVec<[TermId; 4]>)>,
            TermId,
        )> = self
            .system
            .rules()
            .map(|rule| {
                let body_preds = rule
                    .body
                    .predicates
                    .iter()
                    .map(|app| (app.pred, app.args.clone()))
                    .collect();
                let head = rule
                    .head
                    .as_predicate()
                    .map(|app| (app.pred, app.args.clone()));
                (rule.id, body_preds, head, rule.body.constraint)
            })
            .collect();

        let mut normalized: Vec<NormRule> = Vec::with_capacity(raw_rules.len());
        for (rule_idx, (rule_id, orig_body, orig_head, orig_constraint)) in
            raw_rules.into_iter().enumerate()
        {
            let Some(norm) = self.normalize_rule(
                rule_idx,
                rule_id,
                &orig_body,
                orig_head.as_ref(),
                orig_constraint,
            ) else {
                return Ok(false);
            };
            normalized.push(norm);
        }

        // Run sound CHC preprocessing: COI / reachability pruning and
        // non-recursive predicate inlining.
        preprocess::preprocess(&mut normalized, self.terms, &mut self.aux_counter);

        self.smt_logic = detect_chc_logic(self.terms, &normalized);

        let mut active_set: FxHashSet<PredId> = FxHashSet::default();
        for norm in normalized {
            let idx = self.norm_rules.len();
            for &(bp, _) in &norm.body_preds {
                active_set.insert(bp);
            }
            match &norm.head {
                Some((head_pred, head_args)) => {
                    active_set.insert(*head_pred);
                    self.rules_by_head.entry(*head_pred).or_default().push(idx);
                    if norm.body_preds.is_empty() {
                        let cur = canon_cur_vars(self.terms, self.system, *head_pred);
                        let init_fact = if head_args.is_empty() {
                            norm.constraint
                        } else if let Some(subst) = var_subst(self.terms, head_args, &cur) {
                            self.terms.substitute(norm.constraint, &subst)
                        } else {
                            return Ok(false);
                        };
                        self.reach_facts
                            .add(*head_pred, init_fact, norm.rule_id, true);
                        self.stats.num_under_approx_states =
                            self.stats.num_under_approx_states.saturating_add(1);
                    }
                }
                None => {
                    self.query_rules.push(idx);
                }
            }
            self.norm_rules.push(norm);
        }

        self.active_preds = self
            .system
            .predicates()
            .map(|p| p.id)
            .filter(|id| active_set.contains(id))
            .collect();

        Ok(true)
    }

    /// Normalize one rule so every body predicate application and head
    /// predicate application carries distinct plain variables that are
    /// pairwise disjoint across the entire rule and disjoint from Spacer's
    /// internal `__sp_*` namespace.
    fn normalize_rule(
        &mut self,
        rule_idx: usize,
        rule_id: RuleId,
        orig_body: &[(PredId, SmallVec<[TermId; 4]>)],
        orig_head: Option<&(PredId, SmallVec<[TermId; 4]>)>,
        orig_constraint: TermId,
    ) -> Option<NormRule> {
        // Rename any user variable whose name starts with `__sp_` so it can
        // never alias canonical or rule-fresh variables.
        let mut sanitize: FxHashMap<TermId, TermId> = FxHashMap::default();
        let mut scan_terms: Vec<TermId> = vec![orig_constraint];
        for (_, args) in orig_body {
            scan_terms.extend(args.iter().copied());
        }
        if let Some((_, hargs)) = orig_head {
            scan_terms.extend(hargs.iter().copied());
        }
        for t in scan_terms {
            for v in collect_free_vars(t, self.terms) {
                if sanitize.contains_key(&v) {
                    continue;
                }
                if let Some(node) = self.terms.get(v)
                    && let TermKind::Var(spur) = node.kind
                    && self.terms.resolve_str(spur).starts_with("__sp_")
                {
                    let fresh_name = format!("__sp_u#{rule_idx}#{}", v.raw());
                    let sort = node.sort;
                    let fresh = self.terms.mk_var(&fresh_name, sort);
                    sanitize.insert(v, fresh);
                }
            }
        }

        let constraint_base = if sanitize.is_empty() {
            orig_constraint
        } else {
            self.terms.substitute(orig_constraint, &sanitize)
        };

        let mut claimed: FxHashSet<TermId> = FxHashSet::default();
        let mut extra_eqs: Vec<TermId> = Vec::new();
        let mut body_preds: SmallVec<[(PredId, SmallVec<[TermId; 4]>); 2]> = SmallVec::new();

        for (body_idx, (pred_id, orig_args)) in orig_body.iter().enumerate() {
            let params: SmallVec<[nixie_core::sort::SortId; 4]> =
                self.system.get_predicate(*pred_id)?.params.clone();
            if orig_args.len() != params.len() {
                return None;
            }
            let mut norm_args: SmallVec<[TermId; 4]> = SmallVec::with_capacity(params.len());
            for (slot, (&arg, &sort)) in orig_args.iter().zip(params.iter()).enumerate() {
                let arg = if sanitize.is_empty() {
                    arg
                } else {
                    self.terms.substitute(arg, &sanitize)
                };
                let is_plain_var =
                    matches!(self.terms.get(arg).map(|t| &t.kind), Some(TermKind::Var(_)));
                if is_plain_var && claimed.insert(arg) {
                    norm_args.push(arg);
                } else {
                    let fresh_name = format!("__sp_rb#{rule_idx}#{body_idx}#{slot}");
                    let fresh = self.terms.mk_var(&fresh_name, sort);
                    claimed.insert(fresh);
                    let eq = self.terms.mk_eq(fresh, arg);
                    extra_eqs.push(eq);
                    norm_args.push(fresh);
                }
            }
            body_preds.push((*pred_id, norm_args));
        }

        let head = if let Some((head_pred, orig_hargs)) = orig_head {
            let params: SmallVec<[nixie_core::sort::SortId; 4]> =
                self.system.get_predicate(*head_pred)?.params.clone();
            if orig_hargs.len() != params.len() {
                return None;
            }
            let mut norm_hargs: SmallVec<[TermId; 4]> = SmallVec::with_capacity(params.len());
            for (slot, (&arg, &sort)) in orig_hargs.iter().zip(params.iter()).enumerate() {
                let arg = if sanitize.is_empty() {
                    arg
                } else {
                    self.terms.substitute(arg, &sanitize)
                };
                let is_plain_var =
                    matches!(self.terms.get(arg).map(|t| &t.kind), Some(TermKind::Var(_)));
                if is_plain_var && claimed.insert(arg) {
                    norm_hargs.push(arg);
                } else {
                    let fresh_name = format!("__sp_rh#{rule_idx}#{slot}");
                    let fresh = self.terms.mk_var(&fresh_name, sort);
                    claimed.insert(fresh);
                    let eq = self.terms.mk_eq(fresh, arg);
                    extra_eqs.push(eq);
                    norm_hargs.push(fresh);
                }
            }
            Some((*head_pred, norm_hargs))
        } else {
            None
        };

        let constraint = if extra_eqs.is_empty() {
            constraint_base
        } else {
            let mut all = Vec::with_capacity(extra_eqs.len() + 1);
            if constraint_base != self.terms.mk_true() {
                all.push(constraint_base);
            }
            all.extend(extra_eqs);
            if all.len() == 1 {
                all[0]
            } else {
                self.terms.mk_and(all)
            }
        };

        Some(NormRule {
            rule_id,
            body_preds,
            head,
            constraint,
        })
    }

    /// Instantiate a state formula (expressed in `pred`'s canonical current
    /// variables plus any rule-local auxiliary variables) onto `target_args`,
    /// freshly renaming every auxiliary variable so multiple occurrences never
    /// share an existential witness.
    fn instantiate_state_formula(
        &mut self,
        pred: PredId,
        formula: TermId,
        target_args: &[TermId],
    ) -> TermId {
        if formula == self.terms.mk_true() || formula == self.terms.mk_false() {
            return formula;
        }
        let cur = canon_cur_vars(self.terms, self.system, pred);
        let free = collect_free_vars(formula, self.terms);
        if free.is_empty() {
            return formula;
        }

        let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        let cur_set: FxHashSet<TermId> = cur.iter().copied().collect();
        for (&c, &t) in cur.iter().zip(target_args.iter()) {
            subst.insert(c, t);
        }

        let mut aux_tag: Option<u64> = None;
        for v in free {
            if cur_set.contains(&v) {
                continue;
            }
            let tag = *aux_tag.get_or_insert_with(|| self.next_aux_tag());
            if let Some(sort) = self.terms.get(v).map(|t| t.sort) {
                let name = format!("__sp_aux#{tag}#{}", v.raw());
                let fresh = self.terms.mk_var(&name, sort);
                subst.insert(v, fresh);
            }
        }

        self.terms.substitute(formula, &subst)
    }

    /// Instantiate the over-approximation frame `F_level(pred)` onto `target_args`.
    ///
    /// At `level == 0`, `F_0(pred)` is exact `Init(pred)` (disjunction of init
    /// rules, or `false` if `pred` has no init rules). At `level >= 1`,
    /// `F_level(pred)` is the conjunction of all active lemmas at `>= level`.
    fn effective_frame_at(&mut self, pred: PredId, level: u32, target_args: &[TermId]) -> TermId {
        if level == 0 {
            let init_facts: Vec<TermId> = self
                .reach_facts
                .for_pred(pred)
                .filter(|f| f.is_init())
                .map(|f| f.fact)
                .collect();
            if init_facts.is_empty() {
                return self.terms.mk_false();
            }
            let inst: Vec<TermId> = init_facts
                .into_iter()
                .map(|f| self.instantiate_state_formula(pred, f, target_args))
                .collect();
            return if inst.len() == 1 {
                inst[0]
            } else {
                self.terms.mk_or(inst)
            };
        }

        let frame = self.build_frame_formula(pred, level);
        self.instantiate_state_formula(pred, frame, target_args)
    }

    /// Instantiate the under-approximation disjunction `R(pred)` onto `target_args`.
    ///
    /// Returns `None` when no reach fact is known yet for `pred` (`R(pred) = false`).
    fn reach_formula_at(&mut self, pred: PredId, target_args: &[TermId]) -> Option<TermId> {
        let facts: Vec<TermId> = self.reach_facts.for_pred(pred).map(|f| f.fact).collect();
        if facts.is_empty() {
            return None;
        }
        let inst: Vec<TermId> = facts
            .into_iter()
            .map(|f| self.instantiate_state_formula(pred, f, target_args))
            .collect();
        Some(if inst.len() == 1 {
            inst[0]
        } else {
            self.terms.mk_or(inst)
        })
    }

    /// Check all queries at level 0 (`F_0 = Init`). Any SAT query is an
    /// immediate genuine counterexample (`Unsafe`).
    fn check_queries_at_level_zero(&mut self) -> Result<bool, SpacerError> {
        let queries = self.query_rules.clone();
        for q_idx in queries {
            self.check_limits()?;
            let rule = self.norm_rules[q_idx].clone();
            let mut assertions = Vec::with_capacity(rule.body_preds.len() + 1);
            let mut impossible = false;
            for (b_pred, b_args) in &rule.body_preds {
                let f0 = self.effective_frame_at(*b_pred, 0, b_args);
                if f0 == self.terms.mk_false() {
                    impossible = true;
                    break;
                }
                assertions.push(f0);
            }
            if impossible {
                continue;
            }
            assertions.push(rule.constraint);
            let mut smt = SmtSolver::with_limits_and_logic(
                self.terms,
                self.system,
                &self.limits,
                self.smt_logic,
            );
            let is_sat = smt.check_sat_fresh(&assertions)?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if is_sat {
                self.record_direct_counterexample(rule.rule_id, rule.constraint);
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Check every query at `current_level` and recursively block or witness
    /// any reachable proof obligation until all queries are unreachable at
    /// `current_level` or a genuine counterexample is found.
    fn check_and_block_queries(&mut self) -> Result<QueryCheckResult, SpacerError> {
        let level = self.frames.current_level();
        let queries = self.query_rules.clone();

        for q_idx in queries {
            let rule = self.norm_rules[q_idx].clone();
            if rule.body_preds.is_empty() {
                // Ground query already checked at level 0.
                continue;
            }

            loop {
                self.check_limits()?;
                match self.probe_rule(q_idx, &rule, level, &[])? {
                    RuleProbe::Blocked(_) => break,
                    RuleProbe::Reachable(_) => {
                        self.record_direct_counterexample(rule.rule_id, rule.constraint);
                        return Ok(QueryCheckResult::Unsafe);
                    }
                    RuleProbe::NeedChild {
                        body_pred,
                        child_post,
                    } => {
                        let before_log = self.lemma_log_len(body_pred);
                        let before_reach = self.reach_fact_count(body_pred);

                        let pob_id = self.pobs.create(body_pred, child_post, level, 0);
                        self.stats.num_pobs = self.stats.num_pobs.saturating_add(1);
                        let _ = self.block_at_depth(pob_id, 0)?;

                        let after_log = self.lemma_log_len(body_pred);
                        let after_reach = self.reach_fact_count(body_pred);
                        if after_log == before_log && after_reach == before_reach {
                            debug!(
                                "Spacer: no progress blocking query child POB on {:?} at level {}",
                                body_pred, level
                            );
                            return Err(SpacerError::ResourceLimit);
                        }
                    }
                }
            }
        }

        Ok(QueryCheckResult::Unreachable)
    }

    /// Probe whether `rule` can fire at frame `body_level` (with optional head
    /// post-condition `post_h`, expressed in `rule.head`'s variables).
    ///
    /// Implements Spacer's mixed over-/under-approximation rule:
    /// - If `F_{body_level}(B_0) ∧ … ∧ F_{body_level}(B_{m-1}) ∧ C ∧ post_h`
    ///   is UNSAT, returns [`RuleProbe::Blocked`].
    /// - Otherwise finds the largest prefix `k ∈ 0..=m` where
    ///   `R(B_0) ∧ … ∧ R(B_{k-1}) ∧ F_{body_level}(B_k) ∧ … ∧ C ∧ post_h` is
    ///   SAT:
    ///   - If `k == m` (or `body_level == 0`, where `F_0 ⊆ R`), projects a new
    ///     reach fact for the head (if any) and returns [`RuleProbe::Reachable`].
    ///   - Otherwise projects all variables except `a_k` out of the peer
    ///     formula (`R(B_0) ∧ … ∧ R(B_{k-1}) ∧ F(B_{k+1}) ∧ … ∧ C ∧ post_h`)
    ///     and returns [`RuleProbe::NeedChild`] for `B_k`.
    fn take_rule_solver(&mut self, r_idx: usize) -> RuleSolver {
        if let Some(rs) = self.rule_solvers.remove(&r_idx) {
            return rs;
        }
        let rule = self.norm_rules[r_idx].clone();
        let mut init_formulas = Vec::with_capacity(rule.body_preds.len());
        for (b_pred, b_args) in &rule.body_preds {
            init_formulas.push(self.effective_frame_at(*b_pred, 0, b_args));
        }
        RuleSolver::new(r_idx, &rule, &init_formulas, self.smt_logic, self.terms)
    }

    fn return_rule_solver(&mut self, r_idx: usize, rs: RuleSolver) {
        const MAX_CACHED_RULE_SOLVERS: usize = 128;
        const MAX_QUERIES_PER_SOLVER: u32 = 4000;
        if rs.queries < MAX_QUERIES_PER_SOLVER
            && (self.rule_solvers.len() < MAX_CACHED_RULE_SOLVERS
                || self.rule_solvers.contains_key(&r_idx))
        {
            self.rule_solvers.insert(r_idx, rs);
        }
    }

    fn take_init_solver(&mut self, pred: PredId) -> InitSolver {
        if let Some(is) = self.init_solvers.remove(&pred) {
            return is;
        }
        let cur = canon_cur_vars(self.terms, self.system, pred);
        let init_f = self.effective_frame_at(pred, 0, &cur);
        InitSolver::new(init_f, self.smt_logic, self.terms)
    }

    fn return_init_solver(&mut self, pred: PredId, is: InitSolver) {
        const MAX_QUERIES_PER_SOLVER: u32 = 4000;
        if is.queries < MAX_QUERIES_PER_SOLVER {
            self.init_solvers.insert(pred, is);
        }
    }

    fn take_frame_solver(&mut self, pred: PredId) -> FrameSolver {
        if let Some(fs) = self.frame_solvers.remove(&pred) {
            return fs;
        }
        FrameSolver::new(pred, self.smt_logic)
    }

    fn return_frame_solver(&mut self, pred: PredId, fs: FrameSolver) {
        const MAX_QUERIES_PER_SOLVER: u32 = 4000;
        if fs.queries < MAX_QUERIES_PER_SOLVER {
            self.frame_solvers.insert(pred, fs);
        }
    }

    fn record_lemma_in_log(&mut self, pred: PredId, level: u32, formula: TermId) {
        if level >= 1 {
            self.lemma_log
                .entry(pred)
                .or_default()
                .push((level, formula));
        }
    }

    /// Probe whether `rule` (index `r_idx`) can fire at frame `body_level`
    /// with head post-condition literals `post_lits_h` (empty for queries).
    ///
    /// Uses the persistent incremental [`RuleSolver`] for `r_idx` so the
    /// transition constraint is encoded once and learned clauses persist across
    /// queries; on `Unsat`, returns the assumption UNSAT core within
    /// `post_lits_h`.
    fn probe_rule(
        &mut self,
        r_idx: usize,
        rule: &NormRule,
        body_level: u32,
        post_lits_h: &[TermId],
    ) -> Result<RuleProbe, SpacerError> {
        let m = rule.body_preds.len();
        debug_assert!(m >= 1);

        let max_possible_k = rule
            .body_preds
            .iter()
            .take_while(|(p, _)| self.reach_fact_count(*p) > 0)
            .count();

        // 1. Check all-over-approximation (`k = 0`) using persistent `RuleSolver`.
        let mut rs = self.take_rule_solver(r_idx);
        rs.sync_frames(&self.lemma_log, self.system, self.terms);
        let base_res =
            rs.check_with_frame_and_cube(body_level, &[], post_lits_h, &self.limits, self.terms);
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);

        match base_res {
            IncCheckResult::Unsat(core) => {
                self.return_rule_solver(r_idx, rs);
                return Ok(RuleProbe::Blocked(Some(core)));
            }
            IncCheckResult::Unknown => {
                // Drop solver on non-deadline unknown and fall back to fresh SMT.
                if self.limits.stopped() {
                    return Err(SpacerError::Smt(SmtError::Unknown));
                }
                return self.probe_rule_fresh(rule, body_level, post_lits_h);
            }
            IncCheckResult::Sat => {}
        }

        // Helper: conjunct `post_lits_h` only when needed for MBP on SAT.
        let post_h = match post_lits_h.len() {
            0 => None,
            1 => Some(post_lits_h[0]),
            _ => Some(self.terms.mk_and(post_lits_h.iter().copied())),
        };

        // At `body_level == 0`, `F_0(B_i) == Init(B_i) ⊆ R(B_i)` for every `i`,
        // so SAT already witnesses a genuine reach fact for the head!
        // Reuse `rs.init_formulas` verbatim so any fresh auxiliary variables
        // match the exact variables in `rs.solver`'s SAT model.
        if body_level == 0 {
            let new_reach = if let Some((head_pred, head_args)) = &rule.head {
                let mut reach_conj = Vec::with_capacity(m + 1);
                reach_conj.extend(rs.init_formulas.iter().copied());
                reach_conj.push(rule.constraint);
                let formula = if reach_conj.len() == 1 {
                    reach_conj[0]
                } else {
                    self.terms.mk_and(reach_conj)
                };
                let projected =
                    mbp::project_with_solver(&rs.solver, self.terms, formula, head_args)
                        .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                let cur = canon_cur_vars(self.terms, self.system, *head_pred);
                let canon = if head_args.is_empty() {
                    projected
                } else {
                    let subst = var_subst(self.terms, head_args, &cur)
                        .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                    self.terms.substitute(projected, &subst)
                };
                Some((*head_pred, canon))
            } else {
                None
            };
            self.return_rule_solver(r_idx, rs);
            return Ok(RuleProbe::Reachable(new_reach));
        }

        // Build peer frame formulas `F_{body_level}(B_1..B_{m-1})` ONLY when
        // `m > 1` (skipped entirely for linear rules!).
        let mut peer_f_terms: Vec<TermId> = Vec::with_capacity(m.saturating_sub(1));
        for (b_pred, b_args) in rule.body_preds.iter().skip(1) {
            peer_f_terms.push(self.effective_frame_at(*b_pred, body_level, b_args));
        }

        // Project the `k = 0` child POB directly from `rs.solver`'s model BEFORE
        // running any `k >= 1` mixed-body queries.
        let (b0_pred, b0_args) = &rule.body_preds[0];
        let fallback_child_post = {
            let mut peer = Vec::with_capacity(m + 1);
            peer.extend(peer_f_terms.iter().copied());
            peer.push(rule.constraint);
            if let Some(p) = post_h {
                peer.push(p);
            }
            let formula = if peer.len() == 1 {
                peer[0]
            } else {
                self.terms.mk_and(peer)
            };
            mbp::project_with_solver(&rs.solver, self.terms, formula, b0_args).and_then(
                |projected| {
                    let cur = canon_cur_vars(self.terms, self.system, *b0_pred);
                    if b0_args.is_empty() {
                        Some(projected)
                    } else {
                        let subst = var_subst(self.terms, b0_args, &cur)?;
                        Some(self.terms.substitute(projected, &subst))
                    }
                },
            )
        };

        // Fast path: if `R(B_0)` is empty, no `k >= 1` can be SAT.
        if max_possible_k == 0 {
            self.return_rule_solver(r_idx, rs);
            let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
            return Ok(RuleProbe::NeedChild {
                body_pred: *b0_pred,
                child_post,
            });
        }

        // Instantiate `R(B_0) .. R(B_{max_possible_k - 1})`.
        let mut r_inst: Vec<TermId> = Vec::with_capacity(max_possible_k);
        for (b_pred, b_args) in rule.body_preds.iter().take(max_possible_k) {
            let Some(rf) = self.reach_formula_at(*b_pred, b_args) else {
                break;
            };
            r_inst.push(rf);
        }
        let usable_k = r_inst.len();

        // Try `k` from `usable_k` down to `1` on the same persistent `RuleSolver`.
        for k in (1..=usable_k).rev() {
            let mixed_res = rs.check_with_mixed_body(
                &r_inst[..k],
                body_level,
                post_lits_h,
                &self.limits,
                self.terms,
            );
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            match mixed_res {
                IncCheckResult::Unsat(_) => continue,
                IncCheckResult::Unknown => {
                    if self.limits.stopped() {
                        return Err(SpacerError::Smt(SmtError::Unknown));
                    }
                    continue;
                }
                IncCheckResult::Sat => {}
            }

            if k == m {
                let new_reach = if let Some((head_pred, head_args)) = &rule.head {
                    let mut reach_conj = Vec::with_capacity(m + 1);
                    reach_conj.extend(r_inst[..m].iter().copied());
                    reach_conj.push(rule.constraint);
                    let formula = if reach_conj.len() == 1 {
                        reach_conj[0]
                    } else {
                        self.terms.mk_and(reach_conj)
                    };
                    let projected =
                        mbp::project_with_solver(&rs.solver, self.terms, formula, head_args)
                            .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                    let cur = canon_cur_vars(self.terms, self.system, *head_pred);
                    let canon = if head_args.is_empty() {
                        projected
                    } else {
                        let subst = var_subst(self.terms, head_args, &cur)
                            .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                        self.terms.substitute(projected, &subst)
                    };
                    Some((*head_pred, canon))
                } else {
                    None
                };
                self.return_rule_solver(r_idx, rs);
                return Ok(RuleProbe::Reachable(new_reach));
            }

            // `k < m`: project onto `B_k` (`a_k`), excluding `F(B_k)` itself.
            let (bk_pred, bk_args) = &rule.body_preds[k];
            let mut peer = Vec::with_capacity(m + 1);
            peer.extend(r_inst[..k].iter().copied());
            peer.extend(peer_f_terms[k..].iter().copied());
            peer.push(rule.constraint);
            if let Some(p) = post_h {
                peer.push(p);
            }
            let formula = if peer.len() == 1 {
                peer[0]
            } else {
                self.terms.mk_and(peer)
            };
            let projected = mbp::project_with_solver(&rs.solver, self.terms, formula, bk_args)
                .ok_or(SpacerError::Smt(SmtError::Unknown))?;
            let cur = canon_cur_vars(self.terms, self.system, *bk_pred);
            let child_post = if bk_args.is_empty() {
                projected
            } else {
                let subst = var_subst(self.terms, bk_args, &cur)
                    .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                self.terms.substitute(projected, &subst)
            };
            self.return_rule_solver(r_idx, rs);
            return Ok(RuleProbe::NeedChild {
                body_pred: *bk_pred,
                child_post,
            });
        }

        self.return_rule_solver(r_idx, rs);
        let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
        Ok(RuleProbe::NeedChild {
            body_pred: *b0_pred,
            child_post,
        })
    }

    /// Fresh-solver fallback for [`Self::probe_rule`] when the incremental
    /// solver returns a non-deadline `Unknown` (e.g. a strict-real model
    /// refutation that requires model-blocking rounds).
    fn probe_rule_fresh(
        &mut self,
        rule: &NormRule,
        body_level: u32,
        post_lits_h: &[TermId],
    ) -> Result<RuleProbe, SpacerError> {
        let m = rule.body_preds.len();
        let mut f_terms: Vec<TermId> = Vec::with_capacity(m);
        for (b_pred, b_args) in &rule.body_preds {
            let f = self.effective_frame_at(*b_pred, body_level, b_args);
            if f == self.terms.mk_false() {
                return Ok(RuleProbe::Blocked(None));
            }
            f_terms.push(f);
        }
        let post_h = match post_lits_h.len() {
            0 => None,
            1 => Some(post_lits_h[0]),
            _ => Some(self.terms.mk_and(post_lits_h.iter().copied())),
        };
        let mut base_assertions = Vec::with_capacity(m + 2);
        base_assertions.extend(f_terms.iter().copied());
        base_assertions.push(rule.constraint);
        if let Some(p) = post_h {
            base_assertions.push(p);
        }

        let max_possible_k = rule
            .body_preds
            .iter()
            .take_while(|(p, _)| self.reach_fact_count(*p) > 0)
            .count();

        let mut smt_base =
            SmtSolver::with_limits_and_logic(self.terms, self.system, &self.limits, self.smt_logic);
        for &a in &base_assertions {
            smt_base.assert(a);
        }
        let sat_base = smt_base.check_sat()?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        if !sat_base {
            return Ok(RuleProbe::Blocked(None));
        }
        if body_level == 0 {
            let new_reach = if let Some((head_pred, head_args)) = &rule.head {
                let mut reach_conj = Vec::with_capacity(m + 1);
                reach_conj.extend(f_terms.iter().copied());
                reach_conj.push(rule.constraint);
                let formula = if reach_conj.len() == 1 {
                    reach_conj[0]
                } else {
                    smt_base.terms().mk_and(reach_conj)
                };
                let projected = mbp::project(&mut smt_base, formula, head_args)
                    .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                let cur = canon_cur_vars(smt_base.terms(), self.system, *head_pred);
                let canon = if head_args.is_empty() {
                    projected
                } else {
                    let subst = var_subst(smt_base.terms(), head_args, &cur)
                        .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                    smt_base.terms().substitute(projected, &subst)
                };
                Some((*head_pred, canon))
            } else {
                None
            };
            return Ok(RuleProbe::Reachable(new_reach));
        }

        let (b0_pred, b0_args) = &rule.body_preds[0];
        let fallback_child_post = {
            let mut peer = Vec::with_capacity(m + 1);
            peer.extend(f_terms[1..].iter().copied());
            peer.push(rule.constraint);
            if let Some(p) = post_h {
                peer.push(p);
            }
            let formula = if peer.len() == 1 {
                peer[0]
            } else {
                smt_base.terms().mk_and(peer)
            };
            mbp::project(&mut smt_base, formula, b0_args).and_then(|projected| {
                let cur = canon_cur_vars(smt_base.terms(), self.system, *b0_pred);
                if b0_args.is_empty() {
                    Some(projected)
                } else {
                    let subst = var_subst(smt_base.terms(), b0_args, &cur)?;
                    Some(smt_base.terms().substitute(projected, &subst))
                }
            })
        };

        if max_possible_k == 0 {
            let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
            return Ok(RuleProbe::NeedChild {
                body_pred: *b0_pred,
                child_post,
            });
        }
        drop(smt_base);

        let mut r_inst: Vec<TermId> = Vec::with_capacity(max_possible_k);
        for (b_pred, b_args) in rule.body_preds.iter().take(max_possible_k) {
            let Some(rf) = self.reach_formula_at(*b_pred, b_args) else {
                break;
            };
            r_inst.push(rf);
        }
        let usable_k = r_inst.len();

        for k in (1..=usable_k).rev() {
            let mut assertions = Vec::with_capacity(m + 2);
            assertions.extend(r_inst[..k].iter().copied());
            assertions.extend(f_terms[k..].iter().copied());
            assertions.push(rule.constraint);
            if let Some(p) = post_h {
                assertions.push(p);
            }
            let mut smt = SmtSolver::with_limits_and_logic(
                self.terms,
                self.system,
                &self.limits,
                self.smt_logic,
            );
            for &a in &assertions {
                smt.assert(a);
            }
            let is_sat = smt.check_sat()?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if !is_sat {
                continue;
            }
            if k == m {
                let new_reach = if let Some((head_pred, head_args)) = &rule.head {
                    let mut reach_conj = Vec::with_capacity(m + 1);
                    reach_conj.extend(r_inst[..m].iter().copied());
                    reach_conj.push(rule.constraint);
                    let formula = if reach_conj.len() == 1 {
                        reach_conj[0]
                    } else {
                        smt.terms().mk_and(reach_conj)
                    };
                    let projected = mbp::project(&mut smt, formula, head_args)
                        .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                    let cur = canon_cur_vars(smt.terms(), self.system, *head_pred);
                    let canon = if head_args.is_empty() {
                        projected
                    } else {
                        let subst = var_subst(smt.terms(), head_args, &cur)
                            .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                        smt.terms().substitute(projected, &subst)
                    };
                    Some((*head_pred, canon))
                } else {
                    None
                };
                return Ok(RuleProbe::Reachable(new_reach));
            }
            let (bk_pred, bk_args) = &rule.body_preds[k];
            let mut peer = Vec::with_capacity(m + 1);
            peer.extend(r_inst[..k].iter().copied());
            peer.extend(f_terms[(k + 1)..].iter().copied());
            peer.push(rule.constraint);
            if let Some(p) = post_h {
                peer.push(p);
            }
            let formula = if peer.len() == 1 {
                peer[0]
            } else {
                smt.terms().mk_and(peer)
            };
            let projected = mbp::project(&mut smt, formula, bk_args)
                .ok_or(SpacerError::Smt(SmtError::Unknown))?;
            let cur = canon_cur_vars(smt.terms(), self.system, *bk_pred);
            let child_post = if bk_args.is_empty() {
                projected
            } else {
                let subst = var_subst(smt.terms(), bk_args, &cur)
                    .ok_or(SpacerError::Smt(SmtError::Unknown))?;
                smt.terms().substitute(projected, &subst)
            };
            return Ok(RuleProbe::NeedChild {
                body_pred: *bk_pred,
                child_post,
            });
        }

        let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
        Ok(RuleProbe::NeedChild {
            body_pred: *b0_pred,
            child_post,
        })
    }

    /// Recursively block a proof obligation or prove it reachable by deriving
    /// a new reach fact.
    fn block_at_depth(&mut self, pob_id: PobId, depth: usize) -> Result<BlockResult, SpacerError> {
        nixie_core::stack_guard!(Err(SpacerError::ResourceLimit));
        if depth > BLOCK_RECURSION_LIMIT {
            return Err(SpacerError::ResourceLimit);
        }
        if depth > self.stats.max_depth {
            self.stats.max_depth = depth;
        }
        if tracing::enabled!(tracing::Level::DEBUG) && self.stats.num_pobs.is_multiple_of(200) {
            self.debug_progress();
        }
        self.check_limits()?;

        let (level, pred, post) = {
            let pob = self
                .pobs
                .get(pob_id)
                .ok_or_else(|| SpacerError::Internal("POB not found".to_string()))?;
            (pob.level(), pob.pred, pob.post)
        };

        if tracing::enabled!(tracing::Level::TRACE) {
            trace!(
                "Spacer: pob {:?} {:?} level {} depth {} post {}",
                pob_id,
                pred,
                level,
                depth,
                self.render(post)
            );
        }

        // 1. Already blocked by `F_level(pred)`?
        if level >= 1 && self.is_blocked_by_frame(pred, post, level)? {
            self.stats.num_blocked = self.stats.num_blocked.saturating_add(1);
            return Ok(BlockResult::Blocked);
        }

        // 2. Already covered by an existing reach fact `R(pred)` (which includes Init)?
        if self.is_reach_covered(pred, post)? {
            self.stats.num_under_approx_hits = self.stats.num_under_approx_hits.saturating_add(1);
            return Ok(BlockResult::Reachable);
        }

        // 3. Level 0: only init facts exist, and `is_reach_covered` already
        // checked them.
        if level == 0 {
            let lemma = self.generalize_blocking_lemma_with_core(pob_id, None, None)?;
            let lemma_id = self.add_lemma_dedup(pred, lemma, level);
            self.pobs.close(pob_id, lemma_id);
            self.stats.num_blocked = self.stats.num_blocked.saturating_add(1);
            return Ok(BlockResult::Blocked);
        }

        // 4. `level >= 1`: probe every transition rule with head `pred`,
        // collecting the union of per-rule UNSAT cores within `post_lits` so
        // MIC starts from the already-refuted subcube instead of all literals.
        let post_lits = extract_cube(self.terms, post);
        let mut union_core = vec![false; post_lits.len()];
        let mut have_exact_core = !post_lits.is_empty();

        let rule_indices = self.rules_by_head.get(&pred).cloned().unwrap_or_default();
        for r_idx in rule_indices {
            let rule = self.norm_rules[r_idx].clone();
            if rule.body_preds.is_empty() {
                // Init rules are already covered by step 2 (`R(pred)`).
                continue;
            }
            let Some((_, head_args)) = &rule.head else {
                continue;
            };
            let post_lits_h: Vec<TermId> = if head_args.is_empty() {
                post_lits.clone()
            } else {
                let cur = canon_cur_vars(self.terms, self.system, pred);
                match var_subst(self.terms, &cur, head_args) {
                    Some(subst) => post_lits
                        .iter()
                        .map(|&l| self.terms.substitute(l, &subst))
                        .collect(),
                    None => post_lits.clone(),
                }
            };

            loop {
                self.check_limits()?;
                match self.probe_rule(r_idx, &rule, level - 1, &post_lits_h)? {
                    RuleProbe::Blocked(core) => {
                        match core {
                            Some(idxs) => {
                                for i in idxs {
                                    if i < union_core.len() {
                                        union_core[i] = true;
                                    }
                                }
                            }
                            None => have_exact_core = false,
                        }
                        break;
                    }
                    RuleProbe::Reachable(Some((h_pred, new_fact))) => {
                        self.add_reach_fact_dedup(h_pred, new_fact, rule.rule_id);
                        return Ok(BlockResult::Reachable);
                    }
                    RuleProbe::Reachable(None) => {
                        return Ok(BlockResult::Reachable);
                    }
                    RuleProbe::NeedChild {
                        body_pred,
                        child_post,
                    } => {
                        let before_log = self.lemma_log_len(body_pred);
                        let before_reach = self.reach_fact_count(body_pred);

                        let child_pob = self.pobs.create_derived(
                            body_pred,
                            child_post,
                            level - 1,
                            (depth + 1) as u32,
                            pob_id,
                        );
                        self.stats.num_pobs = self.stats.num_pobs.saturating_add(1);
                        let _ = self.block_at_depth(child_pob, depth + 1)?;

                        let after_log = self.lemma_log_len(body_pred);
                        let after_reach = self.reach_fact_count(body_pred);
                        if after_log == before_log && after_reach == before_reach {
                            debug!(
                                "Spacer: no progress blocking child POB on {:?} at level {}",
                                body_pred,
                                level - 1
                            );
                            return Err(SpacerError::ResourceLimit);
                        }
                    }
                }
            }
        }

        // All transition rules with head `pred` are UNSAT from `F_{level-1}`:
        // generalize `¬post` starting from its UNSAT core, then push it as
        // high as consecution allows (up to `current_level`).
        let initial_core = have_exact_core.then(|| {
            union_core
                .iter()
                .enumerate()
                .filter_map(|(i, &in_c)| in_c.then_some(i))
                .collect::<Vec<usize>>()
        });
        let lemma =
            self.generalize_blocking_lemma_with_core(pob_id, Some(&post_lits), initial_core)?;
        let current_level = self.frames.current_level();
        let mut target_level = level;
        while target_level < current_level {
            match self.check_consecution(pred, lemma, target_level, true) {
                Ok(true) => target_level += 1,
                Ok(false) => break,
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => break,
                Err(e) => return Err(e),
            }
        }
        let lemma_id = self.add_lemma_dedup(pred, lemma, target_level);
        if tracing::enabled!(tracing::Level::TRACE) {
            trace!(
                "Spacer: blocked {:?} {:?} at {} -> lemma {:?} at {}: {}",
                pob_id,
                pred,
                level,
                lemma_id,
                target_level,
                self.render(lemma)
            );
        }
        self.pobs.close(pob_id, lemma_id);
        self.stats.num_blocked = self.stats.num_blocked.saturating_add(1);
        if self.config.use_inductive_gen && target_level >= 1 {
            self.run_global_guidance(pred, lemma, target_level)?;
        }
        Ok(BlockResult::Blocked)
    }

    /// Seed jointly inductive invariants from `Init(P)` conjuncts (and their
    /// non-strict weakenings) at `INFTY_LEVEL` via a fast Houdini fixpoint.
    ///
    /// Every candidate `c` is implied by `Init(P)`, and the Houdini loop drops
    /// any candidate not preserved by `∧ S ∧ T ⇒ c'` until a fixpoint is
    /// reached, guaranteeing `Init(P) ⇒ ∧ S` and `(∧ S) ∧ T ⇒ (∧ S)'`.
    fn seed_inductive_init_lemmas(&mut self) -> Result<(), SpacerError> {
        let preds = self.active_preds.clone();
        let total_trans_rules = self
            .norm_rules
            .iter()
            .filter(|r| !r.body_preds.is_empty() && r.head.is_some())
            .count();
        if preds.len() > 2 || total_trans_rules > 8 {
            return Ok(());
        }
        let houdini_deadline = {
            let cap = nixie_time::Instant::now() + std::time::Duration::from_millis(40);
            match self.limits.deadline {
                Some(d) => d.min(cap),
                None => cap,
            }
        };
        let houdini_limits = SearchLimits {
            deadline: Some(houdini_deadline),
            interrupt: self.limits.interrupt.clone(),
        };
        let mut houdini_queries = 0usize;
        let int_sort = self.terms.sorts.int_sort;
        let real_sort = self.terms.sorts.real_sort;

        // Collect initial candidate sets per predicate (only when `Init(P)` is
        // small and mentions only `P`'s own canonical variables).
        let mut cands_by_pred: FxHashMap<PredId, Vec<TermId>> = FxHashMap::default();
        for &pred in &preds {
            self.check_limits()?;
            let cur = canon_cur_vars(self.terms, self.system, pred);
            let cur_set: FxHashSet<TermId> = cur.iter().copied().collect();
            let init = self.effective_frame_at(pred, 0, &cur);
            if init == self.terms.mk_true() || init == self.terms.mk_false() {
                continue;
            }
            let conjuncts = crate::walk::flatten_conjuncts(self.terms, init);
            if conjuncts.is_empty() || conjuncts.len() > 16 {
                continue;
            }
            let mut cands: Vec<TermId> = Vec::new();
            let mut seen: FxHashSet<TermId> = FxHashSet::default();
            let mut push_cand = |t: TermId| {
                if seen.insert(t) && cands.len() < 24 {
                    cands.push(t);
                }
            };
            for c in conjuncts {
                if c == self.terms.mk_true() || c == self.terms.mk_false() {
                    continue;
                }
                let free = collect_free_vars(c, self.terms);
                if !free.iter().all(|v| cur_set.contains(v)) {
                    continue;
                }
                push_cand(c);
                // Also include non-strict weakenings so strict init bounds like
                // `A < B` or equalities `B = D` can survive as `A <= B`, `B <= D`,
                // `B >= D` even when only the non-strict form is inductive.
                let kind = self.terms.get(c).map(|t| t.kind.clone());
                match kind {
                    Some(TermKind::Lt(a, b)) => {
                        let w = self.terms.mk_le(a, b);
                        push_cand(w);
                    }
                    Some(TermKind::Gt(a, b)) => {
                        let w = self.terms.mk_ge(a, b);
                        push_cand(w);
                    }
                    Some(TermKind::Not(inner)) => {
                        match self.terms.get(inner).map(|t| t.kind.clone()) {
                            Some(TermKind::Le(a, b)) => {
                                let w = self.terms.mk_ge(a, b);
                                push_cand(w);
                            }
                            Some(TermKind::Ge(a, b)) => {
                                let w = self.terms.mk_le(a, b);
                                push_cand(w);
                            }
                            _ => {}
                        }
                    }
                    Some(TermKind::Eq(a, b))
                        if self
                            .terms
                            .get(a)
                            .is_some_and(|t| t.sort == int_sort || t.sort == real_sort) =>
                    {
                        let le = self.terms.mk_le(a, b);
                        let ge = self.terms.mk_ge(a, b);
                        push_cand(le);
                        push_cand(ge);
                    }
                    _ => {}
                }
            }
            if !cands.is_empty() {
                cands_by_pred.insert(pred, cands);
            }
        }

        if cands_by_pred.is_empty() {
            return Ok(());
        }

        // Houdini greatest-fixpoint loop across all active predicates.
        let mut rounds = 0usize;
        loop {
            self.check_limits()?;
            rounds += 1;
            if rounds > 24 {
                // Did not reach fixpoint within cap: do not add unverified candidates.
                return Ok(());
            }
            let mut removed_any = false;

            for &pred in &preds {
                let Some(pred_cands) = cands_by_pred.get(&pred).cloned() else {
                    continue;
                };
                if pred_cands.is_empty() {
                    continue;
                }
                let rule_indices = self.rules_by_head.get(&pred).cloned().unwrap_or_default();
                let mut survivors: Vec<TermId> = Vec::with_capacity(pred_cands.len());

                for &cand in &pred_cands {
                    self.check_limits()?;
                    if houdini_queries >= 48 || nixie_time::Instant::now() >= houdini_deadline {
                        return Ok(());
                    }
                    let mut holds = true;
                    for &r_idx in &rule_indices {
                        let rule = self.norm_rules[r_idx].clone();
                        if rule.body_preds.is_empty() {
                            continue;
                        }
                        let Some((_, head_args)) = &rule.head else {
                            continue;
                        };
                        let mut extra: Vec<TermId> = Vec::new();
                        for (b_pred, b_args) in &rule.body_preds {
                            if let Some(bc) = cands_by_pred.get(b_pred) {
                                for &f in bc {
                                    extra.push(self.instantiate_state_formula(*b_pred, f, b_args));
                                }
                            }
                        }
                        let not_cand = self.terms.mk_not(cand);
                        let not_cand_h = self.instantiate_state_formula(pred, not_cand, head_args);
                        let mut rs = self.take_rule_solver(r_idx);
                        rs.sync_frames(&self.lemma_log, self.system, self.terms);
                        // At startup `F_1 == true`, so `body_level = 1` asserts
                        // only `rule.constraint ∧ extra ∧ ¬cand_h`.
                        let res = rs.check_with_frame_and_cube(
                            1,
                            &extra,
                            &[not_cand_h],
                            &houdini_limits,
                            self.terms,
                        );
                        houdini_queries += 1;
                        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
                        match res {
                            IncCheckResult::Unsat(_) => {
                                self.return_rule_solver(r_idx, rs);
                            }
                            IncCheckResult::Sat => {
                                self.return_rule_solver(r_idx, rs);
                                holds = false;
                                break;
                            }
                            IncCheckResult::Unknown => {
                                if self.limits.stopped() {
                                    return Err(SpacerError::Smt(SmtError::Unknown));
                                }
                                // Houdini budget expired: bail cleanly without
                                // adding unverified candidates.
                                return Ok(());
                            }
                        }
                    }
                    if holds {
                        survivors.push(cand);
                    } else {
                        removed_any = true;
                    }
                }
                cands_by_pred.insert(pred, survivors);
            }

            if !removed_any {
                break;
            }
        }

        // Every surviving candidate is jointly inductive from `Init`.
        for &pred in &preds {
            if let Some(survivors) = cands_by_pred.get(&pred) {
                for &inv in survivors {
                    self.add_lemma_dedup(pred, inv, crate::frames::INFTY_LEVEL);
                }
            }
        }
        Ok(())
    }

    /// Run global-guidance linear extrapolation (CAV 2020 Subsumer) on a newly
    /// learned blocking lemma `lemma = ¬cube` at `level`.
    fn run_global_guidance(
        &mut self,
        pred: PredId,
        lemma: TermId,
        level: u32,
    ) -> Result<(), SpacerError> {
        let Some(TermKind::Not(inner)) = self.terms.get(lemma).map(|t| &t.kind) else {
            return Ok(());
        };
        let raw_lits = extract_cube(self.terms, *inner);
        let Some(parsed) = global_guidance::parse_cube(&raw_lits, self.terms) else {
            return Ok(());
        };

        let conjectures = {
            let history = self.cube_history.get(&pred).map_or(&[][..], Vec::as_slice);
            let init_models = self.init_models.get(&pred).map_or(&[][..], Vec::as_slice);
            global_guidance::synthesize_conjectures(&parsed, history, init_models, self.terms)
        };

        // Record `parsed` in history (bounded ring buffer).
        let hist = self.cube_history.entry(pred).or_default();
        if !hist.iter().any(|h| h.raw_lits == parsed.raw_lits) {
            if hist.len() >= global_guidance::MAX_HISTORY_PER_PRED {
                hist.remove(0);
            }
            hist.push(parsed);
        }

        let mut accepted = 0usize;
        for conj in conjectures {
            let mut cand_cube = conj.cube;
            if accepted >= 2 || cand_cube.is_empty() {
                break;
            }
            self.check_limits()?;
            cand_cube.sort_unstable();
            cand_cube.dedup();
            let cand_conj = match cand_cube.len() {
                1 => cand_cube[0],
                _ => self.terms.mk_and(cand_cube.iter().copied()),
            };
            if !self
                .tried_conjectures
                .entry(pred)
                .or_default()
                .insert(cand_conj)
            {
                continue;
            }

            let check_level = if conj.require_pushable {
                level + 1
            } else {
                level
            };
            let core = match self.subcube_is_inductive_blocker_core(pred, &cand_cube, check_level) {
                Ok(Some(c)) => c,
                Ok(None) => continue,
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => continue,
                Err(e) => return Err(e),
            };

            let gen_cube = self.mic_generalize_cube_inner(
                pred,
                cand_conj,
                check_level,
                Some(&cand_cube),
                Some(core),
                1,
            )?;
            if gen_cube.is_empty() {
                continue;
            }
            let gen_conj = match gen_cube.len() {
                1 => gen_cube[0],
                _ => self.terms.mk_and(gen_cube.iter().copied()),
            };
            let gen_lemma = self.terms.mk_not(gen_conj);

            let current_level = self.frames.current_level();
            let mut target_level = check_level.min(current_level);
            while target_level < current_level {
                match self.check_consecution(pred, gen_lemma, target_level, true) {
                    Ok(true) => target_level += 1,
                    Ok(false) => break,
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => break,
                    Err(e) => return Err(e),
                }
            }
            // If the conjecture pushed to a higher level with stronger frames,
            // re-run MIC once at `target_level` so guards no longer needed at
            // `target_level` (e.g. ray-hull guards) are dropped cleanly.
            let (final_cube, final_lemma) = if target_level > level && gen_cube.len() >= 2 {
                let re_gen = self.mic_generalize_cube_inner(
                    pred,
                    gen_conj,
                    target_level,
                    Some(&gen_cube),
                    None,
                    1,
                )?;
                if !re_gen.is_empty() && re_gen.len() < gen_cube.len() {
                    let rc = match re_gen.len() {
                        1 => re_gen[0],
                        _ => self.terms.mk_and(re_gen.iter().copied()),
                    };
                    (re_gen, self.terms.mk_not(rc))
                } else {
                    (gen_cube, gen_lemma)
                }
            } else {
                (gen_cube, gen_lemma)
            };
            let lid = self.add_lemma_dedup(pred, final_lemma, target_level);
            if tracing::enabled!(tracing::Level::TRACE) {
                let printer = nixie_core::smtlib::Printer::new(self.terms);
                trace!(
                    "Spacer: global guidance synthesized lemma {:?} at level {}: {}",
                    lid,
                    target_level,
                    printer.print_term(final_lemma)
                );
            }
            if let Some(gp) = global_guidance::parse_cube(&final_cube, self.terms) {
                let hist = self.cube_history.entry(pred).or_default();
                if !hist.iter().any(|h| h.raw_lits == gp.raw_lits) {
                    if hist.len() >= global_guidance::MAX_HISTORY_PER_PRED {
                        hist.remove(0);
                    }
                    hist.push(gp);
                }
            }
            accepted += 1;
        }

        Ok(())
    }

    fn lemma_log_len(&self, pred: PredId) -> usize {
        self.lemma_log.get(&pred).map_or(0, Vec::len)
    }

    fn reach_fact_count(&self, pred: PredId) -> usize {
        self.reach_facts.for_pred(pred).count()
    }

    fn add_lemma_dedup(&mut self, pred: PredId, formula: TermId, level: u32) -> LemmaId {
        let existing = self.frames.get(pred).and_then(|pf| {
            pf.active_lemmas()
                .find(|l| l.formula == formula)
                .map(|l| (l.id, l.level()))
        });
        if let Some((id, existing_level)) = existing {
            if existing_level < level
                && let Some(pf_mut) = self.frames.get_mut(pred)
            {
                pf_mut.propagate(id, level);
                self.record_lemma_in_log(pred, level, formula);
            }
            return id;
        }
        let id = self.frames.add_lemma(pred, formula, level);
        self.record_lemma_in_log(pred, level, formula);
        self.stats.num_lemmas = self.stats.num_lemmas.saturating_add(1);
        if tracing::enabled!(tracing::Level::TRACE) {
            trace!(
                "Spacer: lemma {:?} {:?} @ {}: {}",
                id,
                pred,
                level,
                self.render(formula)
            );
        }

        // Syntactic and single-bound linear subsumption: deactivate strictly
        // weaker lemmas at `<= level` so `propagate()` does not waste queries
        // pushing obsolete lemmas.
        if let Some(TermKind::Not(inner)) = self.terms.get(formula).map(|t| &t.kind) {
            let new_cube = crate::walk::flatten_conjuncts(self.terms, *inner);
            if !new_cube.is_empty() && new_cube.len() <= 4 {
                let to_deactivate: Vec<LemmaId> = self
                    .frames
                    .get(pred)
                    .map(|pf| {
                        pf.active_lemmas()
                            .filter(|l| l.id != id && l.level() <= level)
                            .filter_map(|l| {
                                let TermKind::Not(o_inner) = &self.terms.get(l.formula)?.kind
                                else {
                                    return None;
                                };
                                let other_cube =
                                    crate::walk::flatten_conjuncts(self.terms, *o_inner);
                                global_guidance::cube_subsumes(&new_cube, &other_cube, self.terms)
                                    .then_some(l.id)
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                if !to_deactivate.is_empty()
                    && let Some(pf_mut) = self.frames.get_mut(pred)
                {
                    for old_id in to_deactivate {
                        pf_mut.deactivate(old_id);
                    }
                }
            }
        }

        id
    }

    fn add_reach_fact_dedup(&mut self, pred: PredId, fact: TermId, rule_id: RuleId) {
        if self.reach_facts.for_pred(pred).any(|r| r.fact == fact) {
            return;
        }
        self.reach_facts.add(pred, fact, rule_id, false);
        self.stats.num_under_approx_states = self.stats.num_under_approx_states.saturating_add(1);
        if tracing::enabled!(tracing::Level::TRACE) {
            trace!("Spacer: reach {:?} += {}", pred, self.render(fact));
        }
    }

    /// Emit one `debug!` line of search counters (periodic, survives the CLI watchdog).
    fn debug_progress(&self) {
        debug!(
            "Spacer: progress level {} pobs {} blocked {} smt {} lemmas {} reach {} mic {} \
             ctg {} max_depth {}",
            self.frames.current_level(),
            self.stats.num_pobs,
            self.stats.num_blocked,
            self.stats.num_smt_queries,
            self.stats.num_lemmas,
            self.stats.num_under_approx_states,
            self.stats.num_mic_attempts,
            self.stats.num_ctg_strengthenings,
            self.stats.max_depth
        );
    }

    /// Emit one `trace!` line of search counters for the current iteration.
    fn trace_progress(&self, what: &str, started: nixie_time::Instant) {
        trace!(
            "Spacer: {} {} pobs {} blocked {} smt {} lemmas {} reach {} frames {} in {:?}",
            what,
            self.frames.current_level(),
            self.stats.num_pobs,
            self.stats.num_blocked,
            self.stats.num_smt_queries,
            self.stats.num_lemmas,
            self.stats.num_under_approx_states,
            self.stats.num_frames,
            started.elapsed()
        );
    }

    /// Render `term` for a `trace!` event; callers guard with `tracing::enabled!`.
    fn render(&self, term: TermId) -> String {
        nixie_core::smtlib::Printer::new(self.terms).print_term(term)
    }

    /// Check whether `F_level(pred) ∧ state` is UNSAT using the persistent
    /// incremental [`FrameSolver`] for `pred`.
    fn is_blocked_by_frame(
        &mut self,
        pred: PredId,
        state: TermId,
        level: u32,
    ) -> Result<bool, SpacerError> {
        let has_lemmas = self
            .frames
            .get(pred)
            .is_some_and(|pf| pf.lemmas_geq_level(level).next().is_some());
        if !has_lemmas {
            return Ok(false);
        }

        let state_lits = extract_cube(self.terms, state);
        // Fast syntactic check: if `F_level` contains `¬c` where every literal
        // of `c` appears verbatim in `state_lits`, `state` is trivially blocked.
        if let Some(pf) = self.frames.get(pred) {
            let state_set: FxHashSet<TermId> = state_lits.iter().copied().collect();
            for lemma in pf.lemmas_geq_level(level) {
                if let Some(TermKind::Not(inner)) = self.terms.get(lemma.formula).map(|t| &t.kind) {
                    let cube = crate::walk::flatten_conjuncts(self.terms, *inner);
                    if !cube.is_empty() && cube.iter().all(|lit| state_set.contains(lit)) {
                        return Ok(true);
                    }
                }
            }
        }

        let mut fs = self.take_frame_solver(pred);
        fs.sync_frames(&self.lemma_log, self.terms);
        let res = fs.check_state(level, &state_lits, &self.limits, self.terms);
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        match res {
            IncCheckResult::Sat => {
                self.return_frame_solver(pred, fs);
                Ok(false)
            }
            IncCheckResult::Unsat(_) => {
                self.return_frame_solver(pred, fs);
                Ok(true)
            }
            IncCheckResult::Unknown => {
                if self.limits.stopped() {
                    return Err(SpacerError::Smt(SmtError::Unknown));
                }
                let frame = self.build_frame_formula(pred, level);
                let mut smt = SmtSolver::with_limits_and_logic(
                    self.terms,
                    self.system,
                    &self.limits,
                    self.smt_logic,
                );
                let is_sat = smt.check_sat_fresh(&[frame, state])?;
                self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
                Ok(!is_sat)
            }
        }
    }

    /// Check whether `R(pred) ∧ state` is SAT.
    fn is_reach_covered(&mut self, pred: PredId, state: TermId) -> Result<bool, SpacerError> {
        let cur = canon_cur_vars(self.terms, self.system, pred);
        let Some(reach) = self.reach_formula_at(pred, &cur) else {
            return Ok(false);
        };
        let mut smt =
            SmtSolver::with_limits_and_logic(self.terms, self.system, &self.limits, self.smt_logic);
        let is_sat = smt.check_sat_fresh(&[reach, state])?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        Ok(is_sat)
    }

    /// Check whether `Init(pred) ∧ (∧ cube_lits)` is SAT, using cached concrete
    /// init models as an O(1) fast-SAT filter and a persistent [`InitSolver`].
    ///
    /// Returns:
    /// - `Ok(None)` when SAT (recording the concrete init model when room
    ///   remains, and leaving `out_model` populated if requested),
    /// - `Ok(Some(core))` when UNSAT with the subset of `cube_lits` indices in
    ///   the refutation core.
    fn check_init_cube_core(
        &mut self,
        pred: PredId,
        cube_lits: &[TermId],
        want_model: bool,
    ) -> Result<
        (
            bool,
            Option<Vec<usize>>,
            Option<nixie_core::tactic::MbpModel>,
        ),
        SpacerError,
    > {
        if let Some(models) = self.init_models.get(&pred) {
            for m in models {
                if cube_lits
                    .iter()
                    .all(|&lit| m.eval_bool(lit, self.terms) == Some(true))
                {
                    let cloned = want_model.then(|| m.clone());
                    return Ok((true, None, cloned));
                }
            }
        }

        let mut init_solver = self.take_init_solver(pred);
        if init_solver.init_is_false {
            self.return_init_solver(pred, init_solver);
            return Ok((false, Some(Vec::new()), None));
        }

        let res = init_solver.check_cube(cube_lits, &self.limits, self.terms);
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        match res {
            IncCheckResult::Unsat(core) => {
                self.return_init_solver(pred, init_solver);
                Ok((false, Some(core), None))
            }
            IncCheckResult::Sat => {
                let need_cache = self.init_models.get(&pred).map_or(0, Vec::len) < 8;
                let extracted = if need_cache || want_model {
                    let cur = canon_cur_vars(self.terms, self.system, pred);
                    let m = mbp::extract_concrete_model_from_solver(
                        &init_solver.solver,
                        self.terms,
                        &cur,
                    );
                    if need_cache
                        && (!m.bools.is_empty() || !m.ints.is_empty() || !m.reals.is_empty())
                    {
                        self.init_models.entry(pred).or_default().push(m.clone());
                    }
                    Some(m)
                } else {
                    None
                };
                self.return_init_solver(pred, init_solver);
                Ok((true, None, if want_model { extracted } else { None }))
            }
            IncCheckResult::Unknown => {
                if self.limits.stopped() {
                    return Err(SpacerError::Smt(SmtError::Unknown));
                }
                let cur = canon_cur_vars(self.terms, self.system, pred);
                let init = self.effective_frame_at(pred, 0, &cur);
                if init == self.terms.mk_false() {
                    return Ok((false, Some(Vec::new()), None));
                }
                let state = match cube_lits.len() {
                    0 => self.terms.mk_true(),
                    1 => cube_lits[0],
                    _ => self.terms.mk_and(cube_lits.iter().copied()),
                };
                let mut smt = SmtSolver::with_limits_and_logic(
                    self.terms,
                    self.system,
                    &self.limits,
                    self.smt_logic,
                );
                smt.assert(init);
                smt.assert(state);
                let is_sat = smt.check_sat()?;
                self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
                let extracted = if is_sat && want_model {
                    Some(mbp::extract_concrete_model(&mut smt, &cur))
                } else {
                    None
                };
                Ok((is_sat, None, extracted))
            }
        }
    }

    /// Find the specific lemma that actually blocks `state` at `level`.
    #[cfg(test)]
    fn find_blocking_lemma(
        &mut self,
        pred: PredId,
        state: TermId,
        level: u32,
    ) -> Result<Option<LemmaId>, SpacerError> {
        let mut lemmas: Vec<(LemmaId, TermId)> = match self.frames.get(pred) {
            Some(pred_frames) => pred_frames
                .lemmas_geq_level(level)
                .map(|lemma| (lemma.id, lemma.formula))
                .collect(),
            None => return Ok(None),
        };
        lemmas.sort_by_key(|(id, _)| *id);

        for (id, formula) in lemmas {
            let mut smt = SmtSolver::with_limits_and_logic(
                self.terms,
                self.system,
                &self.limits,
                self.smt_logic,
            );
            let blocks = smt.is_blocked_by(formula, state)?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if blocks {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    /// Generalize a blocking lemma via UNSAT-core shrinkage, MIC-style
    /// inductive generalization, and arithmetic equality-to-inequality
    /// strengthening.
    fn generalize_blocking_lemma_with_core(
        &mut self,
        pob_id: PobId,
        pre_extracted: Option<&[TermId]>,
        initial_core: Option<Vec<usize>>,
    ) -> Result<TermId, SpacerError> {
        let (pred, level, post) = {
            let pob = self
                .pobs
                .get(pob_id)
                .ok_or_else(|| SpacerError::Internal("POB not found".to_string()))?;
            (pob.pred, pob.level(), pob.post)
        };

        if !self.config.use_inductive_gen {
            return Ok(self.terms.mk_not(post));
        }

        let start = nixie_time::Instant::now();
        let mut cube =
            self.mic_generalize_cube_inner(pred, post, level, pre_extracted, initial_core, 0)?;
        if level >= 1 && !cube.is_empty() && cube.len() <= 6 {
            self.strengthen_cube_equalities(pred, &mut cube, level)?;
        }
        self.stats.generalization_time_us = self
            .stats
            .generalization_time_us
            .saturating_add(start.elapsed().as_micros() as u64);

        let generalized = match cube.len() {
            0 => return Ok(self.terms.mk_not(post)),
            1 => cube[0],
            _ => self.terms.mk_and(cube),
        };
        Ok(self.terms.mk_not(generalized))
    }

    /// Weaken arithmetic equalities `a = b` in a blocking cube to `a <= b` or
    /// `a >= b` whenever the stronger blocking lemma `¬cube` remains inductive.
    ///
    /// Turns point exclusions like `y != 0` into half-space invariants `y >= 1`
    /// (critical for synthesis / unbounded-domain CHCs).
    fn strengthen_cube_equalities(
        &mut self,
        pred: PredId,
        cube: &mut [TermId],
        level: u32,
    ) -> Result<(), SpacerError> {
        let int_sort = self.terms.sorts.int_sort;
        let real_sort = self.terms.sorts.real_sort;

        for i in 0..cube.len() {
            self.check_limits()?;
            let orig = cube[i];
            let Some((lhs, rhs)) = (match self.terms.get(orig).map(|t| &t.kind) {
                Some(TermKind::Eq(a, b)) => {
                    let s = self.terms.get(*a).map(|t| t.sort);
                    let is_mod =
                        matches!(self.terms.get(*a).map(|t| &t.kind), Some(TermKind::Mod(..)))
                            || matches!(
                                self.terms.get(*b).map(|t| &t.kind),
                                Some(TermKind::Mod(..))
                            );
                    if !is_mod && (s == Some(int_sort) || s == Some(real_sort)) {
                        Some((*a, *b))
                    } else {
                        None
                    }
                }
                _ => None,
            }) else {
                continue;
            };

            let le = self.terms.mk_le(lhs, rhs);
            cube[i] = le;
            match self.subcube_is_inductive_blocker(pred, cube, level) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {}
                Err(e) => return Err(e),
            }

            let ge = self.terms.mk_ge(lhs, rhs);
            cube[i] = ge;
            match self.subcube_is_inductive_blocker(pred, cube, level) {
                Ok(true) => continue,
                Ok(false) => {}
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {}
                Err(e) => return Err(e),
            }

            cube[i] = orig;
        }
        Ok(())
    }

    /// MIC (Minimal Inductive Clause) generalization of a blocking cube.
    #[cfg(test)]
    fn mic_generalize_cube(
        &mut self,
        pred: PredId,
        post: TermId,
        level: u32,
    ) -> Result<Vec<TermId>, SpacerError> {
        self.mic_generalize_cube_inner(pred, post, level, None, None, 1)
    }

    /// Extend a transition-UNSAT core `core_indices ⊆ 0..orig_cube.len()` with
    /// the fewest literals from `orig_cube` needed so `Init(pred) ∧ core` is
    /// UNSAT, guided by concrete `Init(pred)` models from [`InitSolver`].
    fn repair_core_against_init(
        &mut self,
        pred: PredId,
        orig_cube: &[TermId],
        core_indices: &[usize],
    ) -> Result<Option<Vec<TermId>>, SpacerError> {
        let mut in_core = vec![false; orig_cube.len()];
        for &idx in core_indices {
            if idx < in_core.len() {
                in_core[idx] = true;
            }
        }

        loop {
            self.check_limits()?;
            let cur: Vec<TermId> = orig_cube
                .iter()
                .enumerate()
                .filter_map(|(i, &lit)| in_core[i].then_some(lit))
                .collect();
            if cur.len() == orig_cube.len() {
                return Ok(None);
            }
            if !cur.is_empty() {
                let (is_sat, _, model_opt) = match self.check_init_cube_core(pred, &cur, true) {
                    Ok(r) => r,
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {
                        return Ok(None);
                    }
                    Err(e) => return Err(e),
                };
                if !is_sat {
                    return Ok(Some(cur));
                }
                let picked = if let Some(ref m) = model_opt {
                    (0..orig_cube.len())
                        .find(|&j| {
                            !in_core[j] && m.eval_bool(orig_cube[j], self.terms) == Some(false)
                        })
                        .or_else(|| {
                            (0..orig_cube.len()).find(|&j| {
                                !in_core[j] && m.eval_bool(orig_cube[j], self.terms) != Some(true)
                            })
                        })
                } else {
                    None
                };
                let Some(add_idx) = picked.or_else(|| (0..orig_cube.len()).find(|&j| !in_core[j]))
                else {
                    return Ok(None);
                };
                in_core[add_idx] = true;
            } else {
                // Empty core: pick one literal that blocks a cached init model
                // (or index 0) to seed the initiation check.
                let seed = self
                    .init_models
                    .get(&pred)
                    .and_then(|ms| ms.first())
                    .and_then(|m| {
                        (0..orig_cube.len())
                            .find(|&j| m.eval_bool(orig_cube[j], self.terms) == Some(false))
                    })
                    .unwrap_or(0);
                in_core[seed] = true;
            }
        }
    }

    /// MIC (Minimal Inductive Clause) generalization of a blocking cube with
    /// assumption UNSAT-core shrinkage, incremental single-literal/chunk
    /// dropping, and lightweight 1-level CTG.
    fn mic_generalize_cube_inner(
        &mut self,
        pred: PredId,
        post: TermId,
        level: u32,
        pre_extracted: Option<&[TermId]>,
        initial_core: Option<Vec<usize>>,
        ctg_depth: u32,
    ) -> Result<Vec<TermId>, SpacerError> {
        nixie_core::stack_guard!(Err(SpacerError::ResourceLimit));
        let mut cube: Vec<TermId> = match pre_extracted {
            Some(lits) => lits.to_vec(),
            None => extract_cube(self.terms, post),
        };
        if cube.len() <= 1 {
            return Ok(cube);
        }

        self.stats.num_mic_attempts = self.stats.num_mic_attempts.saturating_add(1);

        // Phase A: shrink immediately from the UNSAT core already returned by
        // `probe_rule` (at `level >= 1`) or `InitSolver` (at `level == 0`).
        if level == 0 {
            if let Ok((false, Some(core), _)) = self.check_init_cube_core(pred, &cube, false)
                && !core.is_empty()
                && core.len() < cube.len()
            {
                cube = core.into_iter().map(|i| cube[i]).collect();
            }
        } else if let Some(core_indices) = initial_core
            && core_indices.len() < cube.len()
            && let Some(shrunk) = self.repair_core_against_init(pred, &cube, &core_indices)?
            && !shrunk.is_empty()
        {
            cube = shrunk;
        }

        if cube.len() <= 1 {
            return Ok(cube);
        }

        // Order remaining literals so MIC tries to drop strict inequalities,
        // disequalities, and divisibilities before simple non-strict bounds.
        cube.sort_by_key(|&lit| match self.terms.get(lit).map(|t| &t.kind) {
            Some(TermKind::Not(_) | TermKind::Lt(_, _) | TermKind::Gt(_, _)) => 0u8,
            Some(TermKind::Le(_, _) | TermKind::Ge(_, _)) => 1u8,
            Some(TermKind::Eq(_, _)) => 2u8,
            _ => 1u8,
        });

        // At `level == 1` on small cubes, first prefer drops that stay
        // inductive at `level = 1` (pushable to `level = 2`), tracking
        // init-required literals so pass 2 never re-tests them.
        let mut init_required: FxHashSet<TermId> = FxHashSet::default();
        if level == 1 && cube.len() <= 12 {
            let mut i = 0;
            while i < cube.len() {
                if cube.len() <= 1 {
                    break;
                }
                self.check_limits()?;
                let removed = cube.remove(i);
                match self.check_init_cube_core(pred, &cube, false) {
                    Ok((true, _, _)) => {
                        init_required.insert(removed);
                        cube.insert(i, removed);
                        i += 1;
                        continue;
                    }
                    Ok((false, _, _)) => {}
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {
                        cube.insert(i, removed);
                        i += 1;
                        continue;
                    }
                    Err(e) => return Err(e),
                }
                match self.check_consecution_core(pred, &cube, 1, true) {
                    Ok(Some(core)) => {
                        if core.len() < cube.len()
                            && let Some(shrunk) =
                                self.repair_core_against_init(pred, &cube, &core)?
                            && shrunk.len() < cube.len()
                        {
                            cube = shrunk;
                            i = i.min(cube.len());
                        }
                        continue;
                    }
                    Ok(None) => {}
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {}
                    Err(e) => return Err(e),
                }
                cube.insert(i, removed);
                i += 1;
            }
        }

        let mut ctg_budget: u32 = if ctg_depth == 0 && level >= 2 { 2 } else { 0 };

        // Binary chunk-dropping down to chunk size 1, exploiting live UNSAT
        // cores returned by every successful drop.
        let mut chunk = if cube.len() >= 8 { cube.len() / 2 } else { 1 };
        while chunk >= 1 {
            let mut i = 0;
            while i < cube.len() && cube.len() > 1 {
                self.check_limits()?;
                let end = (i + chunk).min(cube.len());
                if end - i >= cube.len() {
                    break;
                }
                if chunk == 1 && init_required.contains(&cube[i]) {
                    i += 1;
                    continue;
                }
                let removed: Vec<TermId> = cube.drain(i..end).collect();
                let use_ctg = chunk == 1 && ctg_budget > 0 && cube.len() <= 5;
                if use_ctg {
                    if self.try_drop_with_ctg(pred, &cube, level, &mut ctg_budget)? {
                        continue;
                    }
                } else {
                    match self.subcube_is_inductive_blocker_core(pred, &cube, level) {
                        Ok(Some(core)) => {
                            if level >= 1
                                && core.len() < cube.len()
                                && let Some(shrunk) =
                                    self.repair_core_against_init(pred, &cube, &core)?
                                && shrunk.len() < cube.len()
                            {
                                cube = shrunk;
                                i = i.min(cube.len());
                            }
                            continue;
                        }
                        Ok(None) => {}
                        Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {}
                        Err(e) => return Err(e),
                    }
                }
                for (offset, lit) in removed.into_iter().enumerate() {
                    cube.insert(i + offset, lit);
                }
                i += chunk;
            }
            if chunk == 1 {
                break;
            }
            chunk /= 2;
        }

        Ok(cube)
    }

    /// Test whether `¬(∧ cube)` is inductive at `level`, performing at most one
    /// lightweight 1-level CTG strengthening on a linear counterexample rule
    /// before retrying (using persistent [`RuleSolver`]s).
    fn try_drop_with_ctg(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        level: u32,
        ctg_budget: &mut u32,
    ) -> Result<bool, SpacerError> {
        nixie_core::stack_guard!(Err(SpacerError::ResourceLimit));
        if cube.is_empty() || level < 2 {
            return self.subcube_is_inductive_blocker(pred, cube, level);
        }
        match self.check_init_cube_core(pred, cube, false) {
            Ok((true, _, _)) => return Ok(false),
            Ok((false, _, _)) => {}
            Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {
                return Ok(false);
            }
            Err(e) => return Err(e),
        }

        let cube_conj = match cube.len() {
            1 => cube[0],
            _ => self.terms.mk_and(cube.iter().copied()),
        };
        let neg_cube = self.terms.mk_not(cube_conj);
        let cur = canon_cur_vars(self.terms, self.system, pred);

        let rule_indices = self.rules_by_head.get(&pred).cloned().unwrap_or_default();
        for r_idx in rule_indices {
            self.check_limits()?;
            let rule = self.norm_rules[r_idx].clone();
            if rule.body_preds.is_empty() {
                continue;
            }
            let Some((_, head_args)) = &rule.head else {
                continue;
            };

            let mut extra_assumps: Vec<TermId> = Vec::new();
            for (b_pred, b_args) in &rule.body_preds {
                if *b_pred == pred {
                    extra_assumps.push(self.instantiate_state_formula(pred, neg_cube, b_args));
                }
            }
            let cube_h_lits: Vec<TermId> = if head_args.is_empty() {
                cube.to_vec()
            } else {
                match var_subst(self.terms, &cur, head_args) {
                    Some(subst) => cube
                        .iter()
                        .map(|&l| self.terms.substitute(l, &subst))
                        .collect(),
                    None => cube.to_vec(),
                }
            };

            let mut rs = self.take_rule_solver(r_idx);
            rs.sync_frames(&self.lemma_log, self.system, self.terms);
            let res = rs.check_with_frame_and_cube(
                level - 1,
                &extra_assumps,
                &cube_h_lits,
                &self.limits,
                self.terms,
            );
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            match res {
                IncCheckResult::Unsat(_) => {
                    self.return_rule_solver(r_idx, rs);
                    continue;
                }
                IncCheckResult::Unknown => {
                    if self.limits.stopped() {
                        return Err(SpacerError::Smt(SmtError::Unknown));
                    }
                    return Ok(false);
                }
                IncCheckResult::Sat => {}
            }

            // SAT on this rule: attempt 1-level CTG directly from `rs.solver`'s
            // model if linear and budget remains.
            if *ctg_budget > 0 && rule.body_preds.len() == 1 {
                let (b0_pred, b0_args) = &rule.body_preds[0];
                let cube_h = match cube_h_lits.len() {
                    1 => cube_h_lits[0],
                    _ => self.terms.mk_and(cube_h_lits.iter().copied()),
                };
                let peer = if rule.constraint == self.terms.mk_true() {
                    cube_h
                } else {
                    self.terms.mk_and([rule.constraint, cube_h])
                };
                let ctg_cube = mbp::project_with_solver(&rs.solver, self.terms, peer, b0_args)
                    .and_then(|proj| {
                        let b_cur = canon_cur_vars(self.terms, self.system, *b0_pred);
                        if b0_args.is_empty() {
                            Some(proj)
                        } else {
                            var_subst(self.terms, b0_args, &b_cur)
                                .map(|s| self.terms.substitute(proj, &s))
                        }
                    });
                self.return_rule_solver(r_idx, rs);

                if let Some(ctg_c) = ctg_cube
                    && self.try_block_ctg_fresh(*b0_pred, ctg_c, level - 1)?
                {
                    *ctg_budget -= 1;
                    // Re-check this rule on the persistent `RuleSolver` (now
                    // synced with the strengthened `F_{level-1}(b0_pred)`).
                    let mut rs2 = self.take_rule_solver(r_idx);
                    rs2.sync_frames(&self.lemma_log, self.system, self.terms);
                    let retry = rs2.check_with_frame_and_cube(
                        level - 1,
                        &extra_assumps,
                        &cube_h_lits,
                        &self.limits,
                        self.terms,
                    );
                    self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
                    match retry {
                        IncCheckResult::Unsat(_) => {
                            self.return_rule_solver(r_idx, rs2);
                            continue;
                        }
                        IncCheckResult::Sat => {
                            self.return_rule_solver(r_idx, rs2);
                        }
                        IncCheckResult::Unknown => {
                            if self.limits.stopped() {
                                return Err(SpacerError::Smt(SmtError::Unknown));
                            }
                            return Ok(false);
                        }
                    }
                }
            } else {
                self.return_rule_solver(r_idx, rs);
            }

            if let Some(list) = self.rules_by_head.get_mut(&pred)
                && let Some(pos) = list.iter().position(|&idx| idx == r_idx)
                && pos > 0
            {
                list.swap(0, pos);
            }
            return Ok(false);
        }

        Ok(true)
    }

    fn try_block_ctg_fresh(
        &mut self,
        ctg_pred: PredId,
        ctg_cube: TermId,
        ctg_level: u32,
    ) -> Result<bool, SpacerError> {
        nixie_core::stack_guard!(Err(SpacerError::ResourceLimit));
        if ctg_level == 0 {
            return Ok(false);
        }
        let ctg_lits = extract_cube(self.terms, ctg_cube);
        match self.check_init_cube_core(ctg_pred, &ctg_lits, false) {
            Ok((true, _, _)) => return Ok(false),
            Ok((false, _, _)) => {}
            Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {
                return Ok(false);
            }
            Err(e) => return Err(e),
        }
        let ctg_core = match self.check_consecution_core(ctg_pred, &ctg_lits, ctg_level - 1, true) {
            Ok(Some(core)) => core,
            Ok(None) => return Ok(false),
            Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => {
                return Ok(false);
            }
            Err(e) => return Err(e),
        };

        let gen_cube = self.mic_generalize_cube_inner(
            ctg_pred,
            ctg_cube,
            ctg_level,
            Some(&ctg_lits),
            Some(ctg_core),
            1,
        )?;
        let ctg_conj = match gen_cube.len() {
            0 => ctg_cube,
            1 => gen_cube[0],
            _ => self.terms.mk_and(gen_cube),
        };
        let ctg_lemma = self.terms.mk_not(ctg_conj);

        let current_level = self.frames.current_level();
        let mut target_level = ctg_level;
        while target_level < current_level {
            match self.check_consecution(ctg_pred, ctg_lemma, target_level, true) {
                Ok(true) => target_level += 1,
                Ok(false) => break,
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => break,
                Err(e) => return Err(e),
            }
        }
        self.add_lemma_dedup(ctg_pred, ctg_lemma, target_level);
        self.stats.num_ctg_strengthenings = self.stats.num_ctg_strengthenings.saturating_add(1);
        Ok(true)
    }

    /// Check that `¬(∧ cube)` satisfies initiation and consecution relative to
    /// `F_{level-1}` across every rule with head `pred`, returning the union
    /// UNSAT core within `cube` on success.
    fn subcube_is_inductive_blocker_core(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        level: u32,
    ) -> Result<Option<Vec<usize>>, SpacerError> {
        if cube.is_empty() {
            return Ok(None);
        }
        let (is_init_sat, init_core, _) = self.check_init_cube_core(pred, cube, false)?;
        if is_init_sat {
            return Ok(None);
        }
        if level == 0 {
            return Ok(Some(init_core.unwrap_or_else(|| (0..cube.len()).collect())));
        }
        self.check_consecution_core(pred, cube, level - 1, true)
    }

    /// Check that `¬(∧ cube)` satisfies initiation and consecution relative to
    /// `F_{level-1}` across every rule with head `pred`.
    fn subcube_is_inductive_blocker(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        level: u32,
    ) -> Result<bool, SpacerError> {
        Ok(self
            .subcube_is_inductive_blocker_core(pred, cube, level)?
            .is_some())
    }

    /// Check whether `¬(∧ cube)` is preserved by every transition rule with
    /// head `pred` from frame `prev_level`, returning `Some(core_indices)` (the
    /// union of per-rule UNSAT cores within `cube`) when inductive, or `None`
    /// if some transition rule has a counterexample.
    fn check_consecution_core(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        prev_level: u32,
        assume_self: bool,
    ) -> Result<Option<Vec<usize>>, SpacerError> {
        let cube_conj = match cube.len() {
            0 => self.terms.mk_true(),
            1 => cube[0],
            _ => self.terms.mk_and(cube.iter().copied()),
        };
        let lemma = self.terms.mk_not(cube_conj);
        let cur = canon_cur_vars(self.terms, self.system, pred);

        let mut union_core = vec![false; cube.len()];
        let mut have_exact_core = true;

        let rule_indices = self.rules_by_head.get(&pred).cloned().unwrap_or_default();
        for r_idx in rule_indices {
            self.check_limits()?;
            let rule = self.norm_rules[r_idx].clone();
            if rule.body_preds.is_empty() {
                continue;
            }
            let Some((_, head_args)) = &rule.head else {
                continue;
            };

            let mut extra_assumps: Vec<TermId> = Vec::new();
            if assume_self {
                for (b_pred, b_args) in &rule.body_preds {
                    if *b_pred == pred {
                        extra_assumps.push(self.instantiate_state_formula(pred, lemma, b_args));
                    }
                }
            }
            let cube_h_lits: Vec<TermId> = if head_args.is_empty() {
                cube.to_vec()
            } else {
                match var_subst(self.terms, &cur, head_args) {
                    Some(subst) => cube
                        .iter()
                        .map(|&l| self.terms.substitute(l, &subst))
                        .collect(),
                    None => cube.to_vec(),
                }
            };

            let mut rs = self.take_rule_solver(r_idx);
            rs.sync_frames(&self.lemma_log, self.system, self.terms);
            let res = rs.check_with_frame_and_cube(
                prev_level,
                &extra_assumps,
                &cube_h_lits,
                &self.limits,
                self.terms,
            );
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);

            match res {
                IncCheckResult::Unsat(core) => {
                    self.return_rule_solver(r_idx, rs);
                    for i in core {
                        if i < union_core.len() {
                            union_core[i] = true;
                        }
                    }
                }
                IncCheckResult::Sat => {
                    self.return_rule_solver(r_idx, rs);
                    if let Some(list) = self.rules_by_head.get_mut(&pred)
                        && let Some(pos) = list.iter().position(|&idx| idx == r_idx)
                        && pos > 0
                    {
                        list.swap(0, pos);
                    }
                    return Ok(None);
                }
                IncCheckResult::Unknown => {
                    if self.limits.stopped() {
                        return Err(SpacerError::Smt(SmtError::Unknown));
                    }
                    // Fallback to fresh solver for this rule.
                    let is_sat = self.check_consecution_rule_fresh(
                        pred,
                        &rule,
                        lemma,
                        prev_level,
                        assume_self,
                    )?;
                    if is_sat {
                        if let Some(list) = self.rules_by_head.get_mut(&pred)
                            && let Some(pos) = list.iter().position(|&idx| idx == r_idx)
                            && pos > 0
                        {
                            list.swap(0, pos);
                        }
                        return Ok(None);
                    }
                    have_exact_core = false;
                }
            }
        }

        if have_exact_core {
            Ok(Some(
                union_core
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &b)| b.then_some(i))
                    .collect(),
            ))
        } else {
            Ok(Some((0..cube.len()).collect()))
        }
    }

    fn check_consecution_rule_fresh(
        &mut self,
        pred: PredId,
        rule: &NormRule,
        lemma: TermId,
        prev_level: u32,
        assume_self: bool,
    ) -> Result<bool, SpacerError> {
        let Some((_, head_args)) = &rule.head else {
            return Ok(false);
        };
        let mut assertions = Vec::with_capacity(rule.body_preds.len() * 2 + 2);
        for (b_pred, b_args) in &rule.body_preds {
            let frame = self.effective_frame_at(*b_pred, prev_level, b_args);
            if frame == self.terms.mk_false() {
                return Ok(false);
            }
            assertions.push(frame);
            if assume_self && *b_pred == pred {
                let self_lemma = self.instantiate_state_formula(pred, lemma, b_args);
                assertions.push(self_lemma);
            }
        }
        assertions.push(rule.constraint);
        let lemma_h = self.instantiate_state_formula(pred, lemma, head_args);
        let not_lemma_h = self.terms.mk_not(lemma_h);
        assertions.push(not_lemma_h);

        let mut smt =
            SmtSolver::with_limits_and_logic(self.terms, self.system, &self.limits, self.smt_logic);
        let is_sat = smt.check_sat_fresh(&assertions)?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        Ok(is_sat)
    }

    /// Check whether `lemma` (in `pred`'s canonical variables) is preserved by
    /// every transition rule with head `pred` from frame `prev_level`.
    ///
    /// When `assume_self` is true, `lemma` is also assumed on any body
    /// occurrence of `pred` itself (relative inductive generalization, sound
    /// for both linear and non-linear self-loops by induction on derivation
    /// height).
    fn check_consecution(
        &mut self,
        pred: PredId,
        lemma: TermId,
        prev_level: u32,
        assume_self: bool,
    ) -> Result<bool, SpacerError> {
        // Decompose `lemma = ¬(∧ cube)` into assumption literals when possible
        // so `RuleSolver` checks consecution incrementally.
        let not_lemma = match self.terms.get(lemma).map(|t| &t.kind) {
            Some(TermKind::Not(inner)) => *inner,
            _ => self.terms.mk_not(lemma),
        };
        let cube = extract_cube(self.terms, not_lemma);
        Ok(self
            .check_consecution_core(pred, &cube, prev_level, assume_self)?
            .is_some())
    }

    fn record_direct_counterexample(&mut self, rule_id: RuleId, state: TermId) {
        let mut cex = Counterexample::new();
        let pred = self
            .system
            .predicates()
            .next()
            .map_or(PredId::new(0), |p| p.id);
        cex.push(CexState {
            pred,
            state,
            rule: Some(rule_id),
            assignments: SmallVec::new(),
        });
        self.counterexample = Some(cex);
    }

    /// Propagate lemmas to higher levels and detect a fixpoint `F_level = F_{level+1}`
    /// across all predicates.
    fn propagate(&mut self) -> Result<bool, SpacerError> {
        self.stats.num_propagations = self.stats.num_propagations.saturating_add(1);

        let current_level = self.frames.current_level();
        let pred_ids: Vec<PredId> = if self.active_preds.is_empty() {
            self.system.predicates().map(|p| p.id).collect()
        } else {
            self.active_preds.clone()
        };

        for level in 1..=current_level {
            let mut all_pushed = true;

            for &pred_id in &pred_ids {
                let mut lemmas_to_push: Vec<(LemmaId, TermId)> =
                    if let Some(pred_frames) = self.frames.get(pred_id) {
                        pred_frames
                            .lemmas_at_level(level)
                            .map(|l| (l.id, l.formula))
                            .collect()
                    } else {
                        Vec::new()
                    };
                lemmas_to_push.sort_by_key(|(id, _)| *id);

                for (lemma_id, formula) in lemmas_to_push {
                    let can_push = match self.check_consecution(pred_id, formula, level, false) {
                        Ok(b) => b,
                        Err(SpacerError::Smt(SmtError::Unknown)) if !self.limits.stopped() => false,
                        Err(e) => return Err(e),
                    };
                    trace!(
                        "Lemma {:?} on {:?} at level {} can_push: {}",
                        lemma_id, pred_id, level, can_push
                    );
                    if can_push {
                        if let Some(pred_frames) = self.frames.get_mut(pred_id) {
                            pred_frames.propagate(lemma_id, level + 1);
                        }
                        self.record_lemma_in_log(pred_id, level + 1, formula);
                    } else {
                        all_pushed = false;
                    }
                }
            }

            // `F_level(P) == F_{level+1}(P)` for every predicate `P`, and every
            // lemma in `F_{level+1}` is inductive relative to `F_level` (hence
            // `F_{level+1}` itself) while `F_level ⇒ F_{current_level}`
            // excludes every query.
            if all_pushed && self.verify_fixpoint_invariant(&pred_ids, level + 1)? {
                trace!(
                    "Spacer: verified fixpoint at level {} (current_level={})",
                    level, current_level
                );
                for &pred_id in &pred_ids {
                    if let Some(pred_frames) = self.frames.get_mut(pred_id) {
                        pred_frames.propagate_to_infinity(level + 1);
                    }
                }
                return Ok(true);
            }
        }

        Ok(false)
    }

    /// Independent fresh-solver verification of a candidate fixpoint invariant
    /// `I(P) = F_{inv_level}(P)` across every init, transition, and query rule
    /// before declaring [`SpacerResult::Safe`] (`spec/system/model-checking.md` §2.2).
    fn verify_fixpoint_invariant(
        &mut self,
        pred_ids: &[PredId],
        inv_level: u32,
    ) -> Result<bool, SpacerError> {
        // 1. Initiation: for every active predicate, `Init(P) ∧ ¬I(P)` UNSAT.
        for &pid in pred_ids {
            let inv = self.build_frame_formula(pid, inv_level);
            if inv == self.terms.mk_true() {
                continue;
            }
            let cur = canon_cur_vars(self.terms, self.system, pid);
            let init = self.effective_frame_at(pid, 0, &cur);
            if init == self.terms.mk_false() {
                continue;
            }
            let not_inv = self.terms.mk_not(inv);
            let mut smt = SmtSolver::with_limits_and_logic(
                self.terms,
                self.system,
                &self.limits,
                self.smt_logic,
            );
            let is_sat = smt.check_sat_fresh(&[init, not_inv])?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if is_sat {
                return Ok(false);
            }
        }

        // 2. Consecution: for every transition rule `B_0 ∧ … ∧ C ⇒ P(h)`,
        //    `I(B_0) ∧ … ∧ C ∧ ¬I(P)(h)` UNSAT.
        let num_rules = self.norm_rules.len();
        for r_idx in 0..num_rules {
            let rule = self.norm_rules[r_idx].clone();
            if rule.body_preds.is_empty() {
                continue;
            }
            let mut assertions = Vec::with_capacity(rule.body_preds.len() + 2);
            let mut impossible = false;
            for (b_pred, b_args) in &rule.body_preds {
                let f = self.effective_frame_at(*b_pred, inv_level, b_args);
                if f == self.terms.mk_false() {
                    impossible = true;
                    break;
                }
                assertions.push(f);
            }
            if impossible {
                continue;
            }
            assertions.push(rule.constraint);
            if let Some((head_pred, head_args)) = &rule.head {
                let inv_h = self.effective_frame_at(*head_pred, inv_level, head_args);
                if inv_h == self.terms.mk_true() {
                    continue;
                }
                let not_inv_h = self.terms.mk_not(inv_h);
                assertions.push(not_inv_h);
            }
            let mut smt = SmtSolver::with_limits_and_logic(
                self.terms,
                self.system,
                &self.limits,
                self.smt_logic,
            );
            let is_sat = smt.check_sat_fresh(&assertions)?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if is_sat {
                return Ok(false);
            }
        }

        Ok(true)
    }

    /// Get the counterexample (if found)
    #[must_use]
    pub fn counterexample(&self) -> Option<&Counterexample> {
        self.counterexample.as_ref()
    }

    /// Get statistics
    #[must_use]
    pub fn stats(&self) -> &SpacerStats {
        &self.stats
    }

    /// Get inductive invariants for all predicates
    pub fn invariants(&self) -> Vec<(PredId, Vec<TermId>)> {
        let mut result = Vec::new();

        for pred in self.system.predicates() {
            if let Some(pred_frames) = self.frames.get(pred.id) {
                let invs: Vec<TermId> = pred_frames.inductive_lemmas().map(|l| l.formula).collect();
                if !invs.is_empty() {
                    result.push((pred.id, invs));
                }
            }
        }

        result
    }

    /// Reset the solver for a new run
    pub fn reset(&mut self) {
        self.norm_rules.clear();
        self.rules_by_head.clear();
        self.query_rules.clear();
        self.active_preds.clear();
        self.init_models.clear();
        self.lemma_log.clear();
        self.rule_solvers.clear();
        self.init_solvers.clear();
        self.frame_solvers.clear();
        self.cube_history.clear();
        self.tried_conjectures.clear();
        self.smt_logic = "HORN";
        self.aux_counter = 0;
        self.frames.reset();
        self.pobs.clear();
        self.reach_facts.clear();
        self.stats = SpacerStats::default();
        self.counterexample = None;
    }

    /// Build a frame formula for a predicate at a given level (`level >= 1`):
    /// the conjunction of all active lemmas at level or higher.
    fn build_frame_formula(&mut self, pred: PredId, level: u32) -> TermId {
        if let Some(pred_frames) = self.frames.get(pred) {
            let mut lemmas: Vec<(LemmaId, TermId)> = pred_frames
                .lemmas_geq_level(level)
                .map(|l| (l.id, l.formula))
                .collect();
            lemmas.sort_by_key(|(id, _)| *id);

            if lemmas.is_empty() {
                self.terms.mk_true()
            } else if lemmas.len() == 1 {
                lemmas[0].1
            } else {
                let forms: Vec<TermId> = lemmas.into_iter().map(|(_, f)| f).collect();
                self.terms.mk_and(forms)
            }
        } else {
            self.terms.mk_true()
        }
    }
}

/// Detect the tightest SMT-LIB logic covering all preprocessed rule constraints.
fn detect_chc_logic(terms: &TermManager, rules: &[NormRule]) -> &'static str {
    let int_sort = terms.sorts.int_sort;
    let real_sort = terms.sorts.real_sort;
    let bool_sort = terms.sorts.bool_sort;

    let mut has_int = false;
    let mut has_real = false;
    let mut has_other = false;
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = rules.iter().map(|r| r.constraint).collect();

    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = terms.get(id) else {
            continue;
        };
        if node.sort == int_sort {
            has_int = true;
        } else if node.sort == real_sort {
            has_real = true;
        } else if node.sort != bool_sort {
            has_other = true;
            break;
        }
        match &node.kind {
            TermKind::Apply { .. }
            | TermKind::Select(..)
            | TermKind::Store(..)
            | TermKind::Forall { .. }
            | TermKind::Exists { .. } => {
                has_other = true;
                break;
            }
            TermKind::Mul(args) => {
                let non_const = args
                    .iter()
                    .filter(|&&a| {
                        !matches!(
                            terms.get(a).map(|t| &t.kind),
                            Some(TermKind::IntConst(_) | TermKind::RealConst(_))
                        )
                    })
                    .count();
                if non_const >= 2 {
                    has_other = true;
                    break;
                }
            }
            _ => {}
        }
        stack.extend(nixie_core::ast::traversal::get_children(&node.kind));
    }

    if has_other {
        "HORN"
    } else if has_int && has_real {
        "QF_LIRA"
    } else if has_int {
        "QF_LIA"
    } else if has_real {
        "QF_LRA"
    } else {
        "QF_UF"
    }
}

enum QueryCheckResult {
    Unreachable,
    Unsafe,
}

enum RuleProbe {
    Blocked(Option<Vec<usize>>),
    Reachable(Option<(PredId, TermId)>),
    NeedChild {
        body_pred: PredId,
        child_post: TermId,
    },
}

enum BlockResult {
    Blocked,
    Reachable,
}

/// Legacy interface for backward compatibility
#[cfg(test)]
pub(crate) struct LegacySpacer {
    result: SpacerResult,
}
#[cfg(test)]
impl LegacySpacer {
    /// Create a new legacy Spacer solver
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            result: SpacerResult::Unknown,
        }
    }
}
#[cfg(test)]
impl Default for LegacySpacer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
