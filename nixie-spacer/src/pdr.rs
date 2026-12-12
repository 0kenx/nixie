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

mod mbp;

use crate::chc::{ChcSystem, PredId, RuleId};
use crate::frames::{FrameManager, LemmaId};
use crate::generalize::Generalizer;
use crate::pob::{PobId, PobManager};
use crate::reach::{CexState, Counterexample, ReachFactStore};
use crate::smt::{SmtError, SmtSolver, canon_cur_vars, var_subst};
use nixie_core::ast::{TermKind, collect_free_vars};
use nixie_core::{TermId, TermManager};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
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
    /// Optional cooperative wall-clock deadline
    deadline: Option<nixie_time::Instant>,
    /// Normalized rules (populated by `initialize`)
    norm_rules: Vec<NormRule>,
    /// Normalized transition/init rules indexed by head predicate
    rules_by_head: FxHashMap<PredId, Vec<usize>>,
    /// Indices of normalized query rules (`head == None`)
    query_rules: Vec<usize>,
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
            deadline: None,
            norm_rules: Vec::new(),
            rules_by_head: FxHashMap::default(),
            query_rules: Vec::new(),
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
        self.deadline = deadline;
    }

    /// Solve the CHC system.
    ///
    /// Any SMT `Unknown` or resource-limit encountered while solving is
    /// surfaced honestly as [`SpacerResult::Unknown`] rather than being
    /// collapsed into a (potentially unsound) Safe/Unsafe answer.
    pub fn solve(&mut self) -> Result<SpacerResult, SpacerError> {
        match self.solve_inner() {
            Err(SpacerError::Smt(SmtError::Unknown)) | Err(SpacerError::ResourceLimit) => {
                Ok(SpacerResult::Unknown)
            }
            other => other,
        }
    }

    fn deadline_expired(&self) -> bool {
        self.deadline
            .is_some_and(|d| nixie_time::Instant::now() >= d)
    }

    fn check_limits(&self) -> Result<(), SpacerError> {
        if self.deadline_expired() {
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

        // Level 0: check whether any ground query or 0-step init query is
        // already satisfiable.
        if self.check_queries_at_level_zero()? {
            return Ok(SpacerResult::Unsafe);
        }

        // Advance from F_0 (= Init) to F_1.
        self.frames.next_level();
        self.stats.num_frames = self.stats.num_frames.saturating_add(1);

        // Main PDR/Spacer loop at `current_level >= 1`.
        loop {
            self.check_limits()?;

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

            let idx = self.norm_rules.len();
            match &norm.head {
                Some((head_pred, head_args)) => {
                    self.rules_by_head.entry(*head_pred).or_default().push(idx);
                    if norm.body_preds.is_empty() {
                        // Init rule: record initial reach fact in canonical current vars.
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
            let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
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
                match self.probe_rule(&rule, level, None)? {
                    RuleProbe::Blocked => break,
                    RuleProbe::Reachable(_) => {
                        self.record_direct_counterexample(rule.rule_id, rule.constraint);
                        return Ok(QueryCheckResult::Unsafe);
                    }
                    RuleProbe::NeedChild {
                        body_pred,
                        child_post,
                    } => {
                        let before_lemmas = self.lemmas_geq_count(body_pred, level);
                        let before_reach = self.reach_fact_count(body_pred);

                        let pob_id = self.pobs.create(body_pred, child_post, level, 0);
                        self.stats.num_pobs = self.stats.num_pobs.saturating_add(1);
                        let _ = self.block_at_depth(pob_id, 0)?;

                        let after_lemmas = self.lemmas_geq_count(body_pred, level);
                        let after_reach = self.reach_fact_count(body_pred);
                        if after_lemmas == before_lemmas && after_reach == before_reach {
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
    fn probe_rule(
        &mut self,
        rule: &NormRule,
        body_level: u32,
        post_h: Option<TermId>,
    ) -> Result<RuleProbe, SpacerError> {
        let m = rule.body_preds.len();
        debug_assert!(m >= 1);

        // 1. Check all-over-approximation (`k = 0`).
        let mut f_terms: Vec<TermId> = Vec::with_capacity(m);
        for (b_pred, b_args) in &rule.body_preds {
            let f = self.effective_frame_at(*b_pred, body_level, b_args);
            if f == self.terms.mk_false() {
                return Ok(RuleProbe::Blocked);
            }
            f_terms.push(f);
        }

        let max_possible_k = rule
            .body_preds
            .iter()
            .take_while(|(p, _)| self.reach_fact_count(*p) > 0)
            .count();

        let mut base_assertions = Vec::with_capacity(m + 2);
        base_assertions.extend(f_terms.iter().copied());
        base_assertions.push(rule.constraint);
        if let Some(p) = post_h {
            base_assertions.push(p);
        }

        let mut smt_base = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
        for &a in &base_assertions {
            smt_base.assert(a);
        }
        let sat_base = smt_base.check_sat()?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        if !sat_base {
            return Ok(RuleProbe::Blocked);
        }

        // At `body_level == 0`, `F_0(B_i) == Init(B_i) ⊆ R(B_i)` for every `i`,
        // so `sat_base` already witnesses a genuine reach fact for the head!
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

        // Project the `k = 0` child POB directly from `smt_base`'s model BEFORE
        // dropping `smt_base`, so if `k = 1..=usable_k` all turn out UNSAT we
        // never re-run the expensive `F`-query.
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

        // Fast path: if `R(B_0)` is empty, no `k >= 1` can be SAT.
        if max_possible_k == 0 {
            let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
            return Ok(RuleProbe::NeedChild {
                body_pred: *b0_pred,
                child_post,
            });
        }

        // Release `smt_base` before instantiating `R(B_i)` (which mutates `self`).
        drop(smt_base);

        // Instantiate `R(B_0) .. R(B_{max_possible_k - 1})`.
        let mut r_inst: Vec<TermId> = Vec::with_capacity(max_possible_k);
        for (b_pred, b_args) in rule.body_preds.iter().take(max_possible_k) {
            let Some(rf) = self.reach_formula_at(*b_pred, b_args) else {
                break;
            };
            r_inst.push(rf);
        }
        let usable_k = r_inst.len();

        // Try `k` from `usable_k` down to `1` to find the largest prefix
        // covered by reach facts.
        for k in (1..=usable_k).rev() {
            let mut assertions = Vec::with_capacity(m + 2);
            assertions.extend(r_inst[..k].iter().copied());
            assertions.extend(f_terms[k..].iter().copied());
            assertions.push(rule.constraint);
            if let Some(p) = post_h {
                assertions.push(p);
            }

            let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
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

            // `k < m`: project onto `B_k` (`a_k`), excluding `F(B_k)` itself.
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

        // None of `k = 1..=usable_k` was SAT: reuse `fallback_child_post`
        // already projected from `smt_base` without re-solving.
        let child_post = fallback_child_post.ok_or(SpacerError::Smt(SmtError::Unknown))?;
        Ok(RuleProbe::NeedChild {
            body_pred: *b0_pred,
            child_post,
        })
    }

    /// Recursively block a proof obligation or prove it reachable by deriving
    /// a new reach fact.
    fn block_at_depth(&mut self, pob_id: PobId, depth: usize) -> Result<BlockResult, SpacerError> {
        if depth > BLOCK_RECURSION_LIMIT {
            return Err(SpacerError::ResourceLimit);
        }
        self.check_limits()?;

        let (level, pred, post) = {
            let pob = self
                .pobs
                .get(pob_id)
                .ok_or_else(|| SpacerError::Internal("POB not found".to_string()))?;
            (pob.level(), pob.pred, pob.post)
        };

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
            let lemma = self.generalize_blocking_lemma(pob_id)?;
            let lemma_id = self.add_lemma_dedup(pred, lemma, level);
            self.pobs.close(pob_id, lemma_id);
            self.stats.num_blocked = self.stats.num_blocked.saturating_add(1);
            return Ok(BlockResult::Blocked);
        }

        // 4. `level >= 1`: probe every transition rule with head `pred`.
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
            let post_h = self.instantiate_state_formula(pred, post, head_args);

            loop {
                self.check_limits()?;
                match self.probe_rule(&rule, level - 1, Some(post_h))? {
                    RuleProbe::Blocked => break,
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
                        let before_lemmas = self.lemmas_geq_count(body_pred, level - 1);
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

                        let after_lemmas = self.lemmas_geq_count(body_pred, level - 1);
                        let after_reach = self.reach_fact_count(body_pred);
                        if after_lemmas == before_lemmas && after_reach == before_reach {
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
        // generalize `¬post` into a blocking lemma at `level`, then push it as
        // high as consecution allows (up to `current_level`).
        let lemma = self.generalize_blocking_lemma(pob_id)?;
        let current_level = self.frames.current_level();
        let mut target_level = level;
        while target_level < current_level {
            match self.check_consecution(pred, lemma, target_level, true) {
                Ok(true) => target_level += 1,
                Ok(false) => break,
                Err(SpacerError::Smt(SmtError::Unknown)) if !self.deadline_expired() => break,
                Err(e) => return Err(e),
            }
        }
        let lemma_id = self.add_lemma_dedup(pred, lemma, target_level);
        self.pobs.close(pob_id, lemma_id);
        self.stats.num_blocked = self.stats.num_blocked.saturating_add(1);
        Ok(BlockResult::Blocked)
    }

    fn lemmas_geq_count(&self, pred: PredId, level: u32) -> usize {
        self.frames
            .get(pred)
            .map_or(0, |pf| pf.lemmas_geq_level(level).count())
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
            }
            return id;
        }
        let id = self.frames.add_lemma(pred, formula, level);
        self.stats.num_lemmas = self.stats.num_lemmas.saturating_add(1);
        id
    }

    fn add_reach_fact_dedup(&mut self, pred: PredId, fact: TermId, rule_id: RuleId) {
        if self.reach_facts.for_pred(pred).any(|r| r.fact == fact) {
            return;
        }
        self.reach_facts.add(pred, fact, rule_id, false);
        self.stats.num_under_approx_states = self.stats.num_under_approx_states.saturating_add(1);
    }

    /// Check whether `F_level(pred) ∧ state` is UNSAT.
    fn is_blocked_by_frame(
        &mut self,
        pred: PredId,
        state: TermId,
        level: u32,
    ) -> Result<bool, SpacerError> {
        let frame = self.build_frame_formula(pred, level);
        if frame == self.terms.mk_true() {
            return Ok(false);
        }
        let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
        let is_sat = smt.check_sat_fresh(&[frame, state])?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        Ok(!is_sat)
    }

    /// Check whether `R(pred) ∧ state` is SAT.
    fn is_reach_covered(&mut self, pred: PredId, state: TermId) -> Result<bool, SpacerError> {
        let cur = canon_cur_vars(self.terms, self.system, pred);
        let Some(reach) = self.reach_formula_at(pred, &cur) else {
            return Ok(false);
        };
        let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
        let is_sat = smt.check_sat_fresh(&[reach, state])?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        Ok(is_sat)
    }

    /// Check whether `Init(pred) ∧ state` is SAT.
    fn is_init_reachable(&mut self, pred: PredId, state: TermId) -> Result<bool, SpacerError> {
        let cur = canon_cur_vars(self.terms, self.system, pred);
        let init = self.effective_frame_at(pred, 0, &cur);
        if init == self.terms.mk_false() {
            return Ok(false);
        }
        let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
        let is_sat = smt.check_sat_fresh(&[init, state])?;
        self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
        Ok(is_sat)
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
            let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
            let blocks = smt.is_blocked_by(formula, state)?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if blocks {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    /// Generalize a blocking lemma via MIC-style inductive generalization.
    fn generalize_blocking_lemma(&mut self, pob_id: PobId) -> Result<TermId, SpacerError> {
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
        let cube = self.mic_generalize_cube(pred, post, level)?;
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

    /// MIC (Minimal Inductive Clause) generalization of a blocking cube.
    ///
    /// Uses binary chunk-dropping (delta debugging) down to single literals so
    /// large cubes (30–60 literals on industrial LRA/LIA transition systems)
    /// shrink in `O(k log n)` SMT queries instead of `O(n)`. A non-deadline
    /// `SmtError::Unknown` on a speculative drop simply keeps the literal(s)
    /// rather than aborting the whole PDR solve.
    fn mic_generalize_cube(
        &mut self,
        pred: PredId,
        post: TermId,
        level: u32,
    ) -> Result<Vec<TermId>, SpacerError> {
        let mut cube = Generalizer::extract_cube(self.terms, post);
        if cube.len() <= 1 {
            return Ok(cube);
        }

        // Order literals so MIC tries to drop strict inequalities,
        // disequalities, and divisibilities before simple non-strict bounds.
        cube.sort_by_key(|&lit| match self.terms.get(lit).map(|t| &t.kind) {
            Some(TermKind::Not(_) | TermKind::Lt(_, _) | TermKind::Gt(_, _)) => 0u8,
            Some(TermKind::Le(_, _) | TermKind::Ge(_, _)) => 1u8,
            Some(TermKind::Eq(_, _)) => 2u8,
            _ => 1u8,
        });

        self.stats.num_mic_attempts = self.stats.num_mic_attempts.saturating_add(1);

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
                let cube_conj = match cube.len() {
                    1 => cube[0],
                    _ => self.terms.mk_and(cube.iter().copied()),
                };
                match self.is_init_reachable(pred, cube_conj) {
                    Ok(true) => {
                        init_required.insert(removed);
                        cube.insert(i, removed);
                        i += 1;
                        continue;
                    }
                    Ok(false) => {}
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.deadline_expired() => {
                        cube.insert(i, removed);
                        i += 1;
                        continue;
                    }
                    Err(e) => return Err(e),
                }
                let neg_cube = self.terms.mk_not(cube_conj);
                match self.check_consecution(pred, neg_cube, 1, true) {
                    Ok(true) => continue,
                    Ok(false) => {}
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.deadline_expired() => {}
                    Err(e) => return Err(e),
                }
                cube.insert(i, removed);
                i += 1;
            }
        }

        // Binary chunk-dropping down to chunk size 1.
        let mut chunk = if cube.len() >= 8 { cube.len() / 2 } else { 1 };
        while chunk >= 1 {
            let mut i = 0;
            while i < cube.len() && cube.len() > 1 {
                self.check_limits()?;
                let end = (i + chunk).min(cube.len());
                // Never drop all literals from the cube.
                if end - i >= cube.len() {
                    break;
                }
                if chunk == 1 && init_required.contains(&cube[i]) {
                    i += 1;
                    continue;
                }
                let removed: Vec<TermId> = cube.drain(i..end).collect();
                match self.subcube_is_inductive_blocker(pred, &cube, level) {
                    Ok(true) => {
                        // Whole chunk dropped; keep `i`.
                        continue;
                    }
                    Ok(false) => {}
                    Err(SpacerError::Smt(SmtError::Unknown)) if !self.deadline_expired() => {}
                    Err(e) => return Err(e),
                }
                // Restore chunk in original order and advance past it.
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

    /// Check that `¬(∧ cube)` satisfies initiation and consecution relative to
    /// `F_prev_level` across every rule with head `pred`.
    fn subcube_is_inductive_at_prev(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        prev_level: u32,
    ) -> Result<bool, SpacerError> {
        if cube.is_empty() {
            return Ok(false);
        }
        let cube_conj = match cube.len() {
            1 => cube[0],
            _ => self.terms.mk_and(cube.iter().copied()),
        };
        if self.is_init_reachable(pred, cube_conj)? {
            return Ok(false);
        }
        let neg_cube = self.terms.mk_not(cube_conj);
        self.check_consecution(pred, neg_cube, prev_level, true)
    }

    /// Check that `¬(∧ cube)` satisfies initiation and consecution relative to
    /// `F_{level-1}` across every rule with head `pred`.
    fn subcube_is_inductive_blocker(
        &mut self,
        pred: PredId,
        cube: &[TermId],
        level: u32,
    ) -> Result<bool, SpacerError> {
        if cube.is_empty() {
            return Ok(false);
        }
        if level == 0 {
            let cube_conj = match cube.len() {
                1 => cube[0],
                _ => self.terms.mk_and(cube.iter().copied()),
            };
            return Ok(!self.is_init_reachable(pred, cube_conj)?);
        }
        self.subcube_is_inductive_at_prev(pred, cube, level - 1)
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

            let mut assertions = Vec::with_capacity(rule.body_preds.len() * 2 + 2);
            let mut impossible = false;
            for (b_pred, b_args) in &rule.body_preds {
                let frame = self.effective_frame_at(*b_pred, prev_level, b_args);
                if frame == self.terms.mk_false() {
                    impossible = true;
                    break;
                }
                assertions.push(frame);
                if assume_self && *b_pred == pred {
                    let self_lemma = self.instantiate_state_formula(pred, lemma, b_args);
                    assertions.push(self_lemma);
                }
            }
            if impossible {
                continue;
            }
            assertions.push(rule.constraint);
            let lemma_h = self.instantiate_state_formula(pred, lemma, head_args);
            let not_lemma_h = self.terms.mk_not(lemma_h);
            assertions.push(not_lemma_h);

            let mut smt = SmtSolver::with_deadline(self.terms, self.system, self.deadline);
            let is_sat = smt.check_sat_fresh(&assertions)?;
            self.stats.num_smt_queries = self.stats.num_smt_queries.saturating_add(1);
            if is_sat {
                return Ok(false);
            }
        }
        Ok(true)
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
        let pred_ids: Vec<PredId> = self.system.predicates().map(|p| p.id).collect();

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
                        Err(SpacerError::Smt(SmtError::Unknown)) if !self.deadline_expired() => {
                            false
                        }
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
                    } else {
                        all_pushed = false;
                    }
                }
            }

            // `F_level(P) == F_{level+1}(P)` for every predicate `P`, and every
            // lemma in `F_{level+1}` is inductive relative to `F_level` (hence
            // `F_{level+1}` itself) while `F_level ⇒ F_{current_level}`
            // excludes every query.
            if all_pushed {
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

enum QueryCheckResult {
    Unreachable,
    Unsafe,
}

enum RuleProbe {
    Blocked,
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
pub struct LegacySpacer {
    result: SpacerResult,
}

impl LegacySpacer {
    /// Create a new legacy Spacer solver
    pub fn new() -> Self {
        Self {
            result: SpacerResult::Unknown,
        }
    }

    /// Solve (placeholder for legacy interface)
    pub fn solve(&mut self) -> SpacerResult {
        self.result.clone()
    }
}

impl Default for LegacySpacer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
