//! MBQI Heuristics and Selection Strategies
//!
//! This module implements various heuristics for guiding MBQI, including:
//! - Quantifier selection strategies
//! - Trigger/pattern selection
//! - Instantiation ordering
//! - Resource allocation

use crate::prelude::*;
use core::cmp::Ordering;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::interner::Spur;

use super::{ConflictScores, QuantifierId};

/// Overall MBQI heuristics configuration
#[derive(Debug, Clone)]
pub struct MBQIHeuristics {
    /// Quantifier selection strategy
    pub quantifier_selection: SelectionStrategy,
    /// Trigger selection strategy
    pub trigger_selection: TriggerSelection,
    /// Instantiation ordering
    pub instantiation_ordering: InstantiationOrdering,
    /// Resource allocation strategy
    pub resource_allocation: ResourceAllocation,
    /// Enable conflict analysis
    pub enable_conflict_analysis: bool,
    /// Enable model-based bounds
    pub enable_model_bounds: bool,
}

impl MBQIHeuristics {
    /// Create default heuristics
    pub fn new() -> Self {
        Self {
            quantifier_selection: SelectionStrategy::PriorityBased,
            trigger_selection: TriggerSelection::MatchingLoopAvoidance,
            instantiation_ordering: InstantiationOrdering::CostBased,
            resource_allocation: ResourceAllocation::Balanced,
            enable_conflict_analysis: true,
            enable_model_bounds: true,
        }
    }

    /// Create conservative heuristics (fewer instantiations)
    pub fn conservative() -> Self {
        Self {
            quantifier_selection: SelectionStrategy::MostConstrained,
            trigger_selection: TriggerSelection::MinPatterns,
            instantiation_ordering: InstantiationOrdering::DepthFirst,
            resource_allocation: ResourceAllocation::Conservative,
            enable_conflict_analysis: true,
            enable_model_bounds: true,
        }
    }

    /// Create aggressive heuristics (more instantiations)
    pub fn aggressive() -> Self {
        Self {
            quantifier_selection: SelectionStrategy::BreadthFirst,
            trigger_selection: TriggerSelection::MaxCoverage,
            instantiation_ordering: InstantiationOrdering::BreadthFirst,
            resource_allocation: ResourceAllocation::Aggressive,
            enable_conflict_analysis: false,
            enable_model_bounds: false,
        }
    }
}

impl Default for MBQIHeuristics {
    fn default() -> Self {
        Self::new()
    }
}

/// Strategy for selecting which quantifiers to instantiate
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectionStrategy {
    /// Select in order of definition
    Sequential,
    /// Select based on priority scores
    PriorityBased,
    /// Breadth-first (rotate through quantifiers)
    BreadthFirst,
    /// Depth-first (exhaust one before moving to next)
    DepthFirst,
    /// Most constrained first
    MostConstrained,
    /// Least constrained first
    LeastConstrained,
    /// Random selection
    Random,
}

/// Strategy for trigger/pattern selection
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TriggerSelection {
    /// Use all available patterns
    All,
    /// Use patterns with minimum variables
    MinVars,
    /// Use patterns with minimum terms
    MinPatterns,
    /// Maximize coverage of quantifier body
    MaxCoverage,
    /// Avoid patterns that cause matching loops
    MatchingLoopAvoidance,
    /// User-specified patterns only
    UserOnly,
}

/// Ordering for generated instantiations
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstantiationOrdering {
    /// Order by estimated cost
    CostBased,
    /// Depth-first
    DepthFirst,
    /// Breadth-first
    BreadthFirst,
    /// Prefer simpler instantiations
    SimplestFirst,
    /// Prefer instantiations with more ground terms
    GroundnessFirst,
}

/// Resource allocation strategy
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResourceAllocation {
    /// Conservative (few instantiations)
    Conservative,
    /// Balanced
    Balanced,
    /// Aggressive (many instantiations)
    Aggressive,
    /// Adaptive (adjust based on progress)
    Adaptive,
}

/// Budget for MBQI instantiations.
#[derive(Debug, Clone)]
pub(crate) struct MBQIBudget {
    /// Total budget available for a round.
    pub global_budget: u32,
    /// Per-quantifier slices of the total budget.
    pub per_quantifier: FxHashMap<QuantifierId, u32>,
    /// Remaining global budget after consumption.
    pub remaining_global: u32,
}

impl MBQIBudget {
    /// Create a fresh budget.
    pub fn new(global_budget: u32) -> Self {
        Self {
            global_budget,
            per_quantifier: FxHashMap::default(),
            remaining_global: global_budget,
        }
    }

    /// Distribute the remaining budget across quantifiers, weighted by conflict scores.
    pub(crate) fn carve_per_quantifier(
        &mut self,
        quantifiers: &[QuantifierId],
        conflict_scores: Option<&ConflictScores>,
    ) {
        self.per_quantifier.clear();
        self.remaining_global = self.global_budget;

        if quantifiers.is_empty() || self.global_budget == 0 {
            return;
        }

        let total_weight: u64 = quantifiers
            .iter()
            .map(|qid| {
                conflict_scores
                    .and_then(|scores| scores.score(*qid))
                    .map_or(1_u64, |score| score as u64 + 1)
            })
            .sum();

        let mut assigned = 0_u32;
        for (index, &qid) in quantifiers.iter().enumerate() {
            let weight = conflict_scores
                .and_then(|scores| scores.score(qid))
                .map_or(1_u64, |score| score as u64 + 1);
            let mut share = ((self.global_budget as u64 * weight) / total_weight) as u32;
            if share == 0 {
                share = 1;
            }
            if index + 1 == quantifiers.len() {
                share = self.global_budget.saturating_sub(assigned);
            }
            assigned = assigned.saturating_add(share);
            self.per_quantifier.insert(qid, share);
        }
    }

    /// Consume part of the budget for one quantifier.
    pub fn consume(&mut self, qid: QuantifierId, amount: u32) -> bool {
        if amount == 0 {
            return true;
        }
        let Some(remaining_for_q) = self.per_quantifier.get_mut(&qid) else {
            return false;
        };
        if *remaining_for_q < amount || self.remaining_global < amount {
            return false;
        }
        *remaining_for_q -= amount;
        self.remaining_global -= amount;
        true
    }
}

/// Instantiation heuristic scorer
#[derive(Debug)]
pub struct InstantiationHeuristic {
    /// Quantifier scores
    #[cfg(test)]
    #[cfg(test)]
    quantifier_scores: FxHashMap<TermId, f64>,
    /// Historical success rates
    success_history: FxHashMap<TermId, SuccessRate>,
}

impl InstantiationHeuristic {
    /// Create a new heuristic
    pub fn new(_config: MBQIHeuristics) -> Self {
        Self {
            #[cfg(test)]
            quantifier_scores: FxHashMap::default(),

            success_history: FxHashMap::default(),
        }
    }

    /// Calculate body complexity: the number of distinct nodes reachable
    /// through the scored connectives (`And`/`Or`, `Not`/`Neg`, comparisons,
    /// `Apply`); every other kind counts as one leaf.
    ///
    /// Explicit-stack walk with a visited set (a pure count, so traversal
    /// order is irrelevant); no input depth can overflow the call stack. The
    /// deliberately bounded descent set is part of this heuristic's
    /// semantics and is unchanged.
    #[cfg(test)]
    fn body_complexity(&self, term: TermId, manager: &TermManager) -> usize {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut complexity = 0usize;
        let mut work = vec![term];
        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }
            complexity += 1;
            let Some(t) = manager.get(t_id) else {
                continue;
            };
            match &t.kind {
                TermKind::And(args) | TermKind::Or(args) => work.extend(args.iter().copied()),
                TermKind::Not(arg) | TermKind::Neg(arg) => work.push(*arg),
                TermKind::Eq(lhs, rhs)
                | TermKind::Lt(lhs, rhs)
                | TermKind::Le(lhs, rhs)
                | TermKind::Gt(lhs, rhs)
                | TermKind::Ge(lhs, rhs) => {
                    work.push(*lhs);
                    work.push(*rhs);
                }
                TermKind::Apply { args, .. } => work.extend(args.iter().copied()),
                _ => {}
            }
        }
        complexity
    }

    /// Collect variable names over the trigger-selection descent set
    /// (`Apply` args, `Not`/`Neg` -- the shapes triggers are made of).
    ///
    /// Explicit-stack walk with a visited set shared across the pattern's
    /// terms (a set-valued result, so traversal order is irrelevant); no
    /// input depth can overflow the call stack.
    #[cfg(test)]
    fn collect_vars_in_pattern(
        &self,
        pattern: &[TermId],
        manager: &TermManager,
    ) -> FxHashSet<Spur> {
        let mut vars = FxHashSet::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut work: Vec<TermId> = pattern.to_vec();

        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }

            let Some(t) = manager.get(t_id) else {
                continue;
            };

            if let TermKind::Var(name) = t.kind {
                vars.insert(name);
                continue;
            }

            match &t.kind {
                TermKind::Apply { args, .. } => work.extend(args.iter().copied()),
                TermKind::Not(arg) | TermKind::Neg(arg) => work.push(*arg),
                _ => {}
            }
        }

        vars
    }

    /// Get success rate for a quantifier
    pub fn success_rate(&self, quantifier: TermId) -> f64 {
        self.success_history
            .get(&quantifier)
            .map_or(0.5, |sr| sr.rate())
    }
}

/// Success rate tracker
#[derive(Debug, Clone)]
struct SuccessRate {
    successes: usize,
    failures: usize,
}

impl SuccessRate {
    #[cfg(test)]
    fn new() -> Self {
        Self {
            successes: 0,
            failures: 0,
        }
    }

    #[cfg(test)]
    fn record(&mut self, success: bool) {
        if success {
            self.successes += 1;
        } else {
            self.failures += 1;
        }
    }

    fn rate(&self) -> f64 {
        let total = self.successes + self.failures;
        if total == 0 {
            0.5
        } else {
            self.successes as f64 / total as f64
        }
    }
}

/// Priority queue for quantifiers
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct QuantifierQueue {
    /// Heap of scored quantifiers
    heap: BinaryHeap<ScoredQuantifier>,
}

#[cfg(test)]
impl QuantifierQueue {
    /// Create a new queue
    #[cfg(test)]
    pub fn new(_heuristic: InstantiationHeuristic) -> Self {
        Self {
            heap: BinaryHeap::new(),
        }
    }

    /// Check if empty
    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.heap.is_empty()
    }
}

/// Scored quantifier for priority queue
#[derive(Debug, Clone)]
#[cfg(test)]
struct ScoredQuantifier {
    score: f64,
}

#[cfg(test)]
impl PartialEq for ScoredQuantifier {
    fn eq(&self, other: &Self) -> bool {
        self.score == other.score
    }
}

#[cfg(test)]
impl Eq for ScoredQuantifier {}

#[cfg(test)]
impl PartialOrd for ScoredQuantifier {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
impl Ord for ScoredQuantifier {
    fn cmp(&self, other: &Self) -> Ordering {
        // Higher score = higher priority (max-heap)
        self.score
            .partial_cmp(&other.score)
            .unwrap_or(Ordering::Equal)
    }
}

/// Policy for multi-trigger scoring
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScorerPolicy {
    /// Conservative: current behavior, prefer simpler trigger sets
    Conservative,
    /// Ranked: score by depth, shared variables, and ground-term reachability
    Ranked,
}

/// A trigger set (a multi-pattern: a list of terms that together cover all variables)
#[derive(Debug, Clone)]
pub struct TriggerSet {
    /// The pattern terms forming this trigger set
    pub terms: Vec<TermId>,
    /// Syntactic depth of the deepest term in this set
    pub max_depth: usize,
    /// Number of distinct variables shared across terms
    pub shared_var_count: usize,
}

impl TriggerSet {
    /// Create a new trigger set from pattern terms
    pub fn new(terms: Vec<TermId>) -> Self {
        Self {
            terms,
            max_depth: 0,
            shared_var_count: 0,
        }
    }
}

/// A trigger set annotated with a ranking score
#[derive(Debug, Clone)]
pub struct ScoredTriggerSet {
    /// The trigger set
    pub triggers: TriggerSet,
    /// Score (higher is better / higher priority)
    pub score: f64,
}

/// Multi-trigger scorer: ranks candidate trigger sets
#[derive(Debug, Clone)]
pub struct MultiTriggerScorer {
    /// Scoring policy
    pub policy: ScorerPolicy,
    /// Number of top candidates to return
    pub top_k: usize,
}

impl MultiTriggerScorer {
    /// Create a new scorer
    pub fn new(policy: ScorerPolicy, top_k: usize) -> Self {
        Self { policy, top_k }
    }

    /// Score a collection of trigger-set candidates and return the top-k.
    ///
    /// Scoring criteria (Ranked policy):
    ///   (a) syntactic depth: deeper terms get a lower score
    ///   (b) shared variable count: more shared variables get a higher score
    ///   (c) ground-term reachability: trigger sets whose terms appear in
    ///       the equality graph get a bonus
    pub fn score_trigger_sets(
        &self,
        candidates: &[TriggerSet],
        manager: &TermManager,
    ) -> Vec<ScoredTriggerSet> {
        if candidates.is_empty() {
            return Vec::new();
        }

        let mut scored: Vec<ScoredTriggerSet> = candidates
            .iter()
            .map(|ts| {
                let score = self.compute_score(ts, manager);
                ScoredTriggerSet {
                    triggers: ts.clone(),
                    score,
                }
            })
            .collect();

        // Sort descending by score
        scored.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(Ordering::Equal));
        scored.truncate(self.top_k);
        scored
    }

    fn compute_score(&self, ts: &TriggerSet, manager: &TermManager) -> f64 {
        match self.policy {
            ScorerPolicy::Conservative => {
                // Conservative: prefer smaller trigger sets
                1.0 / (1.0 + ts.terms.len() as f64)
            }
            ScorerPolicy::Ranked => self.ranked_score(ts, manager),
        }
    }

    fn ranked_score(&self, ts: &TriggerSet, manager: &TermManager) -> f64 {
        // (a) Depth component: deeper terms are less preferred.
        //     depth_penalty lowers score as max_depth increases.
        let depth = if ts.max_depth > 0 {
            ts.max_depth
        } else {
            // Compute depth on the fly if not pre-set
            ts.terms
                .iter()
                .map(|&t| self.term_depth(t, manager, 0, 20))
                .max()
                .unwrap_or(0)
        };
        let depth_component = 1.0 / (1.0 + depth as f64);

        // (b) Shared variable component: more shared variables → higher score.
        let shared = if ts.shared_var_count > 0 {
            ts.shared_var_count
        } else {
            // Compute shared vars on the fly
            self.count_shared_vars(&ts.terms, manager)
        };
        let shared_component = 1.0 + shared as f64;

        // (c) Ground-term reachability: terms that are ground (no free vars) are
        //     reachable in the E-graph and provide stronger triggering.
        let ground_count = ts
            .terms
            .iter()
            .filter(|&&t| self.is_ground(t, manager))
            .count();
        let ground_component = 1.0 + ground_count as f64 * 0.5;

        depth_component * shared_component * ground_component
    }

    /// Compute term depth (capped at `max_depth_cap` to avoid large recursion)
    fn term_depth(&self, term: TermId, manager: &TermManager, current: usize, cap: usize) -> usize {
        nixie_core::stack_guard!(0);
        if current >= cap {
            return current;
        }
        let Some(t) = manager.get(term) else {
            return current;
        };
        match &t.kind {
            TermKind::Apply { args, .. } => args
                .iter()
                .map(|&a| self.term_depth(a, manager, current + 1, cap))
                .max()
                .unwrap_or(current),
            TermKind::Not(a) | TermKind::Neg(a) => self.term_depth(*a, manager, current + 1, cap),
            TermKind::And(args) | TermKind::Or(args) => args
                .iter()
                .map(|&a| self.term_depth(a, manager, current + 1, cap))
                .max()
                .unwrap_or(current),
            TermKind::Eq(l, r)
            | TermKind::Lt(l, r)
            | TermKind::Le(l, r)
            | TermKind::Gt(l, r)
            | TermKind::Ge(l, r) => {
                let ld = self.term_depth(*l, manager, current + 1, cap);
                let rd = self.term_depth(*r, manager, current + 1, cap);
                ld.max(rd)
            }
            _ => current,
        }
    }

    /// Count variables that appear in more than one term (shared across the trigger set)
    fn count_shared_vars(&self, terms: &[TermId], manager: &TermManager) -> usize {
        if terms.len() <= 1 {
            return 0;
        }

        let var_sets: Vec<FxHashSet<Spur>> = terms
            .iter()
            .map(|&t| self.collect_vars(t, manager))
            .collect();

        let mut frequencies: FxHashMap<Spur, usize> = FxHashMap::default();
        for vars in &var_sets {
            for &var in vars {
                *frequencies.entry(var).or_insert(0) += 1;
            }
        }

        frequencies.values().filter(|&&count| count >= 2).count()
    }

    /// Collect variable names over the trigger-scoring descent set.
    ///
    /// Explicit-stack walk with a visited set (a set-valued result, so
    /// traversal order is irrelevant); no input depth can overflow the call
    /// stack. The descent set (`Apply` args, `Not`/`Neg`, `And`/`Or`,
    /// comparison sides) is the retired recursion's, unchanged.
    fn collect_vars(&self, term: TermId, manager: &TermManager) -> FxHashSet<Spur> {
        let mut vars = FxHashSet::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut work = vec![term];

        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }
            let Some(t) = manager.get(t_id) else {
                continue;
            };
            if let TermKind::Var(name) = t.kind {
                vars.insert(name);
                continue;
            }
            match &t.kind {
                TermKind::Apply { args, .. } => work.extend(args.iter().copied()),
                TermKind::Not(a) | TermKind::Neg(a) => work.push(*a),
                TermKind::And(args) | TermKind::Or(args) => work.extend(args.iter().copied()),
                TermKind::Eq(l, r)
                | TermKind::Lt(l, r)
                | TermKind::Le(l, r)
                | TermKind::Gt(l, r)
                | TermKind::Ge(l, r) => {
                    work.push(*l);
                    work.push(*r);
                }
                _ => {}
            }
        }

        vars
    }

    /// Return true if the term contains no free variables
    fn is_ground(&self, term: TermId, manager: &TermManager) -> bool {
        self.collect_vars(term, manager).is_empty()
    }
}

#[cfg(test)]
mod tests;
