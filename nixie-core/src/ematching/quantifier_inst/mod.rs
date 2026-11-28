//! Quantifier instantiation engine for E-matching
//!
//! This module provides the core quantifier instantiation engine that matches
//! trigger patterns against ground terms in the term pool and produces
//! instantiation lemmas.
//!
//! Pattern/candidate matching itself lives in the private `matcher`
//! submodule, which replaced a native lockstep recursion with an explicit
//! backtracking goal machine.

mod matcher;

use crate::ast::{TermId, TermKind, TermManager};
use crate::ematching::substitution::Substitution;
use crate::ematching::trigger::Trigger;
use crate::error::Result;
use crate::interner::Spur;
use crate::prelude::*;

use matcher::match_term;

/// Configuration for the E-matching engine
#[derive(Debug, Clone)]
pub struct EmatchConfig {
    /// Maximum number of instantiations per matching round
    pub max_instances_per_round: usize,
    /// Maximum total number of instantiations allowed
    pub max_total_instances: usize,
    /// Whether to use modification time heuristics
    pub use_mod_time: bool,
    /// Whether to use relevancy filtering
    pub use_relevancy: bool,
}

impl Default for EmatchConfig {
    fn default() -> Self {
        Self {
            max_instances_per_round: 1000,
            max_total_instances: 100000,
            use_mod_time: true,
            use_relevancy: true,
        }
    }
}

/// Statistics for E-matching
#[derive(Debug, Clone, Default)]
pub struct EmatchStats {
    /// Number of matching rounds executed
    pub rounds: usize,
    /// Total number of instantiations created
    pub total_instantiations: usize,
    /// Number of instantiations in the last round
    pub last_round_instantiations: usize,
    /// Number of candidate terms considered
    pub candidates_considered: usize,
    /// Number of match attempts
    pub match_attempts: usize,
    /// Number of successful matches
    pub successful_matches: usize,
    /// Number of deduplicated (skipped) matches
    pub deduplicated: usize,
}

/// E-matching engine
#[derive(Debug)]
pub struct EmatchEngine {
    config: EmatchConfig,
    quantifiers: Vec<QuantifierInfo>,
    cache: InstantiationCache,
    stats: EmatchStats,
    /// Quantifiers suspended from matching (see [`Self::suspend_quantifier`]).
    suspended: FxHashSet<TermId>,
}

/// Information about a quantifier
#[derive(Debug, Clone)]
pub struct QuantifierInfo {
    /// The term ID of the quantifier
    pub quant_id: TermId,
    /// Triggers for this quantifier
    pub triggers: Vec<Trigger>,
}

/// Cache for instantiations to prevent redundant work
#[derive(Debug, Default)]
pub struct InstantiationCache {
    /// Per-quantifier deduplication: quant_id -> set of substitution keys
    cache: FxHashMap<TermId, FxHashSet<Vec<(Spur, TermId)>>>,
}

impl InstantiationCache {
    /// Check if a substitution was already generated for a quantifier.
    /// Returns true if this is a new (unseen) substitution.
    fn insert_if_new(&mut self, quant_id: TermId, subst: &Substitution) -> bool {
        let mut key: Vec<(Spur, TermId)> = subst.iter().map(|(&k, &v)| (k, v)).collect();
        key.sort_by_key(|(k, _)| k.into_inner());
        let seen = self.cache.entry(quant_id).or_default();
        seen.insert(key)
    }

    fn clear(&mut self) {
        self.cache.clear();
    }
}

/// Context for instantiation
#[derive(Debug)]
pub struct InstantiationContext {
    /// Current matching round number
    pub round: usize,
}

/// Result of instantiation
#[derive(Debug, Clone)]
pub struct InstantiationResult {
    /// The instantiated terms created
    pub instances: Vec<TermId>,
}

impl EmatchEngine {
    /// Create a new E-matching engine with the given configuration
    pub fn new(config: EmatchConfig) -> Self {
        Self {
            config,
            quantifiers: Vec::new(),
            cache: InstantiationCache::default(),
            stats: EmatchStats::default(),
            suspended: FxHashSet::default(),
        }
    }

    /// Register a quantifier with its triggers
    pub fn register_quantifier(
        &mut self,
        quant_id: TermId,
        triggers: Vec<Trigger>,
        _manager: &mut TermManager,
    ) -> Result<()> {
        self.quantifiers.push(QuantifierInfo { quant_id, triggers });
        Ok(())
    }

    /// Number of quantifiers currently registered.
    ///
    /// Registration is append-only, so this doubles as a restore point for an
    /// incremental solver: record it before entering an assertion scope and
    /// hand it back to [`EmatchEngine::truncate_quantifiers`] when the scope is
    /// popped.
    #[must_use]
    pub fn num_quantifiers(&self) -> usize {
        self.quantifiers.len()
    }

    /// Drop every quantifier registered after the `len`-th one.
    ///
    /// The instantiation dedup cache is cleared as well: its entries record
    /// which lemmas have already been emitted, and those lemmas are retracted
    /// together with the scope that produced them.  Keeping the cache would
    /// suppress a lemma that a later scope still needs (an unsound
    /// under-approximation); clearing it only costs re-derivation.
    pub fn truncate_quantifiers(&mut self, len: usize) {
        if len >= self.quantifiers.len() {
            return;
        }
        self.quantifiers.truncate(len);
        self.cache.clear();
    }

    /// Suspend E-matching for one quantifier: its triggers stop firing
    /// until lifted.  Used by the MBQI integration when a constructor
    /// table owns the quantifier's defining role: matches at compound
    /// terms would mint ever-deeper compounds (the chase this module
    /// exists to kill), while the table plus its semantic-domain pins
    /// already cover every relevant tuple.
    pub fn suspend_quantifier(&mut self, quant_id: TermId) {
        self.suspended.insert(quant_id);
    }

    /// Lift a suspension (see [`Self::suspend_quantifier`]).
    pub fn unsuspend_quantifier(&mut self, quant_id: TermId) {
        self.suspended.remove(&quant_id);
    }

    /// Perform one round of E-matching and return instantiated terms.
    ///
    /// For each registered quantifier, iterates over its trigger patterns and
    /// attempts to match them against ground terms in the TermManager. Successful
    /// matches produce substitutions which are applied to the quantifier body to
    /// create instantiation lemmas.
    pub fn match_round(&mut self, manager: &mut TermManager) -> Result<Vec<TermId>> {
        self.stats.rounds += 1;
        let mut results = Vec::new();
        let max_this_round = self.config.max_instances_per_round;
        let max_total = self.config.max_total_instances;

        // Collect all term IDs upfront to avoid borrow conflicts
        let num_terms = manager.len();
        let all_term_ids: Vec<TermId> = (0..num_terms).map(|i| TermId::new(i as u32)).collect();

        // Clone quantifier info to avoid borrow conflict with self
        let quantifiers: Vec<QuantifierInfo> = self.quantifiers.clone();

        for quant_info in &quantifiers {
            if results.len() >= max_this_round || self.stats.total_instantiations >= max_total {
                break;
            }
            // Suspended quantifiers (see [`EmatchEngine::suspend_quantifier`]).
            if self.suspended.contains(&quant_info.quant_id) {
                continue;
            }

            // Extract quantifier body and bound variables
            let (vars, body) = {
                let Some(quant_term) = manager.get(quant_info.quant_id) else {
                    continue;
                };
                match &quant_term.kind {
                    TermKind::Forall { vars, body, .. } | TermKind::Exists { vars, body, .. } => {
                        (vars.clone(), *body)
                    }
                    _ => continue,
                }
            };

            for trigger in &quant_info.triggers {
                if results.len() >= max_this_round || self.stats.total_instantiations >= max_total {
                    break;
                }

                // For single-pattern triggers, match directly.
                // For multi-pattern triggers, all patterns must match simultaneously.
                let matches = if trigger.patterns.len() == 1 {
                    self.match_single_pattern(trigger.patterns[0], &vars, &all_term_ids, manager)
                } else {
                    self.match_multi_pattern(&trigger.patterns, &vars, &all_term_ids, manager)
                };

                for subst in matches {
                    if results.len() >= max_this_round
                        || self.stats.total_instantiations >= max_total
                    {
                        break;
                    }

                    self.stats.successful_matches += 1;

                    // Deduplication
                    if !self.cache.insert_if_new(quant_info.quant_id, &subst) {
                        self.stats.deduplicated += 1;
                        continue;
                    }

                    // Apply substitution to the quantifier body
                    let instance = subst.apply(body, manager)?;
                    results.push(instance);
                    self.stats.total_instantiations += 1;
                }
            }
        }

        self.stats.last_round_instantiations = results.len();
        Ok(results)
    }

    /// Match a single pattern term against all ground terms in the term pool.
    fn match_single_pattern(
        &mut self,
        pattern: TermId,
        bound_vars: &[(Spur, crate::sort::SortId)],
        all_term_ids: &[TermId],
        manager: &TermManager,
    ) -> Vec<Substitution> {
        let bound_var_names: FxHashSet<Spur> = bound_vars.iter().map(|(name, _)| *name).collect();

        let mut results = Vec::new();

        let Some(pattern_term) = manager.get(pattern) else {
            return results;
        };
        let pattern_top = TopLevelShape::from_term_kind(&pattern_term.kind);

        for &candidate_id in all_term_ids {
            let Some(candidate_term) = manager.get(candidate_id) else {
                continue;
            };
            let candidate_top = TopLevelShape::from_term_kind(&candidate_term.kind);
            if !pattern_top.compatible_with(&candidate_top) {
                continue;
            }

            self.stats.candidates_considered += 1;
            self.stats.match_attempts += 1;

            let mut subst = Substitution::new();
            if match_term(pattern, candidate_id, &bound_var_names, &mut subst, manager)
                && bound_vars.iter().all(|(name, _)| subst.contains(name))
            {
                results.push(subst);
            }
        }

        results
    }

    /// Match multiple patterns simultaneously with a consistent substitution.
    fn match_multi_pattern(
        &mut self,
        patterns: &[TermId],
        bound_vars: &[(Spur, crate::sort::SortId)],
        all_term_ids: &[TermId],
        manager: &TermManager,
    ) -> Vec<Substitution> {
        if patterns.is_empty() {
            return Vec::new();
        }

        let first_matches =
            self.match_single_pattern(patterns[0], bound_vars, all_term_ids, manager);

        if patterns.len() == 1 {
            return first_matches;
        }

        let bound_var_names: FxHashSet<Spur> = bound_vars.iter().map(|(name, _)| *name).collect();

        let mut current_results = first_matches;

        for &pat in &patterns[1..] {
            let mut next_results = Vec::new();

            for existing_subst in &current_results {
                let Some(pattern_term) = manager.get(pat) else {
                    continue;
                };
                let pattern_top = TopLevelShape::from_term_kind(&pattern_term.kind);

                for &candidate_id in all_term_ids {
                    let Some(candidate_term) = manager.get(candidate_id) else {
                        continue;
                    };
                    let candidate_top = TopLevelShape::from_term_kind(&candidate_term.kind);
                    if !pattern_top.compatible_with(&candidate_top) {
                        continue;
                    }

                    let mut extended_subst = existing_subst.clone();
                    if match_term(
                        pat,
                        candidate_id,
                        &bound_var_names,
                        &mut extended_subst,
                        manager,
                    ) {
                        next_results.push(extended_subst);
                    }
                }
            }

            current_results = next_results;
        }

        current_results
            .into_iter()
            .filter(|subst| bound_vars.iter().all(|(name, _)| subst.contains(name)))
            .collect()
    }

    /// Get statistics for this engine
    pub fn stats(&self) -> &EmatchStats {
        &self.stats
    }

    /// Reset the engine to its initial state
    pub fn reset(&mut self) {
        self.quantifiers.clear();
        self.cache.clear();
        self.stats = EmatchStats::default();
    }
}

/// Top-level shape of a term, used for fast pre-filtering of candidates.
#[derive(Debug, Clone, PartialEq, Eq)]
enum TopLevelShape {
    Apply { func: Spur, arity: usize },
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    Add(usize),
    Mul(usize),
    And(usize),
    Or(usize),
    Not,
    Neg,
    Implies,
    Ite,
    Select,
    Store,
    Sub,
    Div,
    Variable,
    Other,
}

impl TopLevelShape {
    fn from_term_kind(kind: &TermKind) -> Self {
        match kind {
            TermKind::Var(_) => Self::Variable,
            TermKind::Apply { func, args } => Self::Apply {
                func: *func,
                arity: args.len(),
            },
            TermKind::Eq(_, _) => Self::Eq,
            TermKind::Lt(_, _) => Self::Lt,
            TermKind::Le(_, _) => Self::Le,
            TermKind::Gt(_, _) => Self::Gt,
            TermKind::Ge(_, _) => Self::Ge,
            TermKind::Add(args) => Self::Add(args.len()),
            TermKind::Mul(args) => Self::Mul(args.len()),
            TermKind::And(args) => Self::And(args.len()),
            TermKind::Or(args) => Self::Or(args.len()),
            TermKind::Not(_) => Self::Not,
            TermKind::Neg(_) => Self::Neg,
            TermKind::Implies(_, _) => Self::Implies,
            TermKind::Ite(_, _, _) => Self::Ite,
            TermKind::Select(_, _) => Self::Select,
            TermKind::Store(_, _, _) => Self::Store,
            TermKind::Sub(_, _) => Self::Sub,
            TermKind::Div(_, _) => Self::Div,
            _ => Self::Other,
        }
    }

    /// A Variable pattern is compatible with anything.
    fn compatible_with(&self, candidate: &Self) -> bool {
        if matches!(self, Self::Variable) {
            return true;
        }
        self == candidate
    }
}

#[cfg(test)]
mod tests;
