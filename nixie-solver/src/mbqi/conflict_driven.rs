//! Conflict-Driven Quantifier Instantiation (CDQI)
//!
//! When theory conflicts involve quantified formulas, this module extracts
//! relevant instances from conflict analysis and uses conflict clause
//! participation to guide which quantifier instances to add.
//!
//! Key ideas:
//! - Analyze conflict clauses to extract terms relevant to quantified formulas
//! - Score quantifier instances by how often they participate in conflicts
//! - Prioritize instances that are likely to resolve or contribute to conflicts
//! - Keep a relevance score that decays over time (activity-style aging)

#![allow(
    missing_docs,
    reason = "docs lag for this module's items (part of the 202-item backlog counted in issue #58); the module docs state the contract"
)]
use crate::prelude::*;
#[cfg(test)]
use nixie_core::ast::{TermId, TermKind, TermManager};
#[cfg(test)]
use nixie_core::interner::Spur;
#[cfg(test)]
use nixie_core::sort::SortId;

use super::QuantifierId;
#[cfg(test)]
use super::model_completion::CompletedModel;
#[cfg(test)]
use super::{Instantiation, InstantiationReason, QuantifiedFormula};

/// Configuration for conflict-driven instantiation
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct CDQIConfig {
    /// Maximum instances to generate per conflict
    pub max_instances_per_conflict: usize,
    /// Relevance decay factor (0..1, higher = slower decay)
    pub relevance_decay: f64,
    /// Minimum relevance score to keep tracking
    pub min_relevance_threshold: f64,
    /// Maximum tracked instances (memory limit)
    pub max_tracked_instances: usize,
    /// Bonus score for instances matching conflict variables
    pub conflict_variable_bonus: f64,
}
#[cfg(test)]
impl Default for CDQIConfig {
    fn default() -> Self {
        Self {
            max_instances_per_conflict: 10,
            relevance_decay: 0.95,
            min_relevance_threshold: 0.01,
            max_tracked_instances: 10000,
            conflict_variable_bonus: 2.0,
        }
    }
}

/// A tracked instance with relevance scoring
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct TrackedInstance {
    /// The quantifier this instance belongs to
    pub quantifier: TermId,
    /// The substitution
    pub substitution: FxHashMap<Spur, TermId>,
    /// The ground body
    pub result: TermId,
    /// Relevance score (activity-style, decays over time)
    pub relevance_score: f64,
    /// Number of conflicts this instance participated in
    pub conflict_count: u64,
    /// Generation when this instance was created
    pub creation_generation: u32,
    /// Last conflict generation this participated in
    pub last_conflict_generation: u32,
}

#[cfg(test)]
impl TrackedInstance {
    /// Create a new tracked instance
    #[cfg(test)]
    pub fn new(
        quantifier: TermId,
        substitution: FxHashMap<Spur, TermId>,
        result: TermId,
        generation: u32,
    ) -> Self {
        Self {
            quantifier,
            substitution,
            result,
            relevance_score: 1.0,
            conflict_count: 0,
            creation_generation: generation,
            last_conflict_generation: 0,
        }
    }

    /// Bump the relevance score when participating in a conflict
    #[cfg(test)]
    pub(crate) fn bump_relevance(&mut self, bonus: f64, generation: u32) {
        self.relevance_score += bonus;
        self.conflict_count += 1;
        self.last_conflict_generation = generation;
    }

    /// Apply decay to the relevance score
    #[cfg(test)]
    pub fn decay(&mut self, factor: f64) {
        self.relevance_score *= factor;
    }

    /// Convert to an Instantiation
    #[cfg(test)]
    pub(crate) fn to_instantiation(&self) -> Instantiation {
        Instantiation::with_reason(
            self.quantifier,
            self.substitution.clone(),
            self.result,
            self.creation_generation,
            InstantiationReason::Conflict,
        )
    }
}

/// Conflict analysis result
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct ConflictAnalysis {
    /// Terms involved in the conflict
    pub conflict_terms: Vec<TermId>,
    /// Variables (bound variable names) that appear in the conflict
    pub conflict_variables: FxHashSet<Spur>,
    /// Ground values found in the conflict
    pub ground_values: FxHashMap<SortId, Vec<TermId>>,
    /// Quantifiers potentially related to the conflict
    pub related_quantifiers: Vec<TermId>,
}

/// VSIDS-style conflict activity scores for quantifiers.
#[derive(Debug, Clone)]
pub struct ConflictScores {
    /// Integer activity score by quantifier.
    pub scores: HashMap<QuantifierId, u32>,
    /// Multiplicative decay factor applied on restart.
    pub decay_factor: f64,
}

impl ConflictScores {
    /// Create a new score table.
    pub fn new(decay_factor: f64) -> Self {
        Self {
            scores: HashMap::new(),
            decay_factor,
        }
    }

    /// Record a conflict for one quantifier.
    pub fn record_conflict(&mut self, qid: QuantifierId) {
        let entry = self.scores.entry(qid).or_insert(0);
        *entry = entry.saturating_add(1);
    }

    /// Apply decay to all scores on restart.
    pub fn decay_on_restart(&mut self) {
        for score in self.scores.values_mut() {
            *score = ((*score as f64) * self.decay_factor).round() as u32;
        }
    }

    /// Return quantifiers in descending priority order.
    pub fn priority_order(&self) -> Vec<QuantifierId> {
        let mut ordered: Vec<_> = self
            .scores
            .iter()
            .map(|(&qid, &score)| (qid, score))
            .collect();
        ordered.sort_by(|(lhs_qid, lhs_score), (rhs_qid, rhs_score)| {
            rhs_score.cmp(lhs_score).then_with(|| lhs_qid.cmp(rhs_qid))
        });
        ordered.into_iter().map(|(qid, _)| qid).collect()
    }

    /// Read one score.
    pub fn score(&self, qid: QuantifierId) -> Option<u32> {
        self.scores.get(&qid).copied()
    }
}

/// Conflict-driven quantifier instantiation engine
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct ConflictDrivenInstantiator {
    /// Configuration
    config: CDQIConfig,
    /// Tracked instances with relevance scores
    tracked_instances: Vec<TrackedInstance>,
    /// Index: quantifier -> tracked instance indices
    quantifier_index: FxHashMap<TermId, Vec<usize>>,
    /// Deduplication: (quantifier, sorted binding) -> index
    dedup: FxHashMap<(TermId, Vec<(Spur, TermId)>), usize>,
    /// Current generation counter
    generation: u32,
    /// Quantifier conflict activity
    conflict_scores: ConflictScores,
    /// Statistics
    stats: CDQIStats,
}

/// Statistics for conflict-driven instantiation
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct CDQIStats {
    /// Total conflicts analyzed
    pub conflicts_analyzed: u64,
    /// Total instances generated from conflicts
    pub instances_from_conflicts: u64,
    /// Total relevance bumps
    pub relevance_bumps: u64,
    /// Total instances pruned (below threshold)
    pub instances_pruned: u64,
    /// Total decay rounds
    pub decay_rounds: u64,
    /// Peak tracked instances
    pub peak_tracked: usize,
}

#[cfg(test)]
impl ConflictDrivenInstantiator {
    /// Create a new conflict-driven instantiator
    #[cfg(test)]
    pub fn new(config: CDQIConfig) -> Self {
        let relevance_decay = config.relevance_decay;
        Self {
            config,
            tracked_instances: Vec::new(),
            quantifier_index: FxHashMap::default(),
            dedup: FxHashMap::default(),
            generation: 0,
            conflict_scores: ConflictScores::new(relevance_decay),
            stats: CDQIStats::default(),
        }
    }

    /// Create with default config
    #[cfg(test)]
    pub fn default_config() -> Self {
        Self::new(CDQIConfig::default())
    }

    /// Analyze a conflict and generate relevant instantiations.
    ///
    /// When a theory conflict is detected, this method:
    /// 1. Extracts terms and ground values from the conflict clause
    /// 2. Identifies which quantifiers are relevant
    /// 3. Builds instantiations using conflict terms as witnesses
    /// 4. Bumps relevance of existing instances that match conflict terms
    #[cfg(test)]
    pub fn analyze_conflict(
        &mut self,
        conflict_clause: &[TermId],
        quantifiers: &[QuantifiedFormula],
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        self.generation += 1;
        self.stats.conflicts_analyzed += 1;

        // Step 1: Analyze the conflict
        let analysis = self.extract_conflict_info(conflict_clause, quantifiers, manager);
        for &qid in &analysis.related_quantifiers {
            self.conflict_scores.record_conflict(qid);
        }

        // Step 2: Bump relevance of existing instances that match
        self.bump_matching_instances(&analysis);

        // Step 3: Generate new instances from conflict
        let new_instances =
            self.generate_instances_from_conflict(&analysis, quantifiers, model, manager);

        // Step 4: Apply decay to all tracked instances
        self.apply_decay();

        // Step 5: Prune low-relevance instances
        self.prune_low_relevance();

        new_instances
    }

    /// Extract information from a conflict clause
    #[cfg(test)]
    fn extract_conflict_info(
        &self,
        conflict_clause: &[TermId],
        quantifiers: &[QuantifiedFormula],
        manager: &TermManager,
    ) -> ConflictAnalysis {
        let mut analysis = ConflictAnalysis {
            conflict_terms: Vec::new(),
            conflict_variables: FxHashSet::default(),
            ground_values: FxHashMap::default(),
            related_quantifiers: Vec::new(),
        };

        // Collect all terms and ground values from the conflict
        let mut visited = FxHashSet::default();
        for &term in conflict_clause {
            self.collect_conflict_terms(term, &mut analysis, &mut visited, manager);
        }

        // Find quantifiers whose body terms overlap with conflict terms
        let conflict_set: FxHashSet<TermId> = analysis.conflict_terms.iter().copied().collect();
        for qf in quantifiers {
            if self.quantifier_overlaps_conflict(qf, &conflict_set, manager) {
                analysis.related_quantifiers.push(qf.term);
            }
        }

        analysis
    }

    /// Collect terms from a conflict clause.
    ///
    /// Explicit-stack pre-order walk (children pushed in reverse so they are
    /// visited left-to-right, preserving the retired recursion's collection
    /// order exactly); no input depth can overflow the call stack. The
    /// descent set is unchanged: kinds outside it are recorded as conflict
    /// terms but deliberately not descended by this heuristic.
    #[cfg(test)]
    fn collect_conflict_terms(
        &self,
        term: TermId,
        analysis: &mut ConflictAnalysis,
        visited: &mut FxHashSet<TermId>,
        manager: &TermManager,
    ) {
        let mut work = vec![term];
        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }
            analysis.conflict_terms.push(t_id);

            let Some(t) = manager.get(t_id) else {
                continue;
            };

            // Collect ground values by sort
            match &t.kind {
                TermKind::IntConst(_) | TermKind::RealConst(_) | TermKind::BitVecConst { .. } => {
                    analysis.ground_values.entry(t.sort).or_default().push(t_id);
                }
                TermKind::True | TermKind::False => {
                    analysis.ground_values.entry(t.sort).or_default().push(t_id);
                }
                TermKind::Var(name) => {
                    analysis.conflict_variables.insert(*name);
                }
                _ => {}
            }

            // Descend
            match &t.kind {
                TermKind::Not(a) | TermKind::Neg(a) => work.push(*a),
                TermKind::And(args) | TermKind::Or(args) => {
                    for &a in args.iter().rev() {
                        work.push(a);
                    }
                }
                TermKind::Eq(l, r)
                | TermKind::Lt(l, r)
                | TermKind::Le(l, r)
                | TermKind::Gt(l, r)
                | TermKind::Ge(l, r)
                | TermKind::Implies(l, r)
                | TermKind::Sub(l, r)
                | TermKind::Div(l, r)
                | TermKind::Mod(l, r) => {
                    work.push(*r);
                    work.push(*l);
                }
                TermKind::Add(args) | TermKind::Mul(args) => {
                    for &a in args.iter().rev() {
                        work.push(a);
                    }
                }
                TermKind::Ite(c, t_br, e_br) => {
                    work.push(*e_br);
                    work.push(*t_br);
                    work.push(*c);
                }
                TermKind::Apply { args, .. } => {
                    for &a in args.iter().rev() {
                        work.push(a);
                    }
                }
                TermKind::Select(arr, idx) => {
                    work.push(*idx);
                    work.push(*arr);
                }
                TermKind::Store(arr, idx, val) => {
                    work.push(*val);
                    work.push(*idx);
                    work.push(*arr);
                }
                _ => {}
            }
        }
    }

    /// Check if a quantifier's body overlaps with conflict terms
    #[cfg(test)]
    fn quantifier_overlaps_conflict(
        &self,
        qf: &QuantifiedFormula,
        conflict_set: &FxHashSet<TermId>,
        manager: &TermManager,
    ) -> bool {
        // Check if any function symbols in the quantifier body appear in the conflict
        let body_funcs = self.collect_function_symbols(qf.body, manager);
        let conflict_funcs: FxHashSet<Spur> = conflict_set
            .iter()
            .flat_map(|&t| self.collect_function_symbols(t, manager))
            .collect();

        body_funcs.intersection(&conflict_funcs).next().is_some()
    }

    /// Collect function symbol names from a term.
    ///
    /// Explicit-stack walk with a visited set (the output is a set, so
    /// traversal order is irrelevant); no input depth can overflow the call
    /// stack. The descent set (`Apply` args, `Not`/`Neg`, `And`/`Or`,
    /// `Eq`/`Lt`/`Le`/`Implies` sides) is the retired recursion's, unchanged.
    #[cfg(test)]
    fn collect_function_symbols(&self, term: TermId, manager: &TermManager) -> FxHashSet<Spur> {
        let mut symbols = FxHashSet::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut work = vec![term];
        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }

            let Some(t) = manager.get(t_id) else {
                continue;
            };

            if let TermKind::Apply { func, args } = &t.kind {
                symbols.insert(*func);
                for &a in args.iter() {
                    work.push(a);
                }
            }

            match &t.kind {
                TermKind::Not(a) | TermKind::Neg(a) => work.push(*a),
                TermKind::And(args) | TermKind::Or(args) => {
                    for &a in args {
                        work.push(a);
                    }
                }
                TermKind::Eq(l, r)
                | TermKind::Lt(l, r)
                | TermKind::Le(l, r)
                | TermKind::Implies(l, r) => {
                    work.push(*l);
                    work.push(*r);
                }
                _ => {}
            }
        }
        symbols
    }

    /// Bump relevance of tracked instances that match the conflict
    #[cfg(test)]
    fn bump_matching_instances(&mut self, analysis: &ConflictAnalysis) {
        let conflict_set: FxHashSet<TermId> = analysis.conflict_terms.iter().copied().collect();
        let bonus = self.config.conflict_variable_bonus;
        let current_gen = self.generation;

        for inst in &mut self.tracked_instances {
            // Check if this instance's result term appears in the conflict
            if conflict_set.contains(&inst.result) {
                inst.bump_relevance(bonus, current_gen);
                self.stats.relevance_bumps += 1;
            }
            // Check if any substitution value appears in the conflict
            for &val in inst.substitution.values() {
                if conflict_set.contains(&val) {
                    inst.bump_relevance(bonus * 0.5, current_gen);
                    self.stats.relevance_bumps += 1;
                    break; // only bump once per instance for sub values
                }
            }
        }
    }

    /// Generate new instances from conflict analysis
    #[cfg(test)]
    fn generate_instances_from_conflict(
        &mut self,
        analysis: &ConflictAnalysis,
        quantifiers: &[QuantifiedFormula],
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        let mut new_instances = Vec::new();

        for qf in quantifiers {
            if !qf.can_instantiate() || !qf.is_universal {
                continue;
            }

            // Only instantiate quantifiers related to the conflict
            if !analysis.related_quantifiers.contains(&qf.term) {
                continue;
            }

            // Build assignments from conflict ground values
            let assignments = self.build_conflict_assignments(qf, analysis, model, manager);

            for assignment in assignments {
                if new_instances.len() >= self.config.max_instances_per_conflict {
                    break;
                }

                // Check deduplication
                let binding_key = Self::make_binding_key(&assignment, qf);
                let dedup_key = (qf.term, binding_key.clone());
                if self.dedup.contains_key(&dedup_key) {
                    continue;
                }

                let ground_body = self.apply_substitution(qf.body, &assignment, manager);

                // Skip tautologies
                if manager
                    .get(ground_body)
                    .is_some_and(|t| matches!(t.kind, TermKind::True))
                {
                    continue;
                }

                let inst = Instantiation::with_reason(
                    qf.term,
                    assignment.clone(),
                    ground_body,
                    self.generation,
                    InstantiationReason::Conflict,
                );

                // Track the instance
                let tracked =
                    TrackedInstance::new(qf.term, assignment, ground_body, self.generation);
                let idx = self.tracked_instances.len();
                self.tracked_instances.push(tracked);
                self.quantifier_index.entry(qf.term).or_default().push(idx);
                self.dedup.insert(dedup_key, idx);

                if self.tracked_instances.len() > self.stats.peak_tracked {
                    self.stats.peak_tracked = self.tracked_instances.len();
                }

                new_instances.push(inst);
                self.stats.instances_from_conflicts += 1;
            }
        }

        new_instances
    }

    /// Build assignments from conflict ground values
    #[cfg(test)]
    fn build_conflict_assignments(
        &self,
        qf: &QuantifiedFormula,
        analysis: &ConflictAnalysis,
        model: &CompletedModel,
        _manager: &TermManager,
    ) -> Vec<FxHashMap<Spur, TermId>> {
        let mut assignments = Vec::new();

        // For each bound variable, collect candidate values from:
        // 1. Ground values in the conflict that match the sort
        // 2. Model values for the sort
        let mut candidates_per_var: Vec<Vec<TermId>> = Vec::new();

        for &(name, sort) in &qf.bound_vars {
            let mut cands = Vec::new();

            // Priority 1: values from conflict
            if let Some(conflict_vals) = analysis.ground_values.get(&sort) {
                cands.extend_from_slice(conflict_vals);
            }

            // Priority 2: values from model universe
            if let Some(universe) = model.universe(sort) {
                for &val in universe {
                    if !cands.contains(&val) {
                        cands.push(val);
                    }
                }
            }

            // Limit candidates
            cands.truncate(self.config.max_instances_per_conflict);
            candidates_per_var.push(cands);

            // Store the variable name for assignment building
            let _ = name;
        }

        // If any variable has no candidates, return empty
        if candidates_per_var.iter().any(|c| c.is_empty()) {
            return assignments;
        }

        // Enumerate combinations (limited)
        let max_combos = self.config.max_instances_per_conflict;
        let mut indices = vec![0usize; qf.bound_vars.len()];

        for _ in 0..max_combos {
            let mut assignment = FxHashMap::default();
            let mut valid = true;

            for (i, &idx) in indices.iter().enumerate() {
                if let Some(cands) = candidates_per_var.get(i) {
                    if let Some(&val) = cands.get(idx) {
                        let (name, _) = qf.bound_vars[i];
                        assignment.insert(name, val);
                    } else {
                        valid = false;
                        break;
                    }
                }
            }

            if valid && assignment.len() == qf.bound_vars.len() {
                assignments.push(assignment);
            }

            // Increment indices (odometer)
            let mut carry = true;
            for (i, idx) in indices.iter_mut().enumerate() {
                if carry {
                    *idx += 1;
                    let limit = candidates_per_var.get(i).map_or(1, |c| c.len());
                    if *idx >= limit {
                        *idx = 0;
                    } else {
                        carry = false;
                    }
                }
            }
            if carry {
                break;
            }
        }

        assignments
    }

    /// Make a sorted binding key for deduplication
    #[cfg(test)]
    fn make_binding_key(
        assignment: &FxHashMap<Spur, TermId>,
        _qf: &QuantifiedFormula,
    ) -> Vec<(Spur, TermId)> {
        let mut key: Vec<_> = assignment.iter().map(|(&k, &v)| (k, v)).collect();
        key.sort_by_key(|(k, _)| *k);
        key
    }

    /// Substitute a quantifier's bound variables in `term`, by variable name.
    ///
    /// Delegates to [`utils::substitute`](crate::mbqi::macros::utils::substitute),
    /// the one shared implementation for this crate, which resolves the
    /// name-keyed map against the term's actual free occurrences and hands the
    /// result to [`TermManager::substitute`].
    ///
    /// This used to be a local recursive walk with a memo table and a
    /// `TermKind` whitelist that ended in `_ => term`, so every kind outside
    /// the whitelist was returned **unchanged** -- the whitelist covered 19 kinds, so
    /// `Xor`, `Distinct`, every bit-vector, string, floating-point and
    /// datatype operator, and every binder fell through. A
    /// bound variable sitting anywhere under such a kind therefore survived
    /// into the "ground instance", which is then not an instance at all: the
    /// engine reported a substitution it had not performed. Four
    /// near-identical copies of that walk existed in this module (here, and in
    /// `instantiation`, `counterexample`, `lazy_instantiation`,
    /// `conflict_driven`); they are all now this one call, because a duplicate
    /// that has diverged four times will diverge again.
    ///
    /// The shared routine additionally descends into
    /// `Forall`/`Exists`/`Let`/`Match` bodies, bindings, cases and trigger
    /// patterns with capture-avoiding alpha-renaming, and walks with an
    /// explicit heap stack rather than native recursion.
    ///
    /// [`TermManager::substitute`]: nixie_core::ast::TermManager::substitute
    #[cfg(test)]
    fn apply_substitution(
        &self,
        term: TermId,
        subst: &FxHashMap<Spur, TermId>,
        manager: &mut TermManager,
    ) -> TermId {
        crate::mbqi::macros::utils::substitute(term, subst, manager)
    }

    /// Apply decay to all tracked instances
    #[cfg(test)]
    fn apply_decay(&mut self) {
        let factor = self.config.relevance_decay;
        for inst in &mut self.tracked_instances {
            inst.decay(factor);
        }
        self.stats.decay_rounds += 1;
    }

    /// Prune instances with relevance below threshold
    #[cfg(test)]
    fn prune_low_relevance(&mut self) {
        let threshold = self.config.min_relevance_threshold;
        let max = self.config.max_tracked_instances;

        if self.tracked_instances.len() <= max {
            return;
        }

        // Remove low-relevance instances
        let before = self.tracked_instances.len();
        self.tracked_instances
            .retain(|inst| inst.relevance_score >= threshold);
        self.stats.instances_pruned += (before - self.tracked_instances.len()) as u64;

        // Rebuild indices
        self.rebuild_indices();
    }

    /// Rebuild internal indices after pruning
    #[cfg(test)]
    fn rebuild_indices(&mut self) {
        self.quantifier_index.clear();
        self.dedup.clear();

        for (idx, inst) in self.tracked_instances.iter().enumerate() {
            self.quantifier_index
                .entry(inst.quantifier)
                .or_default()
                .push(idx);

            let mut binding: Vec<_> = inst.substitution.iter().map(|(&k, &v)| (k, v)).collect();
            binding.sort_by_key(|(k, _)| *k);
            self.dedup.insert((inst.quantifier, binding), idx);
        }
    }

    /// Get the top-N most relevant instances for a quantifier
    #[cfg(test)]
    pub(crate) fn top_relevant_instances(
        &self,
        quantifier: TermId,
        n: usize,
    ) -> Vec<&TrackedInstance> {
        let Some(indices) = self.quantifier_index.get(&quantifier) else {
            return Vec::new();
        };

        let mut instances: Vec<&TrackedInstance> = indices
            .iter()
            .filter_map(|&idx| self.tracked_instances.get(idx))
            .collect();

        instances.sort_by(|a, b| {
            b.relevance_score
                .partial_cmp(&a.relevance_score)
                .unwrap_or(core::cmp::Ordering::Equal)
        });

        instances.truncate(n);
        instances
    }

    /// Get statistics
    #[cfg(test)]
    pub fn stats(&self) -> &CDQIStats {
        &self.stats
    }

    /// Get current generation
    #[cfg(test)]
    pub fn generation(&self) -> u32 {
        self.generation
    }

    /// Number of tracked instances
    #[cfg(test)]
    pub(crate) fn num_tracked(&self) -> usize {
        self.tracked_instances.len()
    }

    /// Clear all state
    #[cfg(test)]
    pub fn clear(&mut self) {
        self.tracked_instances.clear();
        self.quantifier_index.clear();
        self.dedup.clear();
        self.generation = 0;
    }
}

#[cfg(test)]
impl Default for ConflictDrivenInstantiator {
    fn default() -> Self {
        Self::default_config()
    }
}

#[cfg(test)]
mod tests;
