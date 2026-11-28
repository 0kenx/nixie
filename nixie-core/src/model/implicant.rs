//! Prime Implicant Extraction
//!
//! Extracts minimal satisfying assignments from models.

use super::{Model, ModelEvaluator, Value};
use crate::ast::traversal::get_children;
use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;
use std::collections::{HashMap, HashSet};

/// Configuration for implicant extraction
#[derive(Debug, Clone)]
pub struct ImplicantConfig {
    /// Maximum iterations for minimization
    pub max_iterations: u32,
    /// Try removing literals in order
    pub ordered_removal: bool,
    /// Use caching during evaluation
    pub use_cache: bool,
}

impl Default for ImplicantConfig {
    fn default() -> Self {
        Self {
            max_iterations: 1000,
            ordered_removal: true,
            use_cache: true,
        }
    }
}

/// A prime implicant: minimal set of literals that implies the formula
#[derive(Debug, Clone)]
pub struct PrimeImplicant {
    /// Literals in the implicant (term -> value)
    pub literals: HashMap<TermId, Value>,
    /// Original formula
    pub formula: TermId,
}

impl PrimeImplicant {
    /// Create a new prime implicant
    pub fn new(literals: HashMap<TermId, Value>, formula: TermId) -> Self {
        Self { literals, formula }
    }

    /// Number of literals
    pub fn len(&self) -> usize {
        self.literals.len()
    }

    /// Check if empty
    pub fn is_empty(&self) -> bool {
        self.literals.is_empty()
    }

    /// Get value of a term
    pub fn get(&self, term: TermId) -> Option<&Value> {
        self.literals.get(&term)
    }

    /// Iterate over literals
    pub fn iter(&self) -> impl Iterator<Item = (&TermId, &Value)> {
        self.literals.iter()
    }

    /// Convert to model
    pub fn to_model(&self) -> Model {
        let mut model = Model::new();
        for (&term, value) in &self.literals {
            model.assign(term, value.clone());
        }
        model
    }
}

/// Implicant extractor
#[derive(Debug)]
pub struct ImplicantExtractor {
    config: ImplicantConfig,
    /// Statistics
    stats: ImplicantStats,
}

/// Statistics for implicant extraction
#[derive(Debug, Clone, Default)]
pub struct ImplicantStats {
    /// Number of extractions performed
    pub extractions: u64,
    /// Number of literals removed during minimization
    pub literals_removed: u64,
    /// Number of literals in original models
    pub original_literals: u64,
    /// Number of literals in final implicants
    pub final_literals: u64,
}

impl ImplicantStats {
    /// Compression ratio
    pub fn compression_ratio(&self) -> f64 {
        if self.original_literals == 0 {
            0.0
        } else {
            1.0 - (self.final_literals as f64 / self.original_literals as f64)
        }
    }
}

impl ImplicantExtractor {
    /// Create a new implicant extractor
    pub fn new() -> Self {
        Self {
            config: ImplicantConfig::default(),
            stats: ImplicantStats::default(),
        }
    }

    /// Create with custom configuration
    pub fn with_config(config: ImplicantConfig) -> Self {
        Self {
            config,
            stats: ImplicantStats::default(),
        }
    }

    /// Extract a prime implicant from a model
    pub fn extract(
        &mut self,
        model: &Model,
        formula: TermId,
        manager: &TermManager,
    ) -> Option<PrimeImplicant> {
        self.stats.extractions += 1;

        // Collect relevant literals from the model
        let relevant = self.collect_relevant_literals(model, formula, manager);
        self.stats.original_literals += relevant.len() as u64;

        // Minimize the literal set
        let minimized = self.minimize(relevant, formula, manager);
        self.stats.final_literals += minimized.len() as u64;
        self.stats.literals_removed += (model.len() as u64).saturating_sub(minimized.len() as u64);

        Some(PrimeImplicant::new(minimized, formula))
    }

    /// Collect literals that are relevant to the formula
    fn collect_relevant_literals(
        &self,
        model: &Model,
        formula: TermId,
        manager: &TermManager,
    ) -> HashMap<TermId, Value> {
        let mut relevant = HashMap::new();
        let mut visited = HashSet::new();
        let mut worklist = vec![formula];

        while let Some(term) = worklist.pop() {
            if visited.contains(&term) {
                continue;
            }
            visited.insert(term);

            // Get the term from manager
            if let Some(t) = manager.get(term) {
                match &t.kind {
                    TermKind::Var(_) => {
                        if let Some(value) = model.get(term) {
                            relevant.insert(term, value.clone());
                        }
                    }
                    TermKind::Ite(cond, then_branch, else_branch) => {
                        // For ITE, only follow the taken branch
                        worklist.push(*cond);
                        if let Some(Value::Bool(true)) = model.get(*cond) {
                            worklist.push(*then_branch);
                        } else {
                            worklist.push(*else_branch);
                        }
                    }
                    _ => {
                        // Add children based on term kind
                        self.add_children_to_worklist(&t.kind, &mut worklist);
                    }
                }
            }
        }

        relevant
    }

    /// Add children of a term to the worklist.
    ///
    /// Delegates to the crate's single [`get_children`] definition, which
    /// matches every [`TermKind`] variant exhaustively. This function used to
    /// carry its own partial match with a `_ => {}` catch-all covering roughly
    /// twenty of the ~110 variants, so the relevant-term walk stopped dead at
    /// the first `Select`/`Store`/`Apply`/string/FP/quantifier/datatype node
    /// and reported an implicant that silently omitted every literal
    /// underneath it – a *wrong* (non-implying) implicant, not merely an
    /// unminimized one.
    fn add_children_to_worklist(&self, kind: &TermKind, worklist: &mut Vec<TermId>) {
        worklist.extend(get_children(kind));
    }

    /// Minimize a set of literals while preserving satisfiability
    fn minimize(
        &self,
        mut literals: HashMap<TermId, Value>,
        formula: TermId,
        manager: &TermManager,
    ) -> HashMap<TermId, Value> {
        let mut iterations = 0;
        let mut changed = true;

        while changed && iterations < self.config.max_iterations {
            changed = false;
            iterations += 1;

            // Try removing each literal
            let terms: Vec<_> = literals.keys().copied().collect();
            for term in terms {
                if let Some(value) = literals.remove(&term) {
                    // Check if formula is still satisfied without this literal
                    if !self.check_satisfied(&literals, formula, manager) {
                        // Need this literal, put it back
                        literals.insert(term, value);
                    } else {
                        // Can remove this literal
                        changed = true;
                    }
                }
            }
        }

        literals
    }

    /// Check if formula is satisfied under given literals
    fn check_satisfied(
        &self,
        literals: &HashMap<TermId, Value>,
        formula: TermId,
        manager: &TermManager,
    ) -> bool {
        let mut model = Model::new();
        for (&term, value) in literals {
            model.assign(term, value.clone());
        }

        let mut evaluator = ModelEvaluator::new(&model);
        matches!(
            evaluator.eval(formula, manager),
            super::EvalResult::Ok(Value::Bool(true))
        )
    }

    /// Get statistics
    pub fn stats(&self) -> &ImplicantStats {
        &self.stats
    }

    /// Reset statistics
    pub fn reset_stats(&mut self) {
        self.stats = ImplicantStats::default();
    }
}

impl Default for ImplicantExtractor {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
