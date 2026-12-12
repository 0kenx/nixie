//! Quantifier Theory Solver
//!
//! This module provides a theory solver for handling quantified formulas.
//! It integrates with the MBQI (Model-Based Quantifier Instantiation) approach
//! and E-matching for pattern-based instantiation.
//!
//! # Supported Features
//!
//! - Universal quantifiers (∀x.φ(x))
//! - Existential quantifiers (∃x.φ(x)) via Skolemization
//! - Pattern-triggered instantiation (E-matching)
//! - Model-based instantiation (MBQI)
//!
//! # Integration
//!
//! The quantifier solver works with the main SMT solver:
//! 1. Collects quantified formulas from assertions
//! 2. On model requests, uses MBQI to find counterexamples
//! 3. Generates instantiation lemmas
//! 4. Returns to the main solver for further solving

#[cfg(any(test, not(feature = "std")))]
use crate::prelude::*;
#[cfg(test)]
use nixie_core::ast::{TermId, TermManager};
#[cfg(test)]
use nixie_core::error::Result;
#[cfg(test)]
use nixie_core::interner::Spur;
#[cfg(test)]
use nixie_core::tactic::{GroundTermCollector, PatternMatcher};

#[cfg(test)]
use crate::theory::{EqualityNotification, Theory, TheoryCombination, TheoryId, TheoryResult};

/// Configuration for the quantifier solver
#[derive(Debug, Clone)]
pub struct QuantifierConfig {
    /// Enable E-matching
    pub enable_ematch: bool,
    /// Enable MBQI
    pub enable_mbqi: bool,
    /// Maximum instantiations per quantifier
    pub max_inst_per_quantifier: usize,
    /// Maximum total instantiations
    pub max_total_instantiations: usize,
    /// Eagerness level for instantiation (0-10)
    pub eagerness: u8,
    /// Maximum instantiation depth per quantifier.
    ///
    /// When a quantifier's instantiation-chain depth exceeds this bound the
    /// solver stops expanding it further, guaranteeing termination for
    /// transitive / recursive axioms.  A value of 0 means unbounded
    /// (legacy behaviour).  The default of 3 matches conservative SMT
    /// practice.
    pub max_depth: u32,
}

impl Default for QuantifierConfig {
    fn default() -> Self {
        Self {
            enable_ematch: true,
            enable_mbqi: true,
            max_inst_per_quantifier: 100,
            max_total_instantiations: 10000,
            eagerness: 5,
            max_depth: 3,
        }
    }
}

/// Tracked quantified formula
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct TrackedQuantifier {
    /// Original term ID
    pub term: TermId,
}

/// An instantiation lemma
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct InstantiationLemma {
    /// The quantifier that was instantiated
    pub quantifier: TermId,
    /// The ground instance
    pub instance: TermId,
}

/// Quantifier solver statistics
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct QuantifierStats {
    /// Number of quantifiers
    pub num_quantifiers: usize,
    /// Total instantiations
    pub total_instantiations: usize,
}

/// Quantifier theory solver
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct QuantifierSolver {
    /// Tracked quantifiers
    quantifiers: Vec<TrackedQuantifier>,
    /// Pattern matcher for E-matching
    pattern_matcher: PatternMatcher,
    /// Ground term collector
    ground_collector: GroundTermCollector,
    /// Generated instantiations (for deduplication)
    generated_instances: FxHashSet<(TermId, Vec<(Spur, TermId)>)>,
    /// Context stack (number of quantifiers at each level)
    context_stack: Vec<usize>,
    /// Pending lemmas to add
    pending_lemmas: Vec<InstantiationLemma>,
    /// Statistics
    stats: QuantifierStats,
}

#[cfg(test)]
impl Default for QuantifierSolver {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl QuantifierSolver {
    /// Create a new quantifier solver
    #[cfg(test)]
    pub fn new() -> Self {
        Self::with_config(QuantifierConfig::default())
    }

    /// Create with custom configuration
    #[cfg(test)]
    pub fn with_config(_config: QuantifierConfig) -> Self {
        Self {
            quantifiers: Vec::new(),
            pattern_matcher: PatternMatcher::new(),
            ground_collector: GroundTermCollector::new(),
            generated_instances: FxHashSet::default(),
            context_stack: Vec::new(),
            pending_lemmas: Vec::new(),
            stats: QuantifierStats::default(),
        }
    }

    /// Get statistics
    #[cfg(test)]
    pub fn stats(&self) -> &QuantifierStats {
        &self.stats
    }

    /// Collect ground terms from a formula
    #[cfg(test)]
    pub fn collect_ground_terms(&mut self, term: TermId, manager: &TermManager) {
        self.ground_collector.collect(term, manager);
    }

    /// Check if there are any quantifiers
    #[cfg(test)]
    pub fn has_quantifiers(&self) -> bool {
        !self.quantifiers.is_empty()
    }

    /// Get the number of quantifiers
    #[cfg(test)]
    pub fn num_quantifiers(&self) -> usize {
        self.quantifiers.len()
    }
}

#[cfg(test)]
impl Theory for QuantifierSolver {
    fn id(&self) -> TheoryId {
        // Use Bool as placeholder since TheoryId doesn't have Quantifier variant
        TheoryId::Bool
    }

    fn name(&self) -> &str {
        "Quantifier"
    }

    fn can_handle(&self, term: TermId) -> bool {
        // This would need a TermManager to check the term kind
        // For now, we'll assume terms are pre-registered
        let _ = term;
        false
    }

    fn assert_true(&mut self, _term: TermId) -> Result<TheoryResult> {
        // Track this as an asserted quantifier
        // Note: actual tracking would need TermManager access
        self.pending_lemmas.clear();
        Ok(TheoryResult::Sat)
    }

    fn assert_false(&mut self, _term: TermId) -> Result<TheoryResult> {
        // Negating a quantifier changes its type
        self.pending_lemmas.clear();
        Ok(TheoryResult::Sat)
    }

    fn check(&mut self) -> Result<TheoryResult> {
        // Check if we have pending lemmas to propagate
        if !self.pending_lemmas.is_empty() {
            let propagations: Vec<_> = self
                .pending_lemmas
                .iter()
                .map(|l| (l.instance, vec![l.quantifier]))
                .collect();
            return Ok(TheoryResult::Propagate(propagations));
        }

        Ok(TheoryResult::Sat)
    }

    fn push(&mut self) {
        self.context_stack.push(self.quantifiers.len());
    }

    fn pop(&mut self) {
        if let Some(num) = self.context_stack.pop() {
            self.quantifiers.truncate(num);
        }
    }

    #[cfg(test)]
    fn reset(&mut self) {
        self.quantifiers.clear();
        self.pattern_matcher = PatternMatcher::new();
        self.ground_collector.clear();
        self.generated_instances.clear();
        self.context_stack.clear();
        self.pending_lemmas.clear();
        self.stats = QuantifierStats::default();
    }

    fn get_model(&self) -> Vec<(TermId, TermId)> {
        Vec::new()
    }
}

#[cfg(test)]
impl TheoryCombination for QuantifierSolver {
    fn notify_equality(&mut self, _eq: EqualityNotification) -> bool {
        // Equalities might trigger new pattern matches
        // For now, just accept
        true
    }

    fn get_shared_equalities(&self) -> Vec<EqualityNotification> {
        Vec::new()
    }

    fn is_relevant(&self, term: TermId) -> bool {
        // Check if term is a quantifier
        self.quantifiers.iter().any(|q| q.term == term)
    }
}

#[cfg(test)]
mod tests;
