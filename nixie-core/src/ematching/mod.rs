//! E-matching engine for quantifier instantiation
//!
//! This module provides a comprehensive E-matching implementation for efficient
//! quantifier instantiation in SMT solving. E-matching is the core technique used
//! to find instantiations of universally quantified formulas.
//!
//! # Architecture
//!
//! The E-matching engine consists of several key components:
//!
//! - **Pattern Compilation**: Patterns are compiled into efficient code trees
//! - **Indexing**: Term indices for fast lookup of matching candidates
//! - **Mod-time Optimization**: Tracks modifications to avoid redundant work
//! - **Relevancy Propagation**: Focuses instantiation on relevant terms
//! - **Multi-pattern Matching**: Optimized handling of multiple triggers
//!
//! # Algorithm Reference
//!
//! This implementation is based on Z3's E-matching algorithms as described in:
//! - src/sat/smt/q_ematch.cpp
//! - src/sat/smt/q_mam.cpp (Multi-pattern matching)
//! - src/sat/smt/q_model_fixer.cpp
//!
//! # Example
//!
//! ```ignore
//! use nixie_core::ematching::{EmatchEngine, EmatchConfig};
//! use nixie_core::ast::TermManager;
//!
//! let mut tm = TermManager::new();
//! let mut engine = EmatchEngine::new(EmatchConfig::default());
//!
//! // Register quantifiers and their patterns
//! // ... add quantifiers ...
//!
//! // Perform E-matching rounds
//! let instantiations = engine.match_round(&mut tm);
//! ```

pub mod heuristics;
pub mod pattern;
pub(crate) mod quantifier_inst;
pub mod relevancy;
pub mod substitution;
pub mod trigger;
pub use heuristics::{InstantiationHeuristic, InstantiationPriority};
pub use pattern::{Pattern, PatternKind, PatternVariable};
pub(crate) use quantifier_inst::EmatchEngine;
pub use quantifier_inst::{EmatchConfig, EmatchStats, InstantiationContext};
pub use relevancy::{RelevancyConfig, RelevancyStats, RelevancyTracker};
pub use substitution::{Substitution, SubstitutionBuilder};
pub(crate) use trigger::TriggerGenerator;
pub use trigger::{Trigger, TriggerConfig, TriggerQuality, TriggerSelection};

use crate::ast::{TermId, TermKind, TermManager};
use crate::error::Result;
use crate::interner::Spur;
use crate::prelude::*;
use smallvec::SmallVec;

/// Sub-terms an E-matching pattern or trigger walk descends into.
///
/// Uses the exhaustive [`crate::ast::traversal::get_children`] with one
/// deliberate exception: nested binders (`forall`, `exists`, `let`, `match`)
/// are opaque, because a nested binder may rebind an outer name so a `Var`
/// underneath it is not an occurrence of the outer quantifier's variable.
pub(super) fn non_binder_children(kind: &TermKind) -> SmallVec<[TermId; 4]> {
    match kind {
        TermKind::Forall { .. }
        | TermKind::Exists { .. }
        | TermKind::Let { .. }
        | TermKind::Match { .. } => SmallVec::new(),
        other => crate::ast::traversal::get_children(other),
    }
}

/// Children-before-parents listing of the non-binder sub-terms of `root`,
/// computed with an explicit stack. Shared sub-terms appear exactly once.
pub(super) fn non_binder_postorder(root: TermId, manager: &TermManager) -> Vec<TermId> {
    let mut order = Vec::new();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack = vec![(root, false)];

    while let Some((current, expanded)) = stack.pop() {
        if expanded {
            order.push(current);
            continue;
        }
        if !visited.insert(current) {
            continue;
        }
        stack.push((current, true));
        if let Some(t) = manager.get(current) {
            for child in non_binder_children(&t.kind) {
                if !visited.contains(&child) {
                    stack.push((child, false));
                }
            }
        }
    }

    order
}

/// Iterative DAG reachability check for whether `term` contains any free
/// variable satisfying `is_bound`, stopping at nested binders via
/// [`non_binder_children`].
pub(super) fn contains_bound_var_matching(
    term: TermId,
    manager: &TermManager,
    is_bound: impl Fn(Spur) -> bool,
) -> bool {
    let mut stack = vec![term];
    let mut visited: FxHashSet<TermId> = FxHashSet::default();

    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        let Some(t) = manager.get(current) else {
            continue;
        };
        if let TermKind::Var(name) = &t.kind {
            if is_bound(*name) {
                return true;
            }
            continue;
        }
        stack.extend(non_binder_children(&t.kind));
    }

    false
}

/// Depth of `root` measured through [`non_binder_children`], computed bottom-up
/// with a memo so shared sub-terms are evaluated once.
pub(super) fn non_binder_depth(root: TermId, manager: &TermManager) -> usize {
    let mut memo: FxHashMap<TermId, usize> = FxHashMap::default();
    for current in non_binder_postorder(root, manager) {
        let Some(t) = manager.get(current) else {
            memo.insert(current, 0);
            continue;
        };
        let child_depth = non_binder_children(&t.kind)
            .iter()
            .map(|c| memo.get(c).copied().unwrap_or(0))
            .max()
            .unwrap_or(0);
        memo.insert(current, child_depth + 1);
    }

    memo.get(&root).copied().unwrap_or(0)
}

/// Main E-matching facade providing a unified interface
#[derive(Debug)]
pub struct EmatchingEngine {
    /// Quantifier instantiation engine
    engine: EmatchEngine,
    /// Trigger generator
    trigger_gen: TriggerGenerator,
}

/// Configuration for the E-matching system
#[derive(Debug, Clone)]
pub struct EmatchingConfig {
    /// E-matching engine configuration
    pub ematch: EmatchConfig,
    /// Trigger generation configuration
    pub trigger: TriggerConfig,
    /// Maximum instantiations per round
    pub max_instances_per_round: usize,
    /// Maximum total instantiations
    pub max_total_instances: usize,
    /// Enable relevancy-based filtering
    pub use_relevancy: bool,
    /// Enable mod-time optimization
    pub use_mod_time: bool,
}

impl Default for EmatchingConfig {
    fn default() -> Self {
        Self {
            ematch: EmatchConfig::default(),
            trigger: TriggerConfig::default(),
            max_instances_per_round: 1000,
            max_total_instances: 100000,
            use_relevancy: true,
            use_mod_time: true,
        }
    }
}

impl EmatchingEngine {
    /// Create a new E-matching engine
    pub fn new(config: EmatchingConfig) -> Self {
        Self {
            engine: EmatchEngine::new(config.ematch.clone()),
            trigger_gen: TriggerGenerator::new(config.trigger.clone()),
        }
    }

    /// Register a quantified formula for E-matching
    pub fn register_quantifier(
        &mut self,
        quant_id: TermId,
        manager: &mut TermManager,
    ) -> Result<()> {
        // Generate triggers if not explicitly provided
        let triggers = self.trigger_gen.generate_triggers(quant_id, manager)?;

        // Register with the E-matching engine
        self.engine
            .register_quantifier(quant_id, triggers, manager)?;

        Ok(())
    }

    /// Perform one round of E-matching
    pub fn match_round(&mut self, manager: &mut TermManager) -> Result<Vec<TermId>> {
        self.engine.match_round(manager)
    }

    /// Number of quantifiers currently registered (see
    /// `EmatchEngine::num_quantifiers`).
    #[must_use]
    pub fn num_quantifiers(&self) -> usize {
        self.engine.num_quantifiers()
    }

    /// Suspend E-matching for one quantifier (see
    /// `EmatchEngine::suspend_quantifier`).
    pub fn suspend_quantifier(&mut self, quant_id: TermId) {
        self.engine.suspend_quantifier(quant_id);
    }

    /// Drop every quantifier registered after the `len`-th one (see
    /// `EmatchEngine::truncate_quantifiers`).  Used by an incremental solver
    /// to undo the registrations made inside a popped assertion scope.
    pub fn truncate_quantifiers(&mut self, len: usize) {
        self.engine.truncate_quantifiers(len);
    }

    /// Get statistics
    pub fn stats(&self) -> &EmatchStats {
        self.engine.stats()
    }

    /// Reset the engine state
    pub fn reset(&mut self) {
        self.engine.reset();
    }
}

#[cfg(test)]
mod tests;
