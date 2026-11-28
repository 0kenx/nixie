//! Efficient substitution with structural sharing
//!
//! This module provides optimized term substitution for E-matching instantiations.
//! Substitutions map bound variables to ground terms, and are applied when
//! instantiating quantified formulas.
//!
//! # Design Principles
//!
//! - **Structural Sharing**: Reuse unchanged subterms to minimize allocations
//! - **Caching**: Cache substitution results to avoid redundant work
//! - **Incremental**: Support incremental substitution updates
//!
//! # Algorithm
//!
//! Based on Z3's substitution implementation in src/ast/substitution.cpp.
//! The walk itself lives in the private `apply` submodule, which replaced a
//! native recursion with an explicit heap work list; see that module's
//! documentation for why it does not delegate to
//! [`crate::ast::TermManager::substitute`].

mod apply;

use crate::ast::{TermId, TermManager};
use crate::error::Result;
use crate::interner::Spur;
use crate::prelude::*;
use core::fmt;

/// A substitution mapping variables to terms
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Substitution {
    /// Variable name to term mapping
    bindings: FxHashMap<Spur, TermId>,
}

impl Substitution {
    /// Create an empty substitution
    pub fn new() -> Self {
        Self {
            bindings: FxHashMap::default(),
        }
    }

    /// Create a substitution with initial capacity
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bindings: FxHashMap::with_capacity_and_hasher(capacity, Default::default()),
        }
    }

    /// Insert a binding
    pub fn insert(&mut self, var: Spur, term: TermId) {
        self.bindings.insert(var, term);
    }

    /// Remove a binding, returning the term it was bound to.
    ///
    /// Used by the E-matching machine to undo a binding recorded on a branch
    /// that later failed (see `quantifier_inst::matcher`).
    pub fn remove(&mut self, var: &Spur) -> Option<TermId> {
        self.bindings.remove(var)
    }

    /// Get a binding
    pub fn get(&self, var: &Spur) -> Option<TermId> {
        self.bindings.get(var).copied()
    }

    /// Check if a variable is bound
    pub fn contains(&self, var: &Spur) -> bool {
        self.bindings.contains_key(var)
    }

    /// Get the number of bindings
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Check if the substitution is empty
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Iterate over bindings
    pub fn iter(&self) -> impl Iterator<Item = (&Spur, &TermId)> {
        self.bindings.iter()
    }

    /// Clear all bindings
    pub fn clear(&mut self) {
        self.bindings.clear();
    }

    /// Apply this substitution to a term.
    ///
    /// Returns [`crate::error::NixieError::EmatchError`] if the term -- or any
    /// subterm reached while walking it -- is not present in `manager`.
    pub fn apply(&self, term: TermId, manager: &mut TermManager) -> Result<TermId> {
        apply::apply_bindings(&self.bindings, term, manager)
    }
}

impl Default for Substitution {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Display for Substitution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{")?;
        for (i, (var, term)) in self.bindings.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{:?} -> {:?}", var, term)?;
        }
        write!(f, "}}")
    }
}

/// Builder for constructing substitutions
#[derive(Debug)]
pub struct SubstitutionBuilder {
    subst: Substitution,
}

impl SubstitutionBuilder {
    /// Create a new substitution builder
    pub fn new() -> Self {
        Self {
            subst: Substitution::new(),
        }
    }

    /// Create with initial capacity
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            subst: Substitution::with_capacity(capacity),
        }
    }

    /// Add a binding
    pub fn bind(mut self, var: Spur, term: TermId) -> Self {
        self.subst.insert(var, term);
        self
    }

    /// Build the substitution
    pub fn build(self) -> Substitution {
        self.subst
    }
}

impl Default for SubstitutionBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Configuration for substitution
#[derive(Debug, Clone)]
pub struct SubstitutionConfig {
    /// Whether to enable caching of substitution results
    pub enable_cache: bool,
    /// Maximum cache size (0 = unlimited)
    pub max_cache_size: usize,
}

impl Default for SubstitutionConfig {
    fn default() -> Self {
        Self {
            enable_cache: true,
            max_cache_size: 10000,
        }
    }
}

/// Cache for substitution results
#[derive(Debug)]
pub struct SubstitutionCache {
    /// Configuration
    config: SubstitutionConfig,
    /// Cache mapping (term, subst_hash) to result
    cache: FxHashMap<(TermId, u64), TermId>,
    /// Statistics
    stats: SubstitutionStats,
}

/// Statistics about substitutions
#[derive(Debug, Clone, Default)]
pub struct SubstitutionStats {
    /// Number of substitutions applied
    pub substitutions_applied: usize,
    /// Number of cache hits
    pub cache_hits: usize,
    /// Number of cache misses
    pub cache_misses: usize,
    /// Number of terms substituted
    pub terms_substituted: usize,
}

impl SubstitutionCache {
    /// Create a new substitution cache
    pub fn new(config: SubstitutionConfig) -> Self {
        Self {
            config,
            cache: FxHashMap::default(),
            stats: SubstitutionStats::default(),
        }
    }

    /// Create with default configuration
    pub fn new_default() -> Self {
        Self::new(SubstitutionConfig::default())
    }

    /// Apply a substitution with caching
    pub fn apply(
        &mut self,
        term: TermId,
        subst: &Substitution,
        manager: &mut TermManager,
    ) -> Result<TermId> {
        self.stats.substitutions_applied += 1;

        if !self.config.enable_cache {
            return subst.apply(term, manager);
        }

        // Compute a hash of the substitution for caching
        let subst_hash = self.hash_substitution(subst);
        let key = (term, subst_hash);

        // Check cache
        if let Some(&result) = self.cache.get(&key) {
            self.stats.cache_hits += 1;
            return Ok(result);
        }

        self.stats.cache_misses += 1;

        // Apply substitution
        let result = subst.apply(term, manager)?;

        // Cache result if within limits
        if self.config.max_cache_size == 0 || self.cache.len() < self.config.max_cache_size {
            self.cache.insert(key, result);
        }

        Ok(result)
    }

    /// Hash a substitution for caching
    fn hash_substitution(&self, subst: &Substitution) -> u64 {
        use crate::prelude::DefaultHasher;
        use core::hash::{Hash, Hasher};

        let mut hasher = DefaultHasher::new();

        // Sort bindings for consistent hashing
        let mut bindings: Vec<_> = subst.iter().map(|(&k, &v)| (k.into_inner(), v)).collect();
        bindings.sort_by_key(|(k, _)| *k);

        for (k, v) in bindings {
            k.hash(&mut hasher);
            v.hash(&mut hasher);
        }

        hasher.finish()
    }

    /// Clear the cache
    pub fn clear(&mut self) {
        self.cache.clear();
        self.stats = SubstitutionStats::default();
    }

    /// Get statistics
    pub fn stats(&self) -> &SubstitutionStats {
        &self.stats
    }

    /// Get cache hit rate
    pub fn hit_rate(&self) -> f64 {
        let total = self.stats.cache_hits + self.stats.cache_misses;
        if total == 0 {
            0.0
        } else {
            self.stats.cache_hits as f64 / total as f64
        }
    }
}

#[cfg(test)]
mod tests;
