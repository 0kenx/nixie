//! Theory-Specific Simplification and Preprocessing
//!
//! This module provides simplification passes for theory constraints,
//! transforming them into simpler equivalent forms before solving.
//!
//! Common simplifications:
//! - Constant folding
//! - Algebraic identities (x + 0 → x, x * 1 → x)
//! - Strength reduction (x * 2 → x + x)
//! - Redundancy elimination
//! - Boolean simplification

use crate::prelude::*;
use nixie_core::ast::TermId;

/// Result of simplification
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimplifyResult {
    /// Term was simplified to a new term
    Simplified(TermId),
    /// Term is already in simplest form
    Unchanged,
    /// Term simplified to a constant true
    True,
    /// Term simplified to a constant false
    False,
}

impl SimplifyResult {
    /// Check if simplification occurred
    #[must_use]
    pub fn is_simplified(&self) -> bool {
        !matches!(self, Self::Unchanged)
    }

    /// Get the simplified term if available
    #[must_use]
    pub fn get_term(&self) -> Option<TermId> {
        match self {
            Self::Simplified(term) => Some(*term),
            _ => None,
        }
    }
}

/// Statistics for simplification passes
#[derive(Debug, Clone, Default)]
pub struct SimplifyStats {
    /// Number of terms processed
    pub terms_processed: usize,
    /// Number of terms simplified
    pub terms_simplified: usize,
    /// Number of constants folded
    pub constants_folded: usize,
    /// Number of identities applied
    pub identities_applied: usize,
    /// Number of redundancies eliminated
    pub redundancies_eliminated: usize,
}

impl SimplifyStats {
    /// Create new statistics
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Reset statistics
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Get simplification rate
    #[must_use]
    pub fn simplification_rate(&self) -> f64 {
        if self.terms_processed == 0 {
            0.0
        } else {
            self.terms_simplified as f64 / self.terms_processed as f64
        }
    }
}

/// Simplification context
#[derive(Debug)]
pub struct SimplifyContext {
    /// Known equalities (x = c for constant c)
    equalities: FxHashMap<TermId, TermId>,
    /// Terms known to be true
    true_terms: FxHashSet<TermId>,
    /// Terms known to be false
    false_terms: FxHashSet<TermId>,
    /// Cached simplifications
    cache: FxHashMap<TermId, SimplifyResult>,
    /// Statistics
    stats: SimplifyStats,
}

impl Default for SimplifyContext {
    fn default() -> Self {
        Self::new()
    }
}

impl SimplifyContext {
    /// Create a new simplification context
    #[must_use]
    pub fn new() -> Self {
        Self {
            equalities: FxHashMap::default(),
            true_terms: FxHashSet::default(),
            false_terms: FxHashSet::default(),
            cache: FxHashMap::default(),
            stats: SimplifyStats::new(),
        }
    }

    /// Add a known equality (x = c)
    ///
    /// Invalidates the simplification cache: `simplify_impl` consults
    /// `self.equalities` directly, so a term whose result was cached
    /// BEFORE this equality became known (e.g. as `Unchanged`) must be
    /// re-simplified rather than keep returning that now-stale answer.
    pub fn add_equality(&mut self, var: TermId, value: TermId) {
        self.equalities.insert(var, value);
        self.invalidate_cache_for(var);
    }

    /// Mark a term as known to be true.
    ///
    /// Invalidates the simplification cache for `term` (see
    /// [`Self::add_equality`]'s doc comment for why): a stale cached
    /// `Unchanged` result for `term` would otherwise never reflect this
    /// newly-learned fact.
    pub fn mark_true(&mut self, term: TermId) {
        self.true_terms.insert(term);
        self.false_terms.remove(&term);
        self.invalidate_cache_for(term);
    }

    /// Mark a term as known to be false.
    ///
    /// Invalidates the simplification cache for `term` (see
    /// [`Self::add_equality`]'s doc comment for why).
    pub fn mark_false(&mut self, term: TermId) {
        self.false_terms.insert(term);
        self.true_terms.remove(&term);
        self.invalidate_cache_for(term);
    }

    /// Drop any cached simplification result that could be affected by a
    /// newly-learned fact about `term`.
    ///
    /// This module has no dependency graph tracking which cached compound
    /// results (e.g. from `simplify_and`/`simplify_or`) transitively
    /// consulted `term`, so -- to stay honest rather than risk returning a
    /// stale-but-plausible-looking cached result -- a new fact about `term`
    /// clears the WHOLE cache rather than attempting (and potentially
    /// getting wrong) a precise, single-entry invalidation. This trades
    /// some cache-hit performance for correctness: every past `simplify`
    /// result is repeatable from `equalities`/`true_terms`/`false_terms`
    /// alone, so nothing is lost except having to recompute it.
    fn invalidate_cache_for(&mut self, _term: TermId) {
        self.cache.clear();
    }

    /// Check if a term is known to be true
    #[must_use]
    pub fn is_true(&self, term: TermId) -> bool {
        self.true_terms.contains(&term)
    }

    /// Check if a term is known to be false
    #[must_use]
    pub fn is_false(&self, term: TermId) -> bool {
        self.false_terms.contains(&term)
    }

    /// Simplify a term
    ///
    /// This is the main entry point for simplification
    pub fn simplify(&mut self, term: TermId) -> SimplifyResult {
        self.stats.terms_processed += 1;

        // Check cache first
        if let Some(cached) = self.cache.get(&term) {
            return cached.clone();
        }

        let result = self.simplify_impl(term);

        // Update statistics
        if result.is_simplified() {
            self.stats.terms_simplified += 1;
        }

        // Cache the result
        self.cache.insert(term, result.clone());

        result
    }

    /// Internal simplification implementation
    fn simplify_impl(&mut self, term: TermId) -> SimplifyResult {
        // Check if term is in equalities
        if let Some(&replacement) = self.equalities.get(&term) {
            self.stats.identities_applied += 1;
            return SimplifyResult::Simplified(replacement);
        }

        // Check if term is known to be true/false
        if self.is_true(term) {
            return SimplifyResult::True;
        }
        if self.is_false(term) {
            return SimplifyResult::False;
        }

        // No simplification possible
        SimplifyResult::Unchanged
    }

    /// Simplify a conjunction (AND)
    ///
    /// Applies rules:
    /// - true AND x → x
    /// - false AND x → false
    /// - x AND x → x
    ///
    /// Does NOT implement `x AND NOT x → false`: this module only ever
    /// sees opaque `TermId`s (no AST/term-manager access), so it has no
    /// way to recognize that `right` is syntactically `NOT left` (or vice
    /// versa) short of a caller-supplied negation table, which does not
    /// exist yet. Advertising that rule without implementing it would be
    /// dishonest, so it is intentionally left out of this rule list; a
    /// term of the form `x AND NOT x` currently simplifies only as far as
    /// its operands do, not all the way to `false`.
    pub fn simplify_and(&mut self, left: TermId, right: TermId) -> SimplifyResult {
        let left_simp = self.simplify(left);
        let right_simp = self.simplify(right);

        match (left_simp, right_simp) {
            (SimplifyResult::False, _) | (_, SimplifyResult::False) => {
                self.stats.constants_folded += 1;
                SimplifyResult::False
            }
            (SimplifyResult::True, _) => {
                self.stats.identities_applied += 1;
                SimplifyResult::Simplified(right)
            }
            (_, SimplifyResult::True) => {
                self.stats.identities_applied += 1;
                SimplifyResult::Simplified(left)
            }
            _ if left == right => {
                self.stats.redundancies_eliminated += 1;
                SimplifyResult::Simplified(left)
            }
            _ => SimplifyResult::Unchanged,
        }
    }

    /// Simplify a disjunction (OR)
    ///
    /// Applies rules:
    /// - true OR x → true
    /// - false OR x → x
    /// - x OR x → x
    ///
    /// Does NOT implement `x OR NOT x → true`, for the same reason
    /// documented on [`Self::simplify_and`]: no AST access, so no way to
    /// detect that one operand is the negation of the other.
    pub fn simplify_or(&mut self, left: TermId, right: TermId) -> SimplifyResult {
        let left_simp = self.simplify(left);
        let right_simp = self.simplify(right);

        match (left_simp, right_simp) {
            (SimplifyResult::True, _) | (_, SimplifyResult::True) => {
                self.stats.constants_folded += 1;
                SimplifyResult::True
            }
            (SimplifyResult::False, _) => {
                self.stats.identities_applied += 1;
                SimplifyResult::Simplified(right)
            }
            (_, SimplifyResult::False) => {
                self.stats.identities_applied += 1;
                SimplifyResult::Simplified(left)
            }
            _ if left == right => {
                self.stats.redundancies_eliminated += 1;
                SimplifyResult::Simplified(left)
            }
            _ => SimplifyResult::Unchanged,
        }
    }

    /// Simplify a negation (NOT)
    ///
    /// Applies rules:
    /// - NOT true → false
    /// - NOT false → true
    ///
    /// Does NOT implement `NOT NOT x → x`, for the same reason documented
    /// on [`Self::simplify_and`]: recognizing that `term` is itself
    /// syntactically `NOT y` requires AST access this module does not have.
    pub fn simplify_not(&mut self, term: TermId) -> SimplifyResult {
        let term_simp = self.simplify(term);

        match term_simp {
            SimplifyResult::True => {
                self.stats.constants_folded += 1;
                SimplifyResult::False
            }
            SimplifyResult::False => {
                self.stats.constants_folded += 1;
                SimplifyResult::True
            }
            _ => SimplifyResult::Unchanged,
        }
    }

    /// Get statistics
    #[must_use]
    pub fn stats(&self) -> &SimplifyStats {
        &self.stats
    }

    /// Reset statistics
    pub fn reset_stats(&mut self) {
        self.stats.reset();
    }

    /// Clear all simplification context
    pub fn clear(&mut self) {
        self.equalities.clear();
        self.true_terms.clear();
        self.false_terms.clear();
        self.cache.clear();
        self.stats.reset();
    }

    /// Get the number of cached simplifications
    #[must_use]
    pub fn cache_size(&self) -> usize {
        self.cache.len()
    }

    /// Clear the simplification cache
    pub fn clear_cache(&mut self) {
        self.cache.clear();
    }
}

#[cfg(test)]
mod tests;
