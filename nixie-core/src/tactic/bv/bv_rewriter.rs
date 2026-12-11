//! Bit-Vector Rewriting Tactic.
//!
//! Applies algebraic and structural rewrites to simplify bit-vector formulas.
//! Essential preprocessing for efficient solving.
//!
//! ## Rewrites
//!
//! - **Algebraic**: x + 0 = x, x * 1 = x, x & x = x
//! - **Structural**: Flatten nested operations, normalize constants
//! - **Bit-tricks**: Use XOR/AND identities for simplification
//!
//! ## References
//!
//! - "Effective Bit-Width Analysis" (Brummayer & Biere, 2009)
//! - Z3's `tactic/bv/bv_rewriter.cpp`

#[cfg(test)]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;
#[cfg(test)]
use crate::{TermId, TermKind, TermManager};
#[cfg(test)]
use num_bigint::BigInt;
#[cfg(test)]
use num_traits::Zero;
/// Bit-vector width.
pub type BvWidth = u32;

/// Configuration for BV rewriter.
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct BvRewriterConfig {
    /// Enable algebraic rewrites.
    pub enable_algebraic: bool,
    /// Enable structural rewrites.
    pub enable_structural: bool,
    /// Enable bit-trick rewrites.
    pub enable_bit_tricks: bool,
}

#[cfg(test)]
impl Default for BvRewriterConfig {
    fn default() -> Self {
        Self {
            enable_algebraic: true,
            enable_structural: true,
            enable_bit_tricks: true,
        }
    }
}

/// Statistics for BV rewriter.
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct BvRewriterStats {
    /// Algebraic rewrites applied.
    pub algebraic_rewrites: u64,
    /// Structural rewrites applied.
    pub structural_rewrites: u64,
    /// Bit-trick rewrites applied.
    pub bit_trick_rewrites: u64,
    /// Terms rewritten.
    pub terms_rewritten: u64,
    /// Terms unchanged.
    pub terms_unchanged: u64,
}

/// BV rewriting tactic.
#[cfg(test)]
pub(crate) struct BvRewriterTactic {
    /// Term manager.
    manager: TermManager,
    /// Rewrite cache.
    cache: FxHashMap<TermId, TermId>,
    /// Configuration.
    config: BvRewriterConfig,
    /// Statistics.
    stats: BvRewriterStats,
}

#[cfg(test)]
impl BvRewriterTactic {
    /// Create a new BV rewriter tactic.
    #[cfg(test)]
    pub fn new(manager: TermManager, config: BvRewriterConfig) -> Self {
        Self {
            manager,
            cache: FxHashMap::default(),
            config,
            stats: BvRewriterStats::default(),
        }
    }

    /// Create with default configuration.
    #[cfg(test)]
    pub fn default_config(manager: TermManager) -> Self {
        Self::new(manager, BvRewriterConfig::default())
    }

    /// Rewrite a term.
    #[cfg(test)]
    pub fn rewrite(&mut self, term: TermId) -> TermId {
        // Check cache
        if let Some(&cached) = self.cache.get(&term) {
            return cached;
        }

        let result = self.rewrite_uncached(term);

        // Update cache
        self.cache.insert(term, result);

        if result != term {
            self.stats.terms_rewritten += 1;
        } else {
            self.stats.terms_unchanged += 1;
        }

        result
    }

    /// Rewrite without caching.
    #[cfg(test)]
    fn rewrite_uncached(&mut self, term: TermId) -> TermId {
        let term_data = match self.manager.get(term) {
            Some(t) => t.clone(),
            None => return term,
        };

        match &term_data.kind {
            TermKind::BvAdd(arg1, arg2) => self.rewrite_bv_add(*arg1, *arg2),
            TermKind::BvMul(arg1, arg2) => self.rewrite_bv_mul(*arg1, *arg2),
            TermKind::BvAnd(arg1, arg2) => self.rewrite_bv_and(*arg1, *arg2),
            TermKind::BvOr(arg1, arg2) => self.rewrite_bv_or(*arg1, *arg2),
            TermKind::BvXor(arg1, arg2) => self.rewrite_bv_xor(*arg1, *arg2),
            TermKind::BvNot(arg) => self.rewrite_bv_not(*arg),
            TermKind::BvSub(arg1, arg2) => self.rewrite_bv_sub(*arg1, *arg2),
            _ => term, // Other operators unchanged
        }
    }

    /// Rewrite BV addition: x + 0 = x, 0 + x = x
    #[cfg(test)]
    fn rewrite_bv_add(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        if !self.config.enable_algebraic {
            return self.reconstruct_bv_add(arg1, arg2);
        }

        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x + 0 = x
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // 0 + x = x
        if self.is_bv_zero(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        self.reconstruct_bv_add(rewritten_arg1, rewritten_arg2)
    }

    /// Rewrite BV multiplication: x * 1 = x, x * 0 = 0
    #[cfg(test)]
    fn rewrite_bv_mul(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        if !self.config.enable_algebraic {
            return self.reconstruct_bv_mul(arg1, arg2);
        }

        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x * 0 = 0
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        // 0 * x = 0
        if self.is_bv_zero(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // x * 1 = x
        if self.is_bv_one(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // 1 * x = x
        if self.is_bv_one(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        self.reconstruct_bv_mul(rewritten_arg1, rewritten_arg2)
    }

    /// Rewrite BV AND: x & x = x, x & 0 = 0, x & ~0 = x
    #[cfg(test)]
    fn rewrite_bv_and(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        if !self.config.enable_algebraic {
            return self.reconstruct_bv_and(arg1, arg2);
        }

        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x & 0 = 0
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        // 0 & x = 0
        if self.is_bv_zero(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // x & ~0 = x
        if self.is_bv_all_ones(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // ~0 & x = x
        if self.is_bv_all_ones(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        // x & x = x
        if rewritten_arg1 == rewritten_arg2 {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        self.reconstruct_bv_and(rewritten_arg1, rewritten_arg2)
    }

    /// Rewrite BV OR: x | x = x, x | 0 = x, x | ~0 = ~0
    #[cfg(test)]
    fn rewrite_bv_or(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        if !self.config.enable_algebraic {
            return self.reconstruct_bv_or(arg1, arg2);
        }

        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x | ~0 = ~0
        if self.is_bv_all_ones(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        // ~0 | x = ~0
        if self.is_bv_all_ones(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // x | 0 = x
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        // 0 | x = x
        if self.is_bv_zero(rewritten_arg1) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg2;
        }

        // x | x = x
        if rewritten_arg1 == rewritten_arg2 {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        self.reconstruct_bv_or(rewritten_arg1, rewritten_arg2)
    }

    /// Rewrite BV XOR: x ^ x = 0, x ^ 0 = x
    #[cfg(test)]
    fn rewrite_bv_xor(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        if !self.config.enable_bit_tricks {
            return self.reconstruct_bv_xor(arg1, arg2);
        }

        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x ^ 0 = x
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.bit_trick_rewrites += 1;
            return rewritten_arg1;
        }

        // 0 ^ x = x
        if self.is_bv_zero(rewritten_arg1) {
            self.stats.bit_trick_rewrites += 1;
            return rewritten_arg2;
        }

        // x ^ x = 0
        if rewritten_arg1 == rewritten_arg2 {
            self.stats.bit_trick_rewrites += 1;
            return self.make_bv_zero(self.get_bv_width(rewritten_arg1));
        }

        self.reconstruct_bv_xor(rewritten_arg1, rewritten_arg2)
    }

    /// Rewrite BV NOT: ~~x = x
    #[cfg(test)]
    fn rewrite_bv_not(&mut self, arg: TermId) -> TermId {
        let rewritten_arg = self.rewrite(arg);

        // Check for double negation
        if let Some(term) = self.manager.get(rewritten_arg)
            && let TermKind::BvNot(inner) = term.kind
        {
            self.stats.structural_rewrites += 1;
            return inner;
        }

        self.reconstruct_bv_not(rewritten_arg)
    }

    /// Rewrite BV SUB: x - 0 = x
    #[cfg(test)]
    fn rewrite_bv_sub(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        let rewritten_arg1 = self.rewrite(arg1);
        let rewritten_arg2 = self.rewrite(arg2);

        // x - 0 = x
        if self.is_bv_zero(rewritten_arg2) {
            self.stats.algebraic_rewrites += 1;
            return rewritten_arg1;
        }

        self.reconstruct_bv_sub(rewritten_arg1, rewritten_arg2)
    }

    // Helper methods

    /// Mask consisting of `width` set bits (i.e. `2^width - 1`), used to
    /// recognize/construct the all-ones bit-vector constant.
    #[cfg(test)]
    fn all_ones_mask(width: BvWidth) -> BigInt {
        if width == 0 {
            BigInt::zero()
        } else {
            (BigInt::from(1) << width) - BigInt::from(1)
        }
    }

    #[cfg(test)]
    fn is_bv_zero(&self, term: TermId) -> bool {
        matches!(
            self.manager.get(term).map(|t| &t.kind),
            Some(TermKind::BitVecConst { value, .. }) if value.is_zero()
        )
    }

    #[cfg(test)]
    fn is_bv_one(&self, term: TermId) -> bool {
        matches!(
            self.manager.get(term).map(|t| &t.kind),
            Some(TermKind::BitVecConst { value, .. }) if *value == BigInt::from(1)
        )
    }

    #[cfg(test)]
    fn is_bv_all_ones(&self, term: TermId) -> bool {
        matches!(
            self.manager.get(term).map(|t| &t.kind),
            Some(TermKind::BitVecConst { value, width }) if *value == Self::all_ones_mask(*width)
        )
    }

    #[cfg(test)]
    fn make_bv_zero(&mut self, width: BvWidth) -> TermId {
        self.manager.mk_bitvec(0u64, width)
    }

    /// Get the bit-vector width of `term` from its sort. Falls back to 32
    /// only for malformed/dangling term ids, which cannot occur for terms
    /// reached through well-typed `BvXor`/etc. arguments.
    #[cfg(test)]
    fn get_bv_width(&self, term: TermId) -> BvWidth {
        self.manager
            .get(term)
            .and_then(|t| self.manager.sorts.get(t.sort))
            .and_then(|s| s.bitvec_width())
            .unwrap_or(32)
    }

    #[cfg(test)]
    fn reconstruct_bv_add(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_add(arg1, arg2)
    }

    #[cfg(test)]
    fn reconstruct_bv_mul(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_mul(arg1, arg2)
    }

    #[cfg(test)]
    fn reconstruct_bv_and(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_and(arg1, arg2)
    }

    #[cfg(test)]
    fn reconstruct_bv_or(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_or(arg1, arg2)
    }

    #[cfg(test)]
    fn reconstruct_bv_xor(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_xor(arg1, arg2)
    }

    #[cfg(test)]
    fn reconstruct_bv_not(&mut self, arg: TermId) -> TermId {
        self.manager.mk_bv_not(arg)
    }

    #[cfg(test)]
    fn reconstruct_bv_sub(&mut self, arg1: TermId, arg2: TermId) -> TermId {
        self.manager.mk_bv_sub(arg1, arg2)
    }

    /// Clear rewrite cache.
    #[cfg(test)]
    pub fn clear_cache(&mut self) {
        self.cache.clear();
    }

    /// Get statistics.
    #[cfg(test)]
    pub fn stats(&self) -> &BvRewriterStats {
        &self.stats
    }

    /// Reset statistics.
    #[cfg(test)]
    pub fn reset_stats(&mut self) {
        self.stats = BvRewriterStats::default();
    }
}

#[cfg(test)]
mod tests;
