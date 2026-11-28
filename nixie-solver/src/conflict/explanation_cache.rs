//! Explanation Cache for Conflict Analysis.
//!
//! Caches theory explanations to avoid redundant computation during
//! conflict analysis and proof generation.
//!
//! ## Features
//!
//! - **LRU eviction**: Maintains cache size with least-recently-used policy
//! - **Explanation reuse**: Avoids recomputing identical explanations
//! - **Proof sharing**: Shares proof terms across multiple conflicts
//!
//! ## References
//!
//! - Z3's `smt/smt_theory.cpp` explanation caching

use crate::prelude::*;
use nixie_sat::Lit;

/// Cache key (theory conflict identifier).
pub type CacheKey = u64;

/// Explanation for a theory conflict.
#[derive(Debug, Clone)]
pub struct Explanation {
    /// Literals in the explanation.
    pub literals: Vec<Lit>,
    /// Proof term (optional).
    pub proof: Option<String>,
    /// Timestamp (for LRU).
    timestamp: u64,
}

/// Configuration for explanation cache.
#[derive(Debug, Clone)]
pub struct CacheConfig {
    /// Maximum cache entries.
    pub max_entries: usize,
    /// Enable proof caching.
    pub cache_proofs: bool,
    /// Enable LRU eviction.
    pub use_lru: bool,
}

impl Default for CacheConfig {
    fn default() -> Self {
        Self {
            max_entries: 10_000,
            cache_proofs: true,
            use_lru: true,
        }
    }
}

/// Statistics for explanation cache.
#[derive(Debug, Clone, Default)]
pub struct CacheStats {
    /// Cache hits.
    pub hits: u64,
    /// Cache misses.
    pub misses: u64,
    /// Cache evictions.
    pub evictions: u64,
    /// Total explanations cached.
    pub cached: u64,
}

impl CacheStats {
    /// Get hit rate (0.0 - 1.0).
    pub fn hit_rate(&self) -> f64 {
        let total = self.hits + self.misses;
        if total == 0 {
            0.0
        } else {
            self.hits as f64 / total as f64
        }
    }
}

/// Explanation cache with LRU eviction.
#[derive(Debug)]
pub struct ExplanationCache {
    /// Cache map.
    cache: FxHashMap<CacheKey, Explanation>,
    /// LRU queue (most recent at back).
    lru_queue: VecDeque<CacheKey>,
    /// Current timestamp.
    timestamp: u64,
    /// Configuration.
    config: CacheConfig,
    /// Statistics.
    stats: CacheStats,
}

impl ExplanationCache {
    /// Create a new explanation cache.
    pub fn new(config: CacheConfig) -> Self {
        Self {
            cache: FxHashMap::default(),
            lru_queue: VecDeque::new(),
            timestamp: 0,
            config,
            stats: CacheStats::default(),
        }
    }

    /// Create with default configuration.
    pub fn default_config() -> Self {
        Self::new(CacheConfig::default())
    }

    /// Insert an explanation into the cache.
    pub fn insert(&mut self, key: CacheKey, literals: Vec<Lit>, proof: Option<String>) {
        // Check if we need to evict
        if self.cache.len() >= self.config.max_entries && !self.cache.contains_key(&key) {
            self.evict_lru();
        }

        let explanation = Explanation {
            literals,
            proof: if self.config.cache_proofs {
                proof
            } else {
                None
            },
            timestamp: self.timestamp,
        };

        self.cache.insert(key, explanation);
        if self.config.use_lru {
            self.lru_queue.push_back(key);
        }
        self.stats.cached += 1;
        self.timestamp += 1;
    }

    /// Get an explanation from the cache.
    pub fn get(&mut self, key: CacheKey) -> Option<&Explanation> {
        if let Some(explanation) = self.cache.get_mut(&key) {
            // Update timestamp for LRU
            explanation.timestamp = self.timestamp;
            self.timestamp += 1;
            self.stats.hits += 1;

            // Move to back of LRU queue
            if self.config.use_lru {
                self.lru_queue.retain(|&k| k != key);
                self.lru_queue.push_back(key);
            }

            Some(explanation)
        } else {
            self.stats.misses += 1;
            None
        }
    }

    /// Evict the least-recently-used entry.
    fn evict_lru(&mut self) {
        if let Some(key) = self.lru_queue.pop_front() {
            self.cache.remove(&key);
            self.stats.evictions += 1;
        }
    }

    /// Clear the cache.
    pub fn clear(&mut self) {
        self.cache.clear();
        self.lru_queue.clear();
        self.timestamp = 0;
    }

    /// Get cache size.
    pub fn len(&self) -> usize {
        self.cache.len()
    }

    /// Check if cache is empty.
    pub fn is_empty(&self) -> bool {
        self.cache.is_empty()
    }

    /// Get statistics.
    pub fn stats(&self) -> &CacheStats {
        &self.stats
    }

    /// Reset statistics.
    pub fn reset_stats(&mut self) {
        self.stats = CacheStats::default();
    }
}

impl Default for ExplanationCache {
    fn default() -> Self {
        Self::default_config()
    }
}

#[cfg(test)]
mod tests;
