//! Clause allocation pool for recycling deleted clause memory.
//!
//! `ClausePool` maintains a set of freed clause slots bucketed by literal count.
//! When a new clause is requested, the pool attempts to find a recycled slot
//! of the matching size before falling back to fresh allocation. This reduces
//! allocator pressure during long CDCL searches with frequent clause deletion.

// The names this module uses come from `std`'s prelude under `std` and
// from the crate prelude without it (the glob is unused under `std`).
use crate::clause::{Clause, ClauseTier};
use crate::literal::Lit;
#[cfg(not(feature = "std"))]
use crate::prelude::*;
use smallvec::SmallVec;

/// Size bucket boundaries for the clause pool.
/// Clauses are grouped into buckets by literal count:
///   bucket 0: 2 literals (binary)
///   bucket 1: 3 literals (ternary)
///   bucket 2: 4-7 literals
///   bucket 3: 8-15 literals
///   bucket 4: 16+ literals
const NUM_BUCKETS: usize = 5;

/// Map a literal count to a bucket index.
fn bucket_for_size(num_lits: usize) -> usize {
    match num_lits {
        0..=2 => 0,
        3 => 1,
        4..=7 => 2,
        8..=15 => 3,
        _ => 4,
    }
}

/// Statistics for the clause pool.
#[derive(Debug, Clone, Default)]
pub struct ClausePoolStats {
    /// Total clauses returned to the pool
    pub total_returned: usize,
    /// Total clauses reused from the pool
    pub total_reused: usize,
    /// Total fresh allocations (pool miss)
    pub total_fresh: usize,
    /// Current number of clauses available in the pool
    pub pool_size: usize,
    /// Per-bucket counts
    pub bucket_sizes: [usize; NUM_BUCKETS],
}

impl ClausePoolStats {
    /// Reuse ratio (0.0 to 1.0); returns 0 if nothing was ever allocated.
    #[must_use]
    pub fn reuse_ratio(&self) -> f64 {
        let total = self.total_reused + self.total_fresh;
        if total == 0 {
            return 0.0;
        }
        self.total_reused as f64 / total as f64
    }
}

/// A recycling pool for clause allocations.
///
/// Deleted clauses are placed into size-based buckets. When a new clause of
/// a given size is requested, the pool pops a matching recycled clause,
/// reinitialises its fields, and returns it without a fresh heap allocation.
#[derive(Debug)]
pub struct ClausePool {
    /// Free clause objects bucketed by size
    buckets: [Vec<Clause>; NUM_BUCKETS],
    /// Maximum number of clauses to keep per bucket
    max_per_bucket: usize,
    /// Statistics
    stats: ClausePoolStats,
}

impl Default for ClausePool {
    fn default() -> Self {
        Self::new()
    }
}

impl ClausePool {
    /// Create a new clause pool with default limits.
    #[must_use]
    pub fn new() -> Self {
        Self::with_max_per_bucket(512)
    }

    /// Create a new clause pool with a specific per-bucket limit.
    #[must_use]
    pub fn with_max_per_bucket(max_per_bucket: usize) -> Self {
        Self {
            buckets: [Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            max_per_bucket,
            stats: ClausePoolStats::default(),
        }
    }

    /// Return a deleted clause to the pool for later reuse.
    ///
    /// The clause's literal storage is cleared but the underlying allocation
    /// (`SmallVec` heap buffer) is preserved so it can be refilled cheaply.
    pub fn recycle(&mut self, mut clause: Clause) {
        let bucket = bucket_for_size(clause.lits.len());

        if self.buckets[bucket].len() >= self.max_per_bucket {
            // Bucket is full; drop the clause instead of pooling it
            return;
        }

        // Clear mutable state but keep allocation
        clause.lits.clear();
        clause.learned = false;
        clause.activity = 0.0;
        clause.lbd = 0;
        clause.deleted = false;
        clause.tier = ClauseTier::Local;
        clause.usage_count = 0;

        self.buckets[bucket].push(clause);
        self.stats.total_returned += 1;
        self.stats.pool_size += 1;
        self.stats.bucket_sizes[bucket] += 1;
    }

    /// Try to obtain a recycled clause for the given literal list.
    ///
    /// If a matching-size clause is available in the pool, it is reinitialised
    /// with the provided literals and `learned` flag. Otherwise `None` is
    /// returned and the caller should allocate a fresh `Clause`.
    pub fn acquire(&mut self, lits: &[Lit], learned: bool) -> Option<Clause> {
        let bucket = bucket_for_size(lits.len());

        if let Some(mut clause) = self.buckets[bucket].pop() {
            clause.lits.extend_from_slice(lits);
            clause.learned = learned;
            clause.activity = 0.0;
            clause.lbd = 0;
            clause.deleted = false;
            clause.tier = ClauseTier::Local;
            clause.usage_count = 0;

            self.stats.total_reused += 1;
            self.stats.pool_size = self.stats.pool_size.saturating_sub(1);
            self.stats.bucket_sizes[bucket] = self.stats.bucket_sizes[bucket].saturating_sub(1);

            Some(clause)
        } else {
            self.stats.total_fresh += 1;
            None
        }
    }

    /// Build a clause (either recycled or fresh) for the given literals.
    pub fn make_clause(&mut self, lits: impl IntoIterator<Item = Lit>, learned: bool) -> Clause {
        let collected: SmallVec<[Lit; 4]> = lits.into_iter().collect();
        if let Some(clause) = self.acquire(&collected, learned) {
            clause
        } else {
            Clause::new(collected, learned)
        }
    }

    /// Get pool statistics.
    #[must_use]
    pub fn stats(&self) -> &ClausePoolStats {
        &self.stats
    }

    /// Current total number of pooled (available) clauses.
    #[must_use]
    pub fn pool_size(&self) -> usize {
        self.stats.pool_size
    }

    /// Shrink the pool to at most `max` entries across all buckets.
    pub fn shrink_to(&mut self, max: usize) {
        let mut total = self.pool_size();
        if total <= max {
            return;
        }

        // Drain from the largest buckets first
        for bucket in (0..NUM_BUCKETS).rev() {
            while total > max {
                if self.buckets[bucket].pop().is_some() {
                    total -= 1;
                    self.stats.pool_size -= 1;
                    self.stats.bucket_sizes[bucket] =
                        self.stats.bucket_sizes[bucket].saturating_sub(1);
                } else {
                    break;
                }
            }
        }
    }

    /// Clear all pooled clauses.
    pub fn clear(&mut self) {
        for bucket in &mut self.buckets {
            bucket.clear();
        }
        self.stats.pool_size = 0;
        self.stats.bucket_sizes = [0; NUM_BUCKETS];
    }
}

#[cfg(test)]
mod tests;
