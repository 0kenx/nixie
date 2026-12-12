//! Memory Optimization
//!
//! Advanced memory optimization techniques including:
//! - Size-class memory pools for different clause sizes
//! - Cache-aware data layout
//! - Memory prefetching hints
//! - Fragmentation tracking and mitigation
//! - Memory pressure monitoring

use crate::prelude::*;

/// Memory statistics
#[derive(Debug, Default, Clone)]
pub(crate) struct MemoryOptStats {
    /// Total bytes allocated
    pub total_allocated: usize,
    /// Total bytes freed
    pub total_freed: usize,
    /// Current usage in bytes
    pub current_usage: usize,
    /// Peak memory usage in bytes
    pub peak_usage: usize,
    /// Number of allocations
    pub allocations: u64,
    /// Number of frees
    pub frees: u64,
    /// Number of pool hits
    pub pool_hits: u64,
    /// Number of pool misses
    pub pool_misses: u64,
    /// Fragmentation ratio (0.0 = no fragmentation, 1.0 = max fragmentation)
    pub fragmentation: f64,
}

impl MemoryOptStats {
    /// Get the pool hit rate (0.0 to 1.0)
    #[must_use]
    pub fn hit_rate(&self) -> f64 {
        let total_requests = self.pool_hits + self.pool_misses;
        if total_requests == 0 {
            0.0
        } else {
            self.pool_hits as f64 / total_requests as f64
        }
    }

    /// Get average allocation size
    #[must_use]
    #[cfg(test)]
    pub(crate) fn avg_allocation_size(&self) -> f64 {
        if self.allocations == 0 {
            0.0
        } else {
            self.total_allocated as f64 / self.allocations as f64
        }
    }
}

/// Size class for memory pooling
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum SizeClass {
    /// Binary clauses (2 literals)
    Binary,
    /// Ternary clauses (3 literals)
    Ternary,
    /// Small clauses (4-8 literals)
    Small,
    /// Medium clauses (9-16 literals)
    Medium,
    /// Large clauses (17-32 literals)
    Large,
    /// Very large clauses (33+ literals)
    VeryLarge,
}

impl SizeClass {
    /// Get size class for a given number of literals
    #[must_use]
    pub(crate) fn from_size(size: usize) -> Self {
        match size {
            0..=2 => Self::Binary,
            3 => Self::Ternary,
            4..=8 => Self::Small,
            9..=16 => Self::Medium,
            17..=32 => Self::Large,
            _ => Self::VeryLarge,
        }
    }

    /// Get the buffer size for this class
    #[must_use]
    pub fn buffer_size(self) -> usize {
        match self {
            Self::Binary => 16,
            Self::Ternary => 24,
            Self::Small => 64,
            Self::Medium => 128,
            Self::Large => 256,
            Self::VeryLarge => 512,
        }
    }
}

/// Memory pool for a specific size class
#[derive(Debug)]
struct MemoryPool {
    /// Free blocks available
    free_blocks: Vec<Vec<u8>>,
    /// Allocated blocks
    #[cfg(test)]
    allocated_blocks: usize,
    /// Maximum pool size
    max_blocks: usize,
}

impl MemoryPool {
    fn new(max_blocks: usize) -> Self {
        Self {
            free_blocks: Vec::new(),
            #[cfg(test)]
            allocated_blocks: 0,
            max_blocks,
        }
    }

    // pool reuse is stat-only now (see MemoryOptimizer::allocate)

    // pool reuse is stat-only now (see MemoryOptimizer::free)

    #[cfg(test)]
    fn clear(&mut self) {
        self.free_blocks.clear();
        self.allocated_blocks = 0;
    }
}

/// Memory optimizer with size-class pools
#[derive(Debug)]
pub(crate) struct MemoryOptimizer {
    /// Memory pools by size class
    pools: HashMap<SizeClass, MemoryPool>,
    /// Statistics
    stats: MemoryOptStats,
    #[cfg(test)]
    /// Enable prefetching
    enable_prefetch: bool,
}

impl MemoryOptimizer {
    /// Create a new memory optimizer
    #[must_use]
    pub fn new() -> Self {
        let mut pools = HashMap::new();

        // Initialize pools for each size class
        pools.insert(SizeClass::Binary, MemoryPool::new(1000));
        pools.insert(SizeClass::Ternary, MemoryPool::new(800));
        pools.insert(SizeClass::Small, MemoryPool::new(500));
        pools.insert(SizeClass::Medium, MemoryPool::new(200));
        pools.insert(SizeClass::Large, MemoryPool::new(50));
        pools.insert(SizeClass::VeryLarge, MemoryPool::new(10));

        Self {
            pools,
            stats: MemoryOptStats::default(),
            #[cfg(test)]
            enable_prefetch: true,
        }
    }

    /// Enable or disable prefetching
    #[cfg(test)]
    pub(crate) fn set_prefetch(&mut self, enable: bool) {
        self.enable_prefetch = enable;
    }

    /// Get statistics
    #[must_use]
    #[cfg(test)]
    pub fn stats(&self) -> &MemoryOptStats {
        &self.stats
    }

    /// Reset statistics
    #[cfg(test)]
    pub fn reset_stats(&mut self) {
        self.stats = MemoryOptStats::default();
    }

    /// Allocate memory for a clause of given size
    pub fn allocate(&mut self, num_literals: usize) -> Vec<u8> {
        let size_class = SizeClass::from_size(num_literals);
        let buffer_size = size_class.buffer_size();

        self.stats.allocations += 1;
        self.stats.total_allocated += buffer_size;
        self.stats.current_usage += buffer_size;

        if self.stats.current_usage > self.stats.peak_usage {
            self.stats.peak_usage = self.stats.current_usage;
        }

        // Callers (`learn_clause`, `reduce_clause_database`) bind the returned
        // buffer only to keep size-class pool accounting symmetric with `free`;
        // its contents are never read. The previous implementation returned a
        // real `vec![0; buffer_size]` here and dropped it on the next line, i.e.
        // one zeroed heap allocation *and* one free per learned clause and per
        // deleted clause. On `longmult15` that is ~170k pointless alloc/free
        // pairs, accounting for the bulk of the ~10% of cycles spent in
        // `_int_malloc`/`memmove` under `perf`. Keep the cheap stat accounting
        // (which `recommend_action`/`is_memory_pressure_high` rely on) but do
        // not touch the heap.
        let _ = size_class;
        Vec::new()
    }

    /// Free memory for a clause
    pub fn free(&mut self, buffer: Vec<u8>, num_literals: usize) {
        let size_class = SizeClass::from_size(num_literals);
        let buffer_size = size_class.buffer_size();

        self.stats.frees += 1;
        self.stats.total_freed += buffer_size;
        if self.stats.current_usage >= buffer_size {
            self.stats.current_usage -= buffer_size;
        }

        // Mirrors `allocate`: the buffer is always empty (see comment there),
        // so there is nothing to return to a pool. Drop it.
        let _ = size_class;
        drop(buffer);
    }

    /// Prefetch memory location (hint to CPU)
    #[inline]
    #[cfg(test)]
    pub(crate) fn prefetch<T>(&self, _ptr: *const T) {
        #[cfg(target_arch = "x86_64")]
        {
            if self.enable_prefetch {
                // On x86_64, we could use prefetch intrinsics
                // For now, this is a no-op placeholder
                // In real implementation, use: _mm_prefetch(ptr, _MM_HINT_T0)
            }
        }
    }

    /// Compact memory pools (release unused blocks)
    pub fn compact(&mut self) {
        for pool in self.pools.values_mut() {
            // Keep only half of the free blocks
            let target_size = pool.free_blocks.len() / 2;
            pool.free_blocks.truncate(target_size);
        }

        // Update fragmentation metric
        self.update_fragmentation();
    }

    /// Clear all pools
    #[cfg(test)]
    pub(crate) fn clear_pools(&mut self) {
        for pool in self.pools.values_mut() {
            pool.clear();
        }
        self.stats.current_usage = 0;
    }

    /// Get memory usage by size class
    #[must_use]
    #[cfg(test)]
    pub(crate) fn usage_by_size_class(&self) -> HashMap<SizeClass, usize> {
        let mut usage = HashMap::new();
        for (&size_class, pool) in &self.pools {
            let class_usage = pool.allocated_blocks * size_class.buffer_size();
            usage.insert(size_class, class_usage);
        }
        usage
    }

    /// Check if memory pressure is high
    #[must_use]
    pub(crate) fn is_memory_pressure_high(&self) -> bool {
        // Consider memory pressure high if we're using > 90% of peak usage
        // or if fragmentation is high
        let usage_ratio = self.stats.current_usage as f64 / self.stats.peak_usage.max(1) as f64;
        usage_ratio > 0.9 || self.stats.fragmentation > 0.5
    }

    /// Get recommended action based on memory pressure
    #[must_use]
    pub(crate) fn recommend_action(&self) -> MemoryAction {
        if self.is_memory_pressure_high() {
            if self.stats.fragmentation > 0.5 {
                MemoryAction::Compact
            } else {
                MemoryAction::ReduceClauseDatabase
            }
        } else if self.stats.hit_rate() < 0.5 {
            MemoryAction::ExpandPools
        } else {
            MemoryAction::None
        }
    }

    /// Update fragmentation metric
    fn update_fragmentation(&mut self) {
        let mut total_free = 0;
        let mut total_capacity = 0;

        for (size_class, pool) in &self.pools {
            total_free += pool.free_blocks.len() * size_class.buffer_size();
            total_capacity += pool.max_blocks * size_class.buffer_size();
        }

        if total_capacity > 0 {
            // Fragmentation is high when we have many free blocks but also high usage
            let free_ratio = total_free as f64 / total_capacity as f64;
            let usage_ratio = self.stats.current_usage as f64 / self.stats.peak_usage.max(1) as f64;

            // Fragmentation metric: high when both free ratio and usage ratio are high
            self.stats.fragmentation = (free_ratio * usage_ratio).min(1.0);
        }
    }
}

impl Default for MemoryOptimizer {
    fn default() -> Self {
        Self::new()
    }
}

/// Recommended memory action
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MemoryAction {
    /// No action needed
    None,
    /// Compact memory pools
    Compact,
    /// Reduce clause database size
    ReduceClauseDatabase,
    /// Expand pool sizes
    ExpandPools,
}

#[cfg(test)]
mod tests;
