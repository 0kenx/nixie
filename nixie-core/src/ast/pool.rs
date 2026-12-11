//! Memory pool for efficient term allocation
//!
//! This module provides a chunked memory pool that allocates terms in blocks
//! for better cache locality and reduced allocation overhead.

#[cfg(test)]
use super::term::Term;
#[cfg(test)]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;

/// Size of each chunk in the pool (in number of terms)
#[cfg(test)]
const CHUNK_SIZE: usize = 4096;

/// A single chunk of pre-allocated terms
#[cfg(test)]
struct Chunk {
    /// The actual storage for terms
    terms: Vec<Term>,
    /// Number of terms currently used in this chunk
    used: usize,
}

#[cfg(test)]
impl Chunk {
    /// Create a new chunk with the specified capacity
    #[cfg(test)]
    fn new(capacity: usize) -> Self {
        Self {
            terms: Vec::with_capacity(capacity),
            used: 0,
        }
    }

    /// Create a chunk with the specified capacity holding `term` in its first
    /// slot: what `try_alloc` makes of a fresh chunk, with no full case to
    /// handle because the chunk is new
    #[cfg(test)]
    fn with_first(capacity: usize, term: Term) -> Self {
        let mut terms = Vec::with_capacity(capacity);
        terms.push(term);
        Self { terms, used: 1 }
    }

    /// Try to allocate a term in this chunk
    /// Returns the index if successful, None if chunk is full
    #[cfg(test)]
    fn try_alloc(&mut self, term: Term) -> Option<usize> {
        if self.used < self.terms.capacity() {
            let idx = self.used;
            if self.terms.len() <= idx {
                self.terms.push(term);
            } else {
                self.terms[idx] = term;
            }
            self.used += 1;
            Some(idx)
        } else {
            None
        }
    }

    /// Get a term by index within this chunk
    #[cfg(test)]
    fn get(&self, idx: usize) -> Option<&Term> {
        self.terms.get(idx)
    }

    /// Get the number of used slots
    #[cfg(test)]
    fn len(&self) -> usize {
        self.used
    }

    /// Get memory usage statistics for this chunk
    #[cfg(test)]
    fn memory_usage(&self) -> MemoryStats {
        MemoryStats {
            allocated_bytes: self.terms.capacity() * core::mem::size_of::<Term>(),
            used_bytes: self.used * core::mem::size_of::<Term>(),
            num_terms: self.used,
        }
    }
}

/// Memory usage statistics
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MemoryStats {
    /// Total allocated bytes
    pub allocated_bytes: usize,
    /// Bytes currently in use
    pub used_bytes: usize,
    /// Number of terms
    pub num_terms: usize,
}

impl MemoryStats {
    /// Calculate fragmentation ratio (0.0 = no fragmentation, 1.0 = maximum fragmentation)
    pub fn fragmentation(&self) -> f64 {
        if self.allocated_bytes == 0 {
            return 0.0;
        }
        1.0 - (self.used_bytes as f64 / self.allocated_bytes as f64)
    }
}

/// Chunked memory pool for term allocation
///
/// Allocates terms in large blocks (chunks) to reduce allocation overhead
/// and improve cache locality.
#[derive(Default)]
#[cfg(test)]
pub(crate) struct TermPool {
    /// All allocated chunks
    chunks: Vec<Chunk>,
    /// Total number of terms allocated
    total_terms: usize,
}

#[cfg(test)]
impl TermPool {
    /// Create a new empty term pool
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            chunks: vec![Chunk::new(CHUNK_SIZE)],
            total_terms: 0,
        }
    }

    /// Create a pool with a specified initial capacity
    #[cfg(test)]
    pub fn with_capacity(capacity: usize) -> Self {
        let num_chunks = capacity.div_ceil(CHUNK_SIZE);
        let mut chunks = Vec::with_capacity(num_chunks);
        chunks.push(Chunk::new(CHUNK_SIZE));

        Self {
            chunks,
            total_terms: 0,
        }
    }

    /// Allocate a term in the pool
    ///
    /// Returns a global index that can be used to retrieve the term later.
    #[cfg(test)]
    pub fn alloc(&mut self, term: Term) -> usize {
        // Try to allocate in the last chunk first (hot path)
        if let Some(last_chunk) = self.chunks.last_mut()
            && let Some(_idx) = last_chunk.try_alloc(term.clone())
        {
            let global_idx = self.total_terms;
            self.total_terms += 1;
            return global_idx;
        }

        // Last chunk is full, allocate a new chunk with the term in it
        self.chunks.push(Chunk::with_first(CHUNK_SIZE, term));

        let global_idx = self.total_terms;
        self.total_terms += 1;
        global_idx
    }

    /// Get a term by its global index
    #[cfg(test)]
    pub fn get(&self, global_idx: usize) -> Option<&Term> {
        // Find which chunk contains this index
        let mut accumulated = 0;
        for chunk in &self.chunks {
            let chunk_size = chunk.len();
            if global_idx < accumulated + chunk_size {
                let local_idx = global_idx - accumulated;
                return chunk.get(local_idx);
            }
            accumulated += chunk_size;
        }

        None
    }

    /// Get the total number of terms in the pool
    #[cfg(test)]
    pub fn len(&self) -> usize {
        self.total_terms
    }

    /// Check if the pool is empty
    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.total_terms == 0
    }

    /// Get memory usage statistics
    #[cfg(test)]
    pub fn memory_stats(&self) -> MemoryStats {
        let mut total_stats = MemoryStats {
            allocated_bytes: 0,
            used_bytes: 0,
            num_terms: 0,
        };

        for chunk in &self.chunks {
            let chunk_stats = chunk.memory_usage();
            total_stats.allocated_bytes += chunk_stats.allocated_bytes;
            total_stats.used_bytes += chunk_stats.used_bytes;
            total_stats.num_terms += chunk_stats.num_terms;
        }

        total_stats
    }

    /// Get the number of chunks allocated
    #[cfg(test)]
    pub(crate) fn num_chunks(&self) -> usize {
        self.chunks.len()
    }

    /// Clear the pool (for testing/benchmarking)
    #[cfg(test)]
    pub fn clear(&mut self) {
        self.chunks.clear();
        self.chunks.push(Chunk::new(CHUNK_SIZE));
        self.total_terms = 0;
    }
}

// TermPool is safe to use in single-threaded scenarios

#[cfg(test)]
mod tests;
