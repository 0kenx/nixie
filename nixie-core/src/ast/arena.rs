//! Arena allocator for AST term allocation
//!
//! This module provides a `TermArena` backed by bumpalo for fast, bulk
//! allocation of terms. When the `arena` feature is enabled, `TermManager`
//! routes new allocations through this arena for improved cache locality
//! and reduced allocation overhead.

use super::term::{Term, TermId, TermKind};
use crate::sort::SortId;
use bumpalo::Bump;

/// Arena allocator for efficient term allocation.
///
/// Wraps a `bumpalo::Bump` allocator to provide fast, arena-based term
/// allocation. All allocations are freed together when the arena is dropped,
/// which avoids per-object deallocation overhead.
pub struct TermArena {
    /// The underlying bump allocator
    bump: Bump,
    /// Number of terms allocated through this arena
    alloc_count: usize,
    /// Total bytes allocated
    bytes_allocated: usize,
}

impl core::fmt::Debug for TermArena {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TermArena")
            .field("alloc_count", &self.alloc_count)
            .field("bytes_allocated", &self.bytes_allocated)
            .field("bump_allocated", &self.bump.allocated_bytes())
            .finish()
    }
}

/// Statistics from the arena allocator
#[derive(Debug, Clone, Default)]
pub struct ArenaStats {
    /// Number of individual term allocations
    pub alloc_count: usize,
    /// Approximate bytes used by arena-allocated terms
    pub bytes_allocated: usize,
    /// Total bytes allocated by the bump allocator (includes padding/overhead)
    pub bump_allocated_bytes: usize,
}

impl TermArena {
    /// Create a new term arena with default capacity.
    #[must_use]
    pub fn new() -> Self {
        Self {
            bump: Bump::with_capacity(64 * 1024), // 64 KiB initial
            alloc_count: 0,
            bytes_allocated: 0,
        }
    }

    /// Create a new term arena with specified initial capacity in bytes.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bump: Bump::with_capacity(capacity),
            alloc_count: 0,
            bytes_allocated: 0,
        }
    }

    /// Allocate a term in the arena and return a reference to it.
    ///
    /// The returned reference is valid for the lifetime of the arena.
    pub fn alloc_term(&mut self, id: TermId, kind: TermKind, sort: SortId) -> &Term {
        let term = Term { id, kind, sort };
        self.alloc_count += 1;
        self.bytes_allocated += core::mem::size_of::<Term>();
        self.bump.alloc(term)
    }

    /// Allocate a slice of TermIds in the arena.
    ///
    /// Useful for storing child references contiguously.
    pub fn alloc_slice(&mut self, ids: &[TermId]) -> &[TermId] {
        if ids.is_empty() {
            return &[];
        }
        self.bytes_allocated += core::mem::size_of_val(ids);
        self.bump.alloc_slice_copy(ids)
    }

    /// Allocate a vector of terms in the arena, returning a slice.
    pub fn alloc_term_vec(&mut self, terms: Vec<Term>) -> &[Term] {
        if terms.is_empty() {
            return &[];
        }
        self.alloc_count += terms.len();
        self.bytes_allocated += core::mem::size_of::<Term>() * terms.len();
        self.bump.alloc_slice_fill_iter(terms)
    }

    /// Get arena allocation statistics.
    #[must_use]
    pub fn stats(&self) -> ArenaStats {
        ArenaStats {
            alloc_count: self.alloc_count,
            bytes_allocated: self.bytes_allocated,
            bump_allocated_bytes: self.bump.allocated_bytes(),
        }
    }

    /// Reset the arena, deallocating all memory.
    ///
    /// After calling this, all references obtained from the arena are invalid.
    /// This is useful for bulk cleanup between solving phases.
    pub fn reset(&mut self) {
        self.bump.reset();
        self.alloc_count = 0;
        self.bytes_allocated = 0;
    }

    /// Get the number of allocations.
    #[must_use]
    pub fn alloc_count(&self) -> usize {
        self.alloc_count
    }

    /// Get the total bytes allocated by the bump allocator.
    #[must_use]
    pub fn allocated_bytes(&self) -> usize {
        self.bump.allocated_bytes()
    }
}

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
