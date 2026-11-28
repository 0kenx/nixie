//! Powerset Operations
//!
//! Handles powerset constraints and operations

use super::{SetConflict, SetVarId};
use crate::prelude::*;

/// Powerset constraint: S2 = P(S1)
#[derive(Debug, Clone)]
pub struct PowersetConstraint {
    /// Base set
    pub base: SetVarId,
    /// Powerset
    pub powerset: SetVarId,
    /// Decision level when added
    pub level: usize,
}

impl PowersetConstraint {
    /// Create a new powerset constraint
    pub fn new(base: SetVarId, powerset: SetVarId, level: usize) -> Self {
        Self {
            base,
            powerset,
            level,
        }
    }

    /// Check if the cardinality is consistent
    ///
    /// If |base| = n, then |powerset| = 2^n
    pub fn check_cardinality(&self, base_card: i64) -> Option<i64> {
        if !(0..=30).contains(&base_card) {
            // Avoid overflow for large sets
            None
        } else {
            Some(1i64 << base_card)
        }
    }
}

/// Powerset result
pub type PowersetResult<T> = Result<T, SetConflict>;

/// Powerset statistics
#[derive(Debug, Clone, Default)]
pub struct PowersetStats {
    /// Number of powerset constraints
    pub num_constraints: usize,
    /// Number of powersets generated
    pub num_generated: usize,
    /// Total subsets enumerated
    pub total_subsets: usize,
}

/// Powerset builder
#[derive(Debug)]
pub struct PowersetBuilder {
    /// Base set elements
    base_elements: Vec<u32>,
    /// Generated subsets
    subsets: Vec<FxHashSet<u32>>,
    /// Statistics
    stats: PowersetStats,
}

impl PowersetBuilder {
    /// Create a new powerset builder
    pub fn new() -> Self {
        Self {
            base_elements: Vec::new(),
            subsets: Vec::new(),
            stats: PowersetStats::default(),
        }
    }

    /// Set the base set elements
    pub fn with_base(mut self, elements: Vec<u32>) -> Self {
        self.base_elements = elements;
        self
    }

    /// Build the powerset
    pub fn build(mut self) -> Vec<FxHashSet<u32>> {
        self.generate_powerset();
        self.subsets
    }

    fn generate_powerset(&mut self) {
        let n = self.base_elements.len();
        let powerset_size = 1usize << n;

        self.subsets.clear();
        self.subsets.reserve(powerset_size);

        for i in 0..powerset_size {
            let mut subset = FxHashSet::default();
            for (j, &elem) in self.base_elements.iter().enumerate() {
                if (i & (1 << j)) != 0 {
                    subset.insert(elem);
                }
            }
            self.subsets.push(subset);
            self.stats.total_subsets += 1;
        }

        self.stats.num_generated += 1;
    }
}

impl Default for PowersetBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Powerset iterator (lazy generation)
#[derive(Debug)]
pub struct PowersetIter {
    /// Base set elements
    base: Vec<u32>,
    /// Current index
    index: usize,
    /// Total size (2^n)
    total: usize,
}

impl PowersetIter {
    /// Create a new powerset iterator
    pub fn new(base: Vec<u32>) -> Self {
        let total = 1usize << base.len();
        Self {
            base,
            index: 0,
            total,
        }
    }

    /// Get the current subset count
    pub fn count(&self) -> usize {
        self.total
    }

    /// Check if there are more subsets
    pub fn has_next(&self) -> bool {
        self.index < self.total
    }
}

impl Iterator for PowersetIter {
    type Item = FxHashSet<u32>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.index >= self.total {
            return None;
        }

        let mut subset = FxHashSet::default();
        for (j, &elem) in self.base.iter().enumerate() {
            if (self.index & (1 << j)) != 0 {
                subset.insert(elem);
            }
        }

        self.index += 1;
        Some(subset)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.total - self.index;
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for PowersetIter {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_powerset_builder() {
        let builder = PowersetBuilder::new().with_base(vec![1, 2]);
        let powerset = builder.build();

        assert_eq!(powerset.len(), 4); // {}, {1}, {2}, {1,2}
    }

    #[test]
    fn test_powerset_iterator() {
        let iter = PowersetIter::new(vec![1, 2]);
        let powerset: Vec<_> = iter.collect();

        assert_eq!(powerset.len(), 4);
    }

    #[test]
    fn test_powerset_iterator_size_hint() {
        let iter = PowersetIter::new(vec![1, 2, 3]);
        assert_eq!(iter.size_hint(), (8, Some(8)));
    }

    #[test]
    fn test_powerset_constraint_check_cardinality() {
        let constraint = PowersetConstraint::new(SetVarId(0), SetVarId(1), 0);

        assert_eq!(constraint.check_cardinality(0), Some(1));
        assert_eq!(constraint.check_cardinality(3), Some(8));
        assert_eq!(constraint.check_cardinality(10), Some(1024));
        assert_eq!(constraint.check_cardinality(50), None); // Too large
    }
}
