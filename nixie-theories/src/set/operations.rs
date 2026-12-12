//! Set Operations Implementation
//!
//! Implements symbolic set operations:
//! - Union (∪)
//! - Intersection (∩)
//! - Difference (\)
//! - Complement (¬)
//! - Cartesian product (×)
//! - Symmetric difference (△)

#![allow(
    missing_docs,
    reason = "docs lag for this module's items (part of the 202-item backlog counted in issue #58); the module docs state the contract"
)]

use super::SetVarId;
use crate::prelude::*;

/// Binary set operation kind
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SetBinOp {
    /// Union: S1 ∪ S2
    Union,
    /// Intersection: S1 ∩ S2
    Intersection,
    /// Difference: S1 \ S2
    Difference,
    /// Symmetric difference: S1 △ S2
    SymmetricDiff,
}

/// Set operation builder for complex expressions
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct SetOpBuilder {
    /// Operations to apply
    ops: Vec<SetOp>,
}
#[cfg(test)]
impl SetOpBuilder {
    /// Create a new builder
    #[cfg(test)]
    pub fn new() -> Self {
        Self { ops: Vec::new() }
    }

    /// Add a union operation
    #[cfg(test)]
    pub fn union(mut self, lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        self.ops.push(SetOp::Binary {
            op: SetBinOp::Union,
            lhs,
            rhs,
            result,
        });
        self
    }

    /// Add an intersection operation
    #[cfg(test)]
    pub fn intersection(mut self, lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        self.ops.push(SetOp::Binary {
            op: SetBinOp::Intersection,
            lhs,
            rhs,
            result,
        });
        self
    }

    /// Build the operation sequence
    #[cfg(test)]
    pub fn build(self) -> Vec<SetOp> {
        self.ops
    }
}
#[cfg(test)]
impl Default for SetOpBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Set operation
#[derive(Debug, Clone)]
pub enum SetOp {
    /// Binary operation: result = lhs op rhs
    Binary {
        op: SetBinOp,
        lhs: SetVarId,
        rhs: SetVarId,
        result: SetVarId,
    },
    /// Complement: result = ¬set
    Complement { set: SetVarId, result: SetVarId },
}

/// Set union implementation
#[derive(Debug, Clone)]
pub struct SetUnion {
    /// Left operand
    pub lhs: SetVarId,
    /// Right operand
    pub rhs: SetVarId,
    /// Result variable
    pub result: SetVarId,
}

impl SetUnion {
    /// Create a new union operation
    pub fn new(lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        Self { lhs, rhs, result }
    }

    /// Propagate union constraints
    ///
    /// For result = lhs ∪ rhs:
    /// - x ∈ result ⟺ x ∈ lhs ∨ x ∈ rhs
    /// - x ∉ result ⟹ x ∉ lhs ∧ x ∉ rhs
    /// - x ∈ lhs ⟹ x ∈ result
    /// - x ∈ rhs ⟹ x ∈ result
    pub fn propagate(
        &self,
        lhs_members: &FxHashSet<u32>,
        lhs_non_members: &FxHashSet<u32>,
        rhs_members: &FxHashSet<u32>,
        rhs_non_members: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, FxHashSet<u32>) {
        let mut result_must = FxHashSet::default();
        let mut result_must_not = FxHashSet::default();

        // x ∈ lhs ⟹ x ∈ result
        for &elem in lhs_members {
            result_must.insert(elem);
        }

        // x ∈ rhs ⟹ x ∈ result
        for &elem in rhs_members {
            result_must.insert(elem);
        }

        // x ∉ lhs ∧ x ∉ rhs ⟹ x ∉ result
        for &elem in lhs_non_members {
            if rhs_non_members.contains(&elem) {
                result_must_not.insert(elem);
            }
        }

        (result_must, result_must_not)
    }

    /// Compute cardinality bounds for union
    ///
    /// max(|lhs|, |rhs|) ≤ |result| ≤ |lhs| + |rhs|
    #[cfg(test)]
    pub(crate) fn cardinality_bounds(
        &self,
        lhs_card: (i64, Option<i64>),
        rhs_card: (i64, Option<i64>),
    ) -> (i64, Option<i64>) {
        let lower = lhs_card.0.max(rhs_card.0);
        let upper = match (lhs_card.1, rhs_card.1) {
            (Some(l), Some(r)) => Some(l + r),
            _ => None,
        };
        (lower, upper)
    }
}

/// Set intersection implementation
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct SetIntersection {}

#[cfg(test)]
impl SetIntersection {
    /// Create a new intersection operation
    #[cfg(test)]
    pub fn new(_lhs: SetVarId, _rhs: SetVarId, _result: SetVarId) -> Self {
        Self {}
    }

    /// Propagate intersection constraints
    ///
    /// For result = lhs ∩ rhs:
    /// - x ∈ result ⟺ x ∈ lhs ∧ x ∈ rhs
    /// - x ∉ result ⟹ x ∉ lhs ∨ x ∉ rhs
    /// - x ∈ result ⟹ x ∈ lhs ∧ x ∈ rhs
    /// - x ∉ lhs ⟹ x ∉ result
    /// - x ∉ rhs ⟹ x ∉ result
    #[cfg(test)]
    pub fn propagate(
        &self,
        lhs_members: &FxHashSet<u32>,
        lhs_non_members: &FxHashSet<u32>,
        rhs_members: &FxHashSet<u32>,
        rhs_non_members: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, FxHashSet<u32>) {
        let mut result_must = FxHashSet::default();
        let mut result_must_not = FxHashSet::default();

        // x ∈ lhs ∧ x ∈ rhs ⟹ x ∈ result
        for &elem in lhs_members {
            if rhs_members.contains(&elem) {
                result_must.insert(elem);
            }
        }

        // x ∉ lhs ⟹ x ∉ result
        for &elem in lhs_non_members {
            result_must_not.insert(elem);
        }

        // x ∉ rhs ⟹ x ∉ result
        for &elem in rhs_non_members {
            result_must_not.insert(elem);
        }

        (result_must, result_must_not)
    }

    /// Compute cardinality bounds for intersection
    ///
    /// 0 ≤ |result| ≤ min(|lhs|, |rhs|)
    #[cfg(test)]
    pub(crate) fn cardinality_bounds(
        &self,
        lhs_card: (i64, Option<i64>),
        rhs_card: (i64, Option<i64>),
    ) -> (i64, Option<i64>) {
        let lower = 0;
        let upper = match (lhs_card.1, rhs_card.1) {
            (Some(l), Some(r)) => Some(l.min(r)),
            (Some(l), None) => Some(l),
            (None, Some(r)) => Some(r),
            _ => None,
        };
        (lower, upper)
    }
}

/// Set difference implementation
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct SetDifference {}
#[cfg(test)]
impl SetDifference {
    /// Create a new difference operation
    #[cfg(test)]
    pub fn new(_lhs: SetVarId, _rhs: SetVarId, _result: SetVarId) -> Self {
        Self {}
    }

    /// Propagate difference constraints
    ///
    /// For result = lhs \ rhs:
    /// - x ∈ result ⟺ x ∈ lhs ∧ x ∉ rhs
    /// - x ∈ result ⟹ x ∈ lhs
    /// - x ∈ result ⟹ x ∉ rhs
    /// - x ∉ lhs ⟹ x ∉ result
    /// - x ∈ rhs ⟹ x ∉ result
    #[cfg(test)]
    pub fn propagate(
        &self,
        lhs_members: &FxHashSet<u32>,
        lhs_non_members: &FxHashSet<u32>,
        rhs_members: &FxHashSet<u32>,
        rhs_non_members: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, FxHashSet<u32>) {
        let mut result_must = FxHashSet::default();
        let mut result_must_not = FxHashSet::default();

        // x ∈ lhs ∧ x ∉ rhs ⟹ x ∈ result
        for &elem in lhs_members {
            if rhs_non_members.contains(&elem) {
                result_must.insert(elem);
            }
        }

        // x ∉ lhs ⟹ x ∉ result
        for &elem in lhs_non_members {
            result_must_not.insert(elem);
        }

        // x ∈ rhs ⟹ x ∉ result
        for &elem in rhs_members {
            result_must_not.insert(elem);
        }

        (result_must, result_must_not)
    }
}

/// Set complement implementation
#[derive(Debug, Clone)]
pub struct SetComplement {
    /// Set to complement
    pub set: SetVarId,
    /// Result variable
    pub result: SetVarId,
    /// Universe (if known)
    pub universe: Option<FxHashSet<u32>>,
}

impl SetComplement {
    /// Create a new complement operation
    pub fn new(set: SetVarId, result: SetVarId, universe: Option<FxHashSet<u32>>) -> Self {
        Self {
            set,
            result,
            universe,
        }
    }

    /// Propagate complement constraints
    ///
    /// For result = ¬set:
    /// - x ∈ result ⟺ x ∉ set
    /// - x ∉ result ⟺ x ∈ set
    pub fn propagate(
        &self,
        set_members: &FxHashSet<u32>,
        set_non_members: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, FxHashSet<u32>) {
        let mut result_must = FxHashSet::default();
        let mut result_must_not = FxHashSet::default();

        // x ∉ set ⟹ x ∈ result
        for &elem in set_non_members {
            result_must.insert(elem);
        }

        // x ∈ set ⟹ x ∉ result
        for &elem in set_members {
            result_must_not.insert(elem);
        }

        // If universe is known, we can be more precise
        if let Some(univ) = &self.universe {
            for &elem in univ {
                if !set_members.contains(&elem) && !set_non_members.contains(&elem) {
                    // Element is unknown in set, so unknown in result
                } else if set_members.contains(&elem) {
                    result_must_not.insert(elem);
                } else {
                    result_must.insert(elem);
                }
            }
        }

        (result_must, result_must_not)
    }
}

#[cfg(test)]
mod tests;
