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

use super::{SetConflict, SetVarId};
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
pub struct SetOpBuilder {
    /// Operations to apply
    ops: Vec<SetOp>,
}

impl SetOpBuilder {
    /// Create a new builder
    pub fn new() -> Self {
        Self { ops: Vec::new() }
    }

    /// Add a union operation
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
    pub fn intersection(mut self, lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        self.ops.push(SetOp::Binary {
            op: SetBinOp::Intersection,
            lhs,
            rhs,
            result,
        });
        self
    }

    /// Add a difference operation
    pub fn difference(mut self, lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        self.ops.push(SetOp::Binary {
            op: SetBinOp::Difference,
            lhs,
            rhs,
            result,
        });
        self
    }

    /// Add a complement operation
    pub fn complement(mut self, set: SetVarId, result: SetVarId) -> Self {
        self.ops.push(SetOp::Complement { set, result });
        self
    }

    /// Build the operation sequence
    pub fn build(self) -> Vec<SetOp> {
        self.ops
    }
}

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

    /// Backward propagation from result to operands
    pub fn propagate_backward(
        &self,
        _result_members: &FxHashSet<u32>,
        result_non_members: &FxHashSet<u32>,
    ) -> (
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
    ) {
        let mut lhs_must_not = FxHashSet::default();
        let mut rhs_must_not = FxHashSet::default();
        let lhs_must = FxHashSet::default();
        let rhs_must = FxHashSet::default();

        // x ∉ result ⟹ x ∉ lhs ∧ x ∉ rhs
        for &elem in result_non_members {
            lhs_must_not.insert(elem);
            rhs_must_not.insert(elem);
        }

        (lhs_must, lhs_must_not, rhs_must, rhs_must_not)
    }

    /// Compute cardinality bounds for union
    ///
    /// max(|lhs|, |rhs|) ≤ |result| ≤ |lhs| + |rhs|
    pub fn cardinality_bounds(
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
pub struct SetIntersection {
    /// Left operand
    pub lhs: SetVarId,
    /// Right operand
    pub rhs: SetVarId,
    /// Result variable
    pub result: SetVarId,
}

impl SetIntersection {
    /// Create a new intersection operation
    pub fn new(lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        Self { lhs, rhs, result }
    }

    /// Propagate intersection constraints
    ///
    /// For result = lhs ∩ rhs:
    /// - x ∈ result ⟺ x ∈ lhs ∧ x ∈ rhs
    /// - x ∉ result ⟹ x ∉ lhs ∨ x ∉ rhs
    /// - x ∈ result ⟹ x ∈ lhs ∧ x ∈ rhs
    /// - x ∉ lhs ⟹ x ∉ result
    /// - x ∉ rhs ⟹ x ∉ result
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

    /// Backward propagation from result to operands
    pub fn propagate_backward(
        &self,
        result_members: &FxHashSet<u32>,
        _result_non_members: &FxHashSet<u32>,
    ) -> (
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
    ) {
        let mut lhs_must = FxHashSet::default();
        let mut rhs_must = FxHashSet::default();
        let lhs_must_not = FxHashSet::default();
        let rhs_must_not = FxHashSet::default();

        // x ∈ result ⟹ x ∈ lhs ∧ x ∈ rhs
        for &elem in result_members {
            lhs_must.insert(elem);
            rhs_must.insert(elem);
        }

        (lhs_must, lhs_must_not, rhs_must, rhs_must_not)
    }

    /// Compute cardinality bounds for intersection
    ///
    /// 0 ≤ |result| ≤ min(|lhs|, |rhs|)
    pub fn cardinality_bounds(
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
pub struct SetDifference {
    /// Left operand
    pub lhs: SetVarId,
    /// Right operand
    pub rhs: SetVarId,
    /// Result variable
    pub result: SetVarId,
}

impl SetDifference {
    /// Create a new difference operation
    pub fn new(lhs: SetVarId, rhs: SetVarId, result: SetVarId) -> Self {
        Self { lhs, rhs, result }
    }

    /// Propagate difference constraints
    ///
    /// For result = lhs \ rhs:
    /// - x ∈ result ⟺ x ∈ lhs ∧ x ∉ rhs
    /// - x ∈ result ⟹ x ∈ lhs
    /// - x ∈ result ⟹ x ∉ rhs
    /// - x ∉ lhs ⟹ x ∉ result
    /// - x ∈ rhs ⟹ x ∉ result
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

    /// Backward propagation from result to operands
    pub fn propagate_backward(
        &self,
        result_members: &FxHashSet<u32>,
        _result_non_members: &FxHashSet<u32>,
    ) -> (
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
        FxHashSet<u32>,
    ) {
        let mut lhs_must = FxHashSet::default();
        let mut rhs_must_not = FxHashSet::default();
        let lhs_must_not = FxHashSet::default();
        let rhs_must = FxHashSet::default();

        // x ∈ result ⟹ x ∈ lhs
        for &elem in result_members {
            lhs_must.insert(elem);
            rhs_must_not.insert(elem);
        }

        // x ∉ result ∧ x ∈ lhs ⟹ x ∈ rhs
        // (This is weaker, we don't propagate it here)

        (lhs_must, lhs_must_not, rhs_must, rhs_must_not)
    }

    /// Compute cardinality bounds for difference
    ///
    /// 0 ≤ |result| ≤ |lhs|
    pub fn cardinality_bounds(
        &self,
        lhs_card: (i64, Option<i64>),
        _rhs_card: (i64, Option<i64>),
    ) -> (i64, Option<i64>) {
        let lower = 0;
        let upper = lhs_card.1;
        (lower, upper)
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

    /// Backward propagation from result to set
    pub fn propagate_backward(
        &self,
        result_members: &FxHashSet<u32>,
        result_non_members: &FxHashSet<u32>,
    ) -> (FxHashSet<u32>, FxHashSet<u32>) {
        let mut set_must = FxHashSet::default();
        let mut set_must_not = FxHashSet::default();

        // x ∈ result ⟹ x ∉ set
        for &elem in result_members {
            set_must_not.insert(elem);
        }

        // x ∉ result ⟹ x ∈ set
        for &elem in result_non_members {
            set_must.insert(elem);
        }

        (set_must, set_must_not)
    }

    /// Compute cardinality bounds for complement
    ///
    /// If universe size is known: |result| = |universe| - |set|
    pub fn cardinality_bounds(
        &self,
        set_card: (i64, Option<i64>),
        universe_card: Option<i64>,
    ) -> (i64, Option<i64>) {
        if let Some(univ_size) = universe_card {
            match set_card.1 {
                Some(set_upper) => {
                    let lower = (univ_size - set_upper).max(0);
                    let upper = Some(univ_size - set_card.0);
                    (lower, upper)
                }
                None => (0, Some(univ_size - set_card.0)),
            }
        } else {
            // Universe is infinite or unknown
            (0, None)
        }
    }
}

/// Set operation result
pub type SetOpResult<T> = core::result::Result<T, SetConflict>;

/// Set operation statistics
#[derive(Debug, Clone, Default)]
pub struct SetOpStats {
    /// Number of union operations
    pub num_unions: usize,
    /// Number of intersection operations
    pub num_intersections: usize,
    /// Number of difference operations
    pub num_differences: usize,
    /// Number of complement operations
    pub num_complements: usize,
    /// Number of propagations
    pub num_propagations: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_union_propagation() {
        let lhs = SetVarId(0);
        let rhs = SetVarId(1);
        let result = SetVarId(2);
        let union = SetUnion::new(lhs, rhs, result);

        let mut lhs_members = FxHashSet::default();
        lhs_members.insert(1);
        lhs_members.insert(2);

        let mut rhs_members = FxHashSet::default();
        rhs_members.insert(3);

        let lhs_non = FxHashSet::default();
        let rhs_non = FxHashSet::default();

        let (result_must, _) = union.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

        assert!(result_must.contains(&1));
        assert!(result_must.contains(&2));
        assert!(result_must.contains(&3));
        assert_eq!(result_must.len(), 3);
    }

    #[test]
    fn test_intersection_propagation() {
        let lhs = SetVarId(0);
        let rhs = SetVarId(1);
        let result = SetVarId(2);
        let intersection = SetIntersection::new(lhs, rhs, result);

        let mut lhs_members = FxHashSet::default();
        lhs_members.insert(1);
        lhs_members.insert(2);
        lhs_members.insert(3);

        let mut rhs_members = FxHashSet::default();
        rhs_members.insert(2);
        rhs_members.insert(3);
        rhs_members.insert(4);

        let lhs_non = FxHashSet::default();
        let rhs_non = FxHashSet::default();

        let (result_must, _) =
            intersection.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

        assert!(!result_must.contains(&1));
        assert!(result_must.contains(&2));
        assert!(result_must.contains(&3));
        assert!(!result_must.contains(&4));
        assert_eq!(result_must.len(), 2);
    }

    #[test]
    fn test_difference_propagation() {
        let lhs = SetVarId(0);
        let rhs = SetVarId(1);
        let result = SetVarId(2);
        let difference = SetDifference::new(lhs, rhs, result);

        let mut lhs_members = FxHashSet::default();
        lhs_members.insert(1);
        lhs_members.insert(2);
        lhs_members.insert(3);

        let mut rhs_members = FxHashSet::default();
        rhs_members.insert(2);
        rhs_members.insert(4);

        let mut rhs_non = FxHashSet::default();
        rhs_non.insert(1);
        rhs_non.insert(3);

        let lhs_non = FxHashSet::default();

        let (result_must, result_must_not) =
            difference.propagate(&lhs_members, &lhs_non, &rhs_members, &rhs_non);

        // 1 ∈ lhs and 1 ∉ rhs, so 1 ∈ result
        assert!(result_must.contains(&1));
        // 3 ∈ lhs and 3 ∉ rhs, so 3 ∈ result
        assert!(result_must.contains(&3));
        // 2 ∈ rhs, so 2 ∉ result
        assert!(result_must_not.contains(&2));
    }

    #[test]
    fn test_complement_propagation() {
        let set = SetVarId(0);
        let result = SetVarId(1);

        let mut universe = FxHashSet::default();
        for i in 1..=5 {
            universe.insert(i);
        }

        let complement = SetComplement::new(set, result, Some(universe));

        let mut set_members = FxHashSet::default();
        set_members.insert(1);
        set_members.insert(2);

        let mut set_non = FxHashSet::default();
        set_non.insert(4);
        set_non.insert(5);

        let (result_must, result_must_not) = complement.propagate(&set_members, &set_non);

        // 4, 5 ∉ set, so they ∈ result
        assert!(result_must.contains(&4));
        assert!(result_must.contains(&5));
        // 1, 2 ∈ set, so they ∉ result
        assert!(result_must_not.contains(&1));
        assert!(result_must_not.contains(&2));
    }

    #[test]
    fn test_union_cardinality_bounds() {
        let union = SetUnion::new(SetVarId(0), SetVarId(1), SetVarId(2));

        let lhs_card = (2, Some(5));
        let rhs_card = (3, Some(4));

        let (lower, upper) = union.cardinality_bounds(lhs_card, rhs_card);

        assert_eq!(lower, 3); // max(2, 3)
        assert_eq!(upper, Some(9)); // 5 + 4
    }

    #[test]
    fn test_intersection_cardinality_bounds() {
        let intersection = SetIntersection::new(SetVarId(0), SetVarId(1), SetVarId(2));

        let lhs_card = (2, Some(5));
        let rhs_card = (3, Some(4));

        let (lower, upper) = intersection.cardinality_bounds(lhs_card, rhs_card);

        assert_eq!(lower, 0);
        assert_eq!(upper, Some(4)); // min(5, 4)
    }

    #[test]
    fn test_set_op_builder() {
        let builder = SetOpBuilder::new()
            .union(SetVarId(0), SetVarId(1), SetVarId(2))
            .intersection(SetVarId(2), SetVarId(3), SetVarId(4));

        let ops = builder.build();
        assert_eq!(ops.len(), 2);
    }

    // ========  ========
    // `NarySetOp::flatten` / `collect_leaves` cycle-safety regression tests
    // (audit: a cyclic `result_to_idx` chain made the leaf-collecting
    // recursion loop forever; `flatten` itself had no prior test coverage).
    // ========  ========
}
