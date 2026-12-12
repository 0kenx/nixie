//! Cardinality Constraint Solver
//!
//! Handles cardinality constraints for sets:
//! - |S| = k, |S| ≤ k, |S| ≥ k, |S| < k, |S| > k
//! - Cardinality arithmetic: |S1 ∪ S2|, |S1 ∩ S2|, etc.
//! - Cardinality-based propagation

use super::SetVarId;
#[cfg(test)]
use super::{SetConflict, SetLiteral, SetProofStep};
#[cfg(test)]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;

/// Cardinality constraint kind
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CardConstraintKind {
    /// |S| = k
    Equal,
    /// |S| ≤ k
    Le,
    /// |S| < k
    Lt,
    /// |S| ≥ k
    Ge,
    /// |S| > k
    Gt,
}

impl CardConstraintKind {
    /// Check if a cardinality value satisfies this constraint
    pub fn check(&self, card: i64, bound: i64) -> bool {
        match self {
            CardConstraintKind::Equal => card == bound,
            CardConstraintKind::Le => card <= bound,
            CardConstraintKind::Lt => card < bound,
            CardConstraintKind::Ge => card >= bound,
            CardConstraintKind::Gt => card > bound,
        }
    }

    /// Get the tightest bounds implied by this constraint
    pub fn bounds(&self, k: i64) -> (Option<i64>, Option<i64>) {
        match self {
            CardConstraintKind::Equal => (Some(k), Some(k)),
            CardConstraintKind::Le => (None, Some(k)),
            CardConstraintKind::Lt => (None, Some(k - 1)),
            CardConstraintKind::Ge => (Some(k), None),
            CardConstraintKind::Gt => (Some(k + 1), None),
        }
    }

    /// Negate this constraint
    pub fn negate(&self) -> CardConstraintKind {
        match self {
            CardConstraintKind::Equal => CardConstraintKind::Equal, // ¬(|S|=k) is complex
            CardConstraintKind::Le => CardConstraintKind::Gt,
            CardConstraintKind::Lt => CardConstraintKind::Ge,
            CardConstraintKind::Ge => CardConstraintKind::Lt,
            CardConstraintKind::Gt => CardConstraintKind::Le,
        }
    }
}

/// Cardinality constraint
#[derive(Debug, Clone)]
pub(crate) struct CardConstraint {
    /// Set variable
    pub set: SetVarId,
    /// Constraint kind
    pub kind: CardConstraintKind,
    /// Bound value
    pub bound: i64,
}

impl CardConstraint {
    /// Create a new cardinality constraint
    pub fn new(set: SetVarId, kind: CardConstraintKind, bound: i64) -> Self {
        Self { set, kind, bound }
    }

    /// Get implied bounds from this constraint
    #[cfg(test)]
    pub(crate) fn implied_bounds(&self) -> (Option<i64>, Option<i64>) {
        self.kind.bounds(self.bound)
    }
}

/// Cardinality domain for a set variable
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct CardDomain {
    /// Lower bound (minimum cardinality)
    pub lower: i64,
    /// Upper bound (maximum cardinality, None = infinite)
    pub upper: Option<i64>,
    /// Is the cardinality exactly determined?
    pub exact: Option<i64>,
}

#[cfg(test)]
impl CardDomain {
    /// Create a new cardinality domain
    #[cfg(test)]
    pub fn new(lower: i64, upper: Option<i64>) -> Self {
        let exact = if upper == Some(lower) {
            Some(lower)
        } else {
            None
        };
        Self {
            lower,
            upper,
            exact,
        }
    }

    /// Create an unbounded domain
    #[cfg(test)]
    pub fn unbounded() -> Self {
        Self::new(0, None)
    }

    /// Create a singleton domain
    #[cfg(test)]
    pub fn singleton(k: i64) -> Self {
        Self {
            lower: k,
            upper: Some(k),
            exact: Some(k),
        }
    }

    /// Tighten the lower bound
    #[cfg(test)]
    pub fn tighten_lower(&mut self, bound: i64) -> bool {
        if bound <= self.lower {
            return true;
        }

        if let Some(u) = self.upper
            && bound > u
        {
            return false; // Conflict
        }

        self.lower = bound;
        if self.upper == Some(bound) {
            self.exact = Some(bound);
        }
        true
    }

    /// Tighten the upper bound
    #[cfg(test)]
    pub fn tighten_upper(&mut self, bound: i64) -> bool {
        if bound < 0 {
            return false; // Conflict
        }

        match self.upper {
            Some(u) if bound >= u => return true,
            _ => {}
        }

        if bound < self.lower {
            return false; // Conflict
        }

        self.upper = Some(bound);
        if self.lower == bound {
            self.exact = Some(bound);
        }
        true
    }

    /// Intersect with another domain
    #[cfg(test)]
    pub fn intersect(&self, other: &CardDomain) -> Option<CardDomain> {
        let lower = self.lower.max(other.lower);
        let upper = match (self.upper, other.upper) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };

        if let Some(u) = upper
            && u < lower
        {
            return None; // Empty domain
        }

        Some(CardDomain::new(lower, upper))
    }

    /// Union with another domain
    #[cfg(test)]
    pub fn union(&self, other: &CardDomain) -> CardDomain {
        let lower = self.lower.min(other.lower);
        let upper = match (self.upper, other.upper) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };

        CardDomain::new(lower, upper)
    }
}

/// Cardinality result
#[cfg(test)]
pub(crate) type CardResult<T> = Result<T, SetConflict>;

/// Cardinality statistics
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct CardStats {
    /// Number of cardinality constraints
    pub num_constraints: usize,
    /// Number of conflicts
    pub num_conflicts: usize,
    /// Number of fixed cardinalities
    pub num_fixed: usize,
}

/// Cardinality propagator
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct CardPropagator {
    /// Cardinality domains for each variable
    domains: FxHashMap<SetVarId, CardDomain>,
    /// Statistics
    stats: CardStats,
}

#[cfg(test)]
impl CardPropagator {
    /// Create a new cardinality propagator
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            domains: FxHashMap::default(),
            stats: CardStats::default(),
        }
    }

    /// Get or create a domain for a variable
    #[cfg(test)]
    pub(crate) fn get_domain(&mut self, var: SetVarId) -> &mut CardDomain {
        self.domains
            .entry(var)
            .or_insert_with(CardDomain::unbounded)
    }

    /// Add a cardinality constraint
    #[cfg(test)]
    pub fn add_constraint(&mut self, constraint: CardConstraint) -> CardResult<()> {
        self.stats.num_constraints += 1;

        let domain = self.get_domain(constraint.set);
        let (lower, upper) = constraint.implied_bounds();

        if let Some(l) = lower
            && !domain.tighten_lower(l)
        {
            // Extract values before mutating stats to avoid borrow checker issues
            let domain_upper = domain.upper.unwrap_or(i64::MAX);
            self.stats.num_conflicts += 1;
            return Err(SetConflict {
                literals: vec![SetLiteral::Cardinality {
                    set: constraint.set,
                    op: constraint.kind,
                    bound: constraint.bound,
                }],
                reason: format!(
                    "Cardinality conflict: lower bound {} exceeds upper bound {:?}",
                    l, domain_upper
                ),
                proof_steps: vec![SetProofStep::CardConflict {
                    set: constraint.set,
                    lower: l,
                    upper: domain_upper,
                }],
            });
        }

        if let Some(u) = upper
            && !domain.tighten_upper(u)
        {
            // Extract values before mutating stats to avoid borrow checker issues
            let domain_lower = domain.lower;
            self.stats.num_conflicts += 1;
            return Err(SetConflict {
                literals: vec![SetLiteral::Cardinality {
                    set: constraint.set,
                    op: constraint.kind,
                    bound: constraint.bound,
                }],
                reason: format!(
                    "Cardinality conflict: upper bound {} is less than lower bound {}",
                    u, domain_lower
                ),
                proof_steps: vec![SetProofStep::CardConflict {
                    set: constraint.set,
                    lower: domain_lower,
                    upper: u,
                }],
            });
        }

        if domain.exact.is_some() {
            self.stats.num_fixed += 1;
        }

        Ok(())
    }

    /// Propagate union cardinality: |result| = |lhs ∪ rhs|
    ///
    /// max(|lhs|, |rhs|) ≤ |result| ≤ |lhs| + |rhs|
    #[cfg(test)]
    pub(crate) fn propagate_union(
        &mut self,
        lhs: SetVarId,
        rhs: SetVarId,
        result: SetVarId,
    ) -> CardResult<()> {
        let lhs_domain = self.get_domain(lhs).clone();
        let rhs_domain = self.get_domain(rhs).clone();

        let result_lower = lhs_domain.lower.max(rhs_domain.lower);
        let result_upper = match (lhs_domain.upper, rhs_domain.upper) {
            (Some(l), Some(r)) => Some(l + r),
            _ => None,
        };

        let result_domain = self.get_domain(result);
        if !result_domain.tighten_lower(result_lower) {
            return Err(SetConflict {
                literals: vec![],
                reason: "Union cardinality lower bound conflict".to_string(),
                proof_steps: vec![],
            });
        }

        if let Some(u) = result_upper
            && !result_domain.tighten_upper(u)
        {
            return Err(SetConflict {
                literals: vec![],
                reason: "Union cardinality upper bound conflict".to_string(),
                proof_steps: vec![],
            });
        }

        Ok(())
    }

    /// Propagate intersection cardinality: |result| = |lhs ∩ rhs|
    ///
    /// 0 ≤ |result| ≤ min(|lhs|, |rhs|)
    #[cfg(test)]
    pub(crate) fn propagate_intersection(
        &mut self,
        lhs: SetVarId,
        rhs: SetVarId,
        result: SetVarId,
    ) -> CardResult<()> {
        let lhs_domain = self.get_domain(lhs).clone();
        let rhs_domain = self.get_domain(rhs).clone();

        let result_upper = match (lhs_domain.upper, rhs_domain.upper) {
            (Some(l), Some(r)) => Some(l.min(r)),
            (Some(l), None) => Some(l),
            (None, Some(r)) => Some(r),
            _ => None,
        };

        let result_domain = self.get_domain(result);

        if let Some(u) = result_upper
            && !result_domain.tighten_upper(u)
        {
            return Err(SetConflict {
                literals: vec![],
                reason: "Intersection cardinality upper bound conflict".to_string(),
                proof_steps: vec![],
            });
        }

        Ok(())
    }
}

#[cfg(test)]
impl Default for CardPropagator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
