//! Cardinality Constraint Solver
//!
//! Handles cardinality constraints for sets:
//! - |S| = k, |S| ≤ k, |S| ≥ k, |S| < k, |S| > k
//! - Cardinality arithmetic: |S1 ∪ S2|, |S1 ∩ S2|, etc.
//! - Cardinality-based propagation

use super::{SetConflict, SetLiteral, SetProofStep, SetVar, SetVarId};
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
pub struct CardConstraint {
    /// Set variable
    pub set: SetVarId,
    /// Constraint kind
    pub kind: CardConstraintKind,
    /// Bound value
    pub bound: i64,
    /// Decision level when added
    pub level: usize,
}

impl CardConstraint {
    /// Create a new cardinality constraint
    pub fn new(set: SetVarId, kind: CardConstraintKind, bound: i64, level: usize) -> Self {
        Self {
            set,
            kind,
            bound,
            level,
        }
    }

    /// Check if this constraint is satisfied by a variable
    pub fn is_satisfied(&self, var: &SetVar) -> Option<bool> {
        let (lower, upper) = var.cardinality_bounds();

        match self.kind {
            CardConstraintKind::Equal => {
                if upper == Some(self.bound) && lower == self.bound {
                    Some(true)
                } else if upper.is_some_and(|u| u < self.bound) || lower > self.bound {
                    Some(false)
                } else {
                    None
                }
            }
            CardConstraintKind::Le => {
                if upper.is_some_and(|u| u <= self.bound) {
                    Some(true)
                } else if lower > self.bound {
                    Some(false)
                } else {
                    None
                }
            }
            CardConstraintKind::Lt => {
                if upper.is_some_and(|u| u < self.bound) {
                    Some(true)
                } else if lower >= self.bound {
                    Some(false)
                } else {
                    None
                }
            }
            CardConstraintKind::Ge => {
                if lower >= self.bound {
                    Some(true)
                } else if upper.is_some_and(|u| u < self.bound) {
                    Some(false)
                } else {
                    None
                }
            }
            CardConstraintKind::Gt => {
                if lower > self.bound {
                    Some(true)
                } else if upper.is_some_and(|u| u <= self.bound) {
                    Some(false)
                } else {
                    None
                }
            }
        }
    }

    /// Get implied bounds from this constraint
    pub fn implied_bounds(&self) -> (Option<i64>, Option<i64>) {
        self.kind.bounds(self.bound)
    }
}

/// Cardinality domain for a set variable
#[derive(Debug, Clone)]
pub struct CardDomain {
    /// Lower bound (minimum cardinality)
    pub lower: i64,
    /// Upper bound (maximum cardinality, None = infinite)
    pub upper: Option<i64>,
    /// Is the cardinality exactly determined?
    pub exact: Option<i64>,
}

impl CardDomain {
    /// Create a new cardinality domain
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
    pub fn unbounded() -> Self {
        Self::new(0, None)
    }

    /// Create a singleton domain
    pub fn singleton(k: i64) -> Self {
        Self {
            lower: k,
            upper: Some(k),
            exact: Some(k),
        }
    }

    /// Tighten the lower bound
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

    /// Check if this domain is empty (conflicting)
    pub fn is_empty(&self) -> bool {
        if let Some(u) = self.upper {
            u < self.lower
        } else {
            false
        }
    }

    /// Intersect with another domain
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
pub type CardResult<T> = Result<T, SetConflict>;

/// Cardinality statistics
#[derive(Debug, Clone, Default)]
pub struct CardStats {
    /// Number of cardinality constraints
    pub num_constraints: usize,
    /// Number of propagations
    pub num_propagations: usize,
    /// Number of conflicts
    pub num_conflicts: usize,
    /// Number of fixed cardinalities
    pub num_fixed: usize,
}

/// Cardinality propagator
#[derive(Debug)]
pub struct CardPropagator {
    /// Cardinality domains for each variable
    domains: FxHashMap<SetVarId, CardDomain>,
    /// Statistics
    stats: CardStats,
}

impl CardPropagator {
    /// Create a new cardinality propagator
    pub fn new() -> Self {
        Self {
            domains: FxHashMap::default(),
            stats: CardStats::default(),
        }
    }

    /// Get or create a domain for a variable
    pub fn get_domain(&mut self, var: SetVarId) -> &mut CardDomain {
        self.domains
            .entry(var)
            .or_insert_with(CardDomain::unbounded)
    }

    /// Add a cardinality constraint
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

    /// Propagate cardinality bounds for a variable
    pub fn propagate(
        &mut self,
        var: SetVarId,
        vars: &mut [SetVar],
        constraints: &[CardConstraint],
    ) -> CardResult<()> {
        if let Some(set_var) = vars.get(var.id() as usize) {
            let (var_lower, var_upper) = set_var.cardinality_bounds();

            let domain = self.get_domain(var);

            // Update domain from variable
            if !domain.tighten_lower(var_lower)
                || !domain.tighten_upper(var_upper.unwrap_or(i64::MAX))
            {
                return Ok(()); // Already propagated
            }

            // Extract domain values to avoid borrow checker issues when mutating stats
            let domain_lower = domain.lower;
            let domain_upper = domain.upper;

            // Propagate back to variable
            if let Some(set_var) = vars.get_mut(var.id() as usize) {
                if !set_var.tighten_lower_card(domain_lower) {
                    let set_var_upper = set_var.card_bounds.1.unwrap_or(i64::MAX);
                    self.stats.num_conflicts += 1;
                    return Err(SetConflict {
                        literals: vec![],
                        reason: format!(
                            "Cardinality conflict: lower bound {} cannot be satisfied",
                            domain_lower
                        ),
                        proof_steps: vec![SetProofStep::CardConflict {
                            set: var,
                            lower: domain_lower,
                            upper: set_var_upper,
                        }],
                    });
                }

                if let Some(u) = domain_upper
                    && !set_var.tighten_upper_card(u)
                {
                    self.stats.num_conflicts += 1;
                    return Err(SetConflict {
                        literals: vec![],
                        reason: format!(
                            "Cardinality conflict: upper bound {} cannot be satisfied",
                            u
                        ),
                        proof_steps: vec![SetProofStep::CardConflict {
                            set: var,
                            lower: set_var.card_bounds.0.unwrap_or(0),
                            upper: u,
                        }],
                    });
                }

                self.stats.num_propagations += 1;
            }

            // Propagate cardinality constraints
            for constraint in constraints {
                if constraint.set == var {
                    self.add_constraint(constraint.clone())?;
                }
            }
        }

        Ok(())
    }

    /// Propagate union cardinality: |result| = |lhs ∪ rhs|
    ///
    /// max(|lhs|, |rhs|) ≤ |result| ≤ |lhs| + |rhs|
    pub fn propagate_union(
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
    pub fn propagate_intersection(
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

    /// Propagate difference cardinality: |result| = |lhs \ rhs|
    ///
    /// max(0, |lhs| - |rhs|) ≤ |result| ≤ |lhs|
    pub fn propagate_difference(
        &mut self,
        lhs: SetVarId,
        rhs: SetVarId,
        result: SetVarId,
    ) -> CardResult<()> {
        let lhs_domain = self.get_domain(lhs).clone();
        let rhs_domain = self.get_domain(rhs).clone();

        let result_upper = lhs_domain.upper;

        let result_lower = if let Some(rhs_u) = rhs_domain.upper {
            (lhs_domain.lower - rhs_u).max(0)
        } else {
            0
        };

        let result_domain = self.get_domain(result);
        if !result_domain.tighten_lower(result_lower) {
            return Err(SetConflict {
                literals: vec![],
                reason: "Difference cardinality lower bound conflict".to_string(),
                proof_steps: vec![],
            });
        }

        if let Some(u) = result_upper
            && !result_domain.tighten_upper(u)
        {
            return Err(SetConflict {
                literals: vec![],
                reason: "Difference cardinality upper bound conflict".to_string(),
                proof_steps: vec![],
            });
        }

        Ok(())
    }

    /// Propagate complement cardinality: |result| = |universe| - |set|
    pub fn propagate_complement(
        &mut self,
        set: SetVarId,
        result: SetVarId,
        universe_size: Option<i64>,
    ) -> CardResult<()> {
        if let Some(univ) = universe_size {
            let set_domain = self.get_domain(set).clone();

            let result_lower = match set_domain.upper {
                Some(u) => (univ - u).max(0),
                None => 0,
            };

            let result_upper = Some(univ - set_domain.lower);

            let result_domain = self.get_domain(result);
            if !result_domain.tighten_lower(result_lower) {
                return Err(SetConflict {
                    literals: vec![],
                    reason: "Complement cardinality lower bound conflict".to_string(),
                    proof_steps: vec![],
                });
            }

            if let Some(u) = result_upper
                && !result_domain.tighten_upper(u)
            {
                return Err(SetConflict {
                    literals: vec![],
                    reason: "Complement cardinality upper bound conflict".to_string(),
                    proof_steps: vec![],
                });
            }
        }

        Ok(())
    }

    /// Get statistics
    pub fn stats(&self) -> &CardStats {
        &self.stats
    }
}

impl Default for CardPropagator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_card_constraint_kind_check() {
        assert!(CardConstraintKind::Equal.check(5, 5));
        assert!(!CardConstraintKind::Equal.check(4, 5));

        assert!(CardConstraintKind::Le.check(4, 5));
        assert!(CardConstraintKind::Le.check(5, 5));
        assert!(!CardConstraintKind::Le.check(6, 5));

        assert!(CardConstraintKind::Ge.check(6, 5));
        assert!(CardConstraintKind::Ge.check(5, 5));
        assert!(!CardConstraintKind::Ge.check(4, 5));
    }

    #[test]
    fn test_card_constraint_bounds() {
        let (lower, upper) = CardConstraintKind::Equal.bounds(5);
        assert_eq!(lower, Some(5));
        assert_eq!(upper, Some(5));

        let (lower, upper) = CardConstraintKind::Le.bounds(10);
        assert_eq!(lower, None);
        assert_eq!(upper, Some(10));

        let (lower, upper) = CardConstraintKind::Ge.bounds(3);
        assert_eq!(lower, Some(3));
        assert_eq!(upper, None);
    }

    #[test]
    fn test_card_domain_tighten() {
        let mut domain = CardDomain::new(0, Some(10));

        assert!(domain.tighten_lower(5));
        assert_eq!(domain.lower, 5);

        assert!(domain.tighten_upper(8));
        assert_eq!(domain.upper, Some(8));

        // Try to tighten beyond limits
        assert!(!domain.tighten_lower(9)); // Would create conflict
        assert!(!domain.tighten_upper(4)); // Would create conflict
    }

    #[test]
    fn test_card_domain_singleton() {
        let domain = CardDomain::singleton(5);
        assert_eq!(domain.lower, 5);
        assert_eq!(domain.upper, Some(5));
        assert_eq!(domain.exact, Some(5));
    }

    #[test]
    fn test_card_domain_intersect() {
        let d1 = CardDomain::new(2, Some(8));
        let d2 = CardDomain::new(5, Some(10));

        let result = d1.intersect(&d2).expect("test operation should succeed");
        assert_eq!(result.lower, 5);
        assert_eq!(result.upper, Some(8));
    }

    #[test]
    fn test_card_domain_intersect_empty() {
        let d1 = CardDomain::new(8, Some(10));
        let d2 = CardDomain::new(2, Some(5));

        let result = d1.intersect(&d2);
        assert!(result.is_none()); // Empty intersection
    }

    #[test]
    fn test_card_domain_union() {
        let d1 = CardDomain::new(2, Some(8));
        let d2 = CardDomain::new(5, Some(10));

        let result = d1.union(&d2);
        assert_eq!(result.lower, 2);
        assert_eq!(result.upper, Some(10));
    }

    #[test]
    fn test_card_propagator_add_constraint() {
        let mut prop = CardPropagator::new();
        let var = SetVarId(0);

        let constraint = CardConstraint::new(var, CardConstraintKind::Le, 10, 0);
        assert!(prop.add_constraint(constraint).is_ok());

        let domain = prop.get_domain(var);
        assert_eq!(domain.upper, Some(10));
    }

    #[test]
    fn test_card_propagator_conflict() {
        let mut prop = CardPropagator::new();
        let var = SetVarId(0);

        prop.add_constraint(CardConstraint::new(var, CardConstraintKind::Ge, 10, 0))
            .expect("test operation should succeed");

        // This should conflict
        let result = prop.add_constraint(CardConstraint::new(var, CardConstraintKind::Le, 5, 0));
        assert!(result.is_err());
    }

    #[test]
    fn test_card_propagator_union() {
        let mut prop = CardPropagator::new();
        let lhs = SetVarId(0);
        let rhs = SetVarId(1);
        let result = SetVarId(2);

        // |lhs| ∈ [2, 5]
        prop.get_domain(lhs).tighten_lower(2);
        prop.get_domain(lhs).tighten_upper(5);

        // |rhs| ∈ [3, 4]
        prop.get_domain(rhs).tighten_lower(3);
        prop.get_domain(rhs).tighten_upper(4);

        prop.propagate_union(lhs, rhs, result)
            .expect("test operation should succeed");

        let result_domain = prop.get_domain(result);
        assert_eq!(result_domain.lower, 3); // max(2, 3)
        assert_eq!(result_domain.upper, Some(9)); // 5 + 4
    }

    #[test]
    fn test_card_propagator_intersection() {
        let mut prop = CardPropagator::new();
        let lhs = SetVarId(0);
        let rhs = SetVarId(1);
        let result = SetVarId(2);

        // |lhs| ∈ [2, 5]
        prop.get_domain(lhs).tighten_lower(2);
        prop.get_domain(lhs).tighten_upper(5);

        // |rhs| ∈ [3, 4]
        prop.get_domain(rhs).tighten_lower(3);
        prop.get_domain(rhs).tighten_upper(4);

        prop.propagate_intersection(lhs, rhs, result)
            .expect("test operation should succeed");

        let result_domain = prop.get_domain(result);
        assert_eq!(result_domain.upper, Some(4)); // min(5, 4)
    }
}
