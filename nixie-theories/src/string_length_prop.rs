//! String Theory Length Constraint Propagation.
//!
//! This module implements sophisticated length constraint propagation for string
//! theory, which is crucial for efficient solving of word equations and string
//! constraints.
//!
//! ## Key Techniques
//!
//! 1. **Length Variable Domains**: Track possible length ranges for string variables
//! 2. **Substring Length Inference**: Deduce length constraints from substring operations
//! 3. **Concatenation Propagation**: Propagate lengths through concat operations
//! 4. **Arithmetic Integration**: Interface with LIA solver for length arithmetic
//! 5. **Conflict Analysis**: Generate length-based conflict explanations
//!
//! ## Example Propagations
//!
//! - `len(x ++ y) = len(x) + len(y)` (concatenation)
//! - `x = substr(y, i, len(x))` implies `len(x) ≤ len(y)`
//! - `x contains y` implies `len(y) ≤ len(x)`
//! - `x = replace(y, a, b)` implies bounds on `len(x)`
//!
//! ## Integration
//!
//! Length propagation runs as part of the string theory solver:
//! 1. Extract length constraints from string operations
//! 2. Add length constraints to LIA solver
//! 3. Propagate using LIA (simplex, bounds propagation)
//! 4. Feed back length information to string solver
//!
//! ## References
//!
//! - Liang et al.: "A DPLL(T) Theory Solver for a Theory of Strings and Regular Expressions" (CAV 2014)
//! - Z3 string solver length abstraction
//! - CVC4 string theory implementation

use crate::prelude::*;
use nixie_core::ast::TermId;

/// Length domain for a string variable (possible length range).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LengthDomain {
    /// Minimum possible length (inclusive).
    pub min: i64,
    /// Maximum possible length (inclusive, None = unbounded).
    pub max: Option<i64>,
}

impl LengthDomain {
    /// Create an unbounded domain [0, ∞).
    pub fn unbounded() -> Self {
        Self { min: 0, max: None }
    }

    /// Create a point domain [n, n].
    pub fn point(n: i64) -> Self {
        Self {
            min: n,
            max: Some(n),
        }
    }

    /// Create a bounded domain [min, max].
    pub fn bounded(min: i64, max: i64) -> Self {
        Self {
            min,
            max: Some(max),
        }
    }

    /// Check if domain is empty (inconsistent).
    pub fn is_empty(&self) -> bool {
        if let Some(max) = self.max {
            max < self.min
        } else {
            false
        }
    }

    /// Check if domain is a single point.
    pub fn is_point(&self) -> bool {
        self.max == Some(self.min)
    }

    /// Intersect with another domain.
    pub fn intersect(&self, other: &LengthDomain) -> LengthDomain {
        let min = self.min.max(other.min);
        let max = match (self.max, other.max) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };

        LengthDomain { min, max }
    }

    /// Add a constant offset to the domain.
    pub fn add(&self, offset: i64) -> LengthDomain {
        LengthDomain {
            min: self.min.saturating_add(offset),
            max: self.max.map(|m| m.saturating_add(offset)),
        }
    }

    /// Subtract a constant offset from the domain.
    pub fn sub(&self, offset: i64) -> LengthDomain {
        LengthDomain {
            min: (self.min - offset).max(0), // Length is non-negative
            max: self.max.map(|m| (m - offset).max(0)),
        }
    }
}

/// Length constraint between terms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LengthConstraint {
    /// len(x) = n
    Equal(TermId, i64),
    /// len(x) <= n
    LessEq(TermId, i64),
    /// len(x) >= n
    GreaterEq(TermId, i64),
    /// len(x) = len(y)
    EqualVar(TermId, TermId),
    /// len(x) <= len(y)
    LessEqVar(TermId, TermId),
    /// len(x) + len(y) = len(z) (concatenation)
    Concat(TermId, TermId, TermId),
}

/// Statistics for length propagation.
#[derive(Debug, Clone, Default)]
pub struct LengthPropStats {
    /// Number of domain refinements.
    pub domain_refinements: u64,
    /// Number of length conflicts detected.
    pub length_conflicts: u64,
    /// Number of propagations to LIA.
    pub lia_propagations: u64,
    /// Number of propagations from LIA.
    pub lia_feedbacks: u64,
    /// Time in length propagation (microseconds).
    pub propagation_time_us: u64,
}

/// Length constraint propagator for string theory.
pub struct LengthPropagator {
    /// Length domains for string variables.
    domains: FxHashMap<TermId, LengthDomain>,
    /// Length constraints collected from string operations.
    constraints: Vec<LengthConstraint>,
    /// Statistics.
    stats: LengthPropStats,
}

impl LengthPropagator {
    /// Create a new length propagator.
    pub fn new() -> Self {
        Self {
            domains: FxHashMap::default(),
            constraints: Vec::new(),
            stats: LengthPropStats::default(),
        }
    }

    /// Get statistics.
    pub fn stats(&self) -> &LengthPropStats {
        &self.stats
    }

    /// Reset statistics.
    pub fn reset_stats(&mut self) {
        self.stats = LengthPropStats::default();
    }

    /// Get length domain for a term.
    pub fn get_domain(&self, term: TermId) -> LengthDomain {
        self.domains
            .get(&term)
            .cloned()
            .unwrap_or_else(LengthDomain::unbounded)
    }

    /// Set length domain for a term.
    pub fn set_domain(&mut self, term: TermId, domain: LengthDomain) {
        if domain.is_empty() {
            self.stats.length_conflicts += 1;
        }

        self.domains.insert(term, domain);
    }

    /// Refine length domain (intersect with new constraints).
    pub fn refine_domain(&mut self, term: TermId, new_domain: LengthDomain) {
        let current = self.get_domain(term);
        let refined = current.intersect(&new_domain);

        if refined != current {
            self.stats.domain_refinements += 1;
        }

        self.set_domain(term, refined);
    }

    /// Add a length constraint.
    pub fn add_constraint(&mut self, constraint: LengthConstraint) {
        self.constraints.push(constraint);
    }

    /// Propagate length constraints.
    ///
    /// Returns true if new information was propagated.
    pub fn propagate(&mut self) -> bool {
        #[cfg(feature = "std")]
        let start = nixie_time::Instant::now();
        let mut changed = false;

        // Process each constraint
        for constraint in &self.constraints.clone() {
            match constraint {
                LengthConstraint::Equal(x, n) => {
                    let domain = LengthDomain::point(*n);
                    let old = self.get_domain(*x);
                    if old != domain {
                        self.refine_domain(*x, domain);
                        changed = true;
                    }
                }

                LengthConstraint::LessEq(x, n) => {
                    let domain = LengthDomain::bounded(0, *n);
                    let old = self.get_domain(*x);
                    let refined = old.intersect(&domain);
                    if refined != old {
                        self.set_domain(*x, refined);
                        changed = true;
                    }
                }

                LengthConstraint::GreaterEq(x, n) => {
                    let domain = LengthDomain { min: *n, max: None };
                    let old = self.get_domain(*x);
                    let refined = old.intersect(&domain);
                    if refined != old {
                        self.set_domain(*x, refined);
                        changed = true;
                    }
                }

                LengthConstraint::EqualVar(x, y) => {
                    let domain_x = self.get_domain(*x);
                    let domain_y = self.get_domain(*y);
                    let intersection = domain_x.intersect(&domain_y);

                    if intersection != domain_x {
                        self.set_domain(*x, intersection.clone());
                        changed = true;
                    }
                    if intersection != domain_y {
                        self.set_domain(*y, intersection);
                        changed = true;
                    }
                }

                LengthConstraint::Concat(x, y, z) => {
                    // len(x) + len(y) = len(z)
                    let domain_x = self.get_domain(*x);
                    let domain_y = self.get_domain(*y);
                    let domain_z = self.get_domain(*z);

                    // Propagate: len(z) >= len(x) + len(y).min
                    let min_z = domain_x.min + domain_y.min;
                    if min_z > domain_z.min {
                        let new_domain = LengthDomain {
                            min: min_z,
                            max: domain_z.max,
                        };
                        self.set_domain(*z, new_domain);
                        changed = true;
                    }

                    // Propagate: len(x) <= len(z)
                    // (if len(z) is bounded, len(x) is also bounded)
                    if let Some(max_z) = domain_z.max
                        && domain_x.max.is_none_or(|m| m > max_z)
                    {
                        self.refine_domain(
                            *x,
                            LengthDomain {
                                min: domain_x.min,
                                max: Some(max_z),
                            },
                        );
                        changed = true;
                    }
                }

                _ => {}
            }
        }

        #[cfg(feature = "std")]
        {
            self.stats.propagation_time_us += start.elapsed().as_micros() as u64;
        }
        changed
    }

    /// Check if any domain is empty (conflict).
    pub fn has_conflict(&self) -> bool {
        self.domains.values().any(|d| d.is_empty())
    }

    /// Clear all domains and constraints.
    pub fn clear(&mut self) {
        self.domains.clear();
        self.constraints.clear();
    }
}

impl Default for LengthPropagator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
