//! Resolution and unit propagation proof rules.
//!
//! This module provides data structures and algorithms for resolution-based
//! SAT proofs, including binary resolution, unit propagation, and clause learning.

use std::fmt;

/// A literal in a SAT clause (positive or negative variable).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Literal(pub i32);
impl Literal {
    /// Create a positive literal.
    #[must_use]
    pub fn pos(var: u32) -> Self {
        Self(var as i32)
    }

    /// Create a negative literal.
    #[must_use]
    pub fn neg(var: u32) -> Self {
        Self(-(var as i32))
    }

    /// Get the variable ID (absolute value).
    #[must_use]
    pub fn var(self) -> u32 {
        self.0.unsigned_abs()
    }

    /// Check if the literal is positive.
    #[must_use]
    pub fn is_positive(self) -> bool {
        self.0 > 0
    }

    /// Get the negation of this literal.
    #[must_use]
    pub fn negate(self) -> Self {
        Self(-self.0)
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// A clause (disjunction of literals).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Clause {
    /// Literals in the clause.
    pub literals: Vec<Literal>,
}
impl Clause {
    /// Create a new clause.
    #[must_use]
    pub fn new(literals: Vec<Literal>) -> Self {
        Self { literals }
    }

    /// Create an empty clause (contradiction).
    #[must_use]
    pub fn empty() -> Self {
        Self {
            literals: Vec::new(),
        }
    }

    /// Check if the clause is a unit clause (single literal).
    #[must_use]
    pub fn is_unit(&self) -> bool {
        self.literals.len() == 1
    }

    /// Get the unit literal if this is a unit clause.
    #[must_use]
    pub fn unit_literal(&self) -> Option<Literal> {
        if self.is_unit() {
            Some(self.literals[0])
        } else {
            None
        }
    }

    /// Check if the clause contains a literal.
    #[must_use]
    pub fn contains(&self, lit: Literal) -> bool {
        self.literals.contains(&lit)
    }
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, lit) in self.literals.iter().enumerate() {
            if i > 0 {
                write!(f, " ∨ ")?;
            }
            write!(f, "{}", lit)?;
        }
        write!(f, ")")
    }
}

#[cfg(test)]
mod tests;
