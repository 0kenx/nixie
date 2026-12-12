//! Character-level String Operations
//!
//! This module implements fine-grained character operations for string theory solving:
//! - Character-at-position (`str.at`, `str.nth`)
//! - Character code operations (`str.to_code`, `str.from_code`)
//! - Character range constraints
//! - Character class membership
//! - ASCII/Unicode character classification

#[cfg(test)]
#[cfg(any(test, feature = "std"))]
use crate::prelude::*;
use nixie_core::ast::TermId;

/// Represents a character at a specific position in a string
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CharAt {
    /// The string variable
    pub string: TermId,
    /// The position (index) in the string
    pub position: TermId,
    /// The resulting character
    pub character: TermId,
}

/// Character code point (Unicode scalar value)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[cfg(test)]
pub(crate) struct CodePoint(pub u32);

#[cfg(test)]
impl CodePoint {
    /// Create a new code point, validating it's a valid Unicode scalar
    #[cfg(test)]
    pub fn new(value: u32) -> Option<Self> {
        if value <= 0x10FFFF && !(0xD800..=0xDFFF).contains(&value) {
            Some(CodePoint(value))
        } else {
            None
        }
    }

    /// ASCII range check
    #[cfg(test)]
    pub fn is_ascii(&self) -> bool {
        self.0 <= 0x7F
    }

    /// Check if alphanumeric
    #[cfg(test)]
    pub fn is_alphanumeric(&self) -> bool {
        matches!(self.0, 0x30..=0x39 | 0x41..=0x5A | 0x61..=0x7A)
    }

    /// Check if digit
    #[cfg(test)]
    pub fn is_digit(&self) -> bool {
        matches!(self.0, 0x30..=0x39)
    }

    /// Check if alphabetic
    #[cfg(test)]
    pub fn is_alphabetic(&self) -> bool {
        matches!(self.0, 0x41..=0x5A | 0x61..=0x7A)
    }
}

/// Character class for pattern matching
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum CharClass {
    /// Single character
    Single(CodePoint),
    /// Range of characters [start, end] inclusive
    Range(CodePoint, CodePoint),
    /// Predefined class (digit, alpha, whitespace, etc.)
    Predefined(PredefinedClass),
    /// Negation of a class
    Negated(Box<CharClass>),
}

/// Predefined character classes
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg(test)]
pub(crate) enum PredefinedClass {
    /// Digits [0-9]
    Digit,
    /// Letters [A-Za-z]
    Alpha,
}

#[cfg(test)]
impl CharClass {
    /// Check if a code point matches this character class
    #[cfg(test)]
    pub fn matches(&self, cp: CodePoint) -> bool {
        match self {
            CharClass::Single(c) => *c == cp,
            CharClass::Range(start, end) => cp >= *start && cp <= *end,
            CharClass::Predefined(cls) => cls.matches(cp),
            CharClass::Negated(inner) => !inner.matches(cp),
        }
    }

    /// Simplify the character class by normalizing structure
    #[cfg(test)]
    pub fn simplify(&self) -> CharClass {
        match self {
            CharClass::Negated(inner) => {
                if let CharClass::Negated(inner2) = inner.as_ref() {
                    // Double negation
                    inner2.simplify()
                } else {
                    CharClass::Negated(Box::new(inner.simplify()))
                }
            }
            other => other.clone(),
        }
    }
}

#[cfg(test)]
impl PredefinedClass {
    /// Check if a code point matches this predefined class
    #[cfg(test)]
    pub fn matches(&self, cp: CodePoint) -> bool {
        match self {
            PredefinedClass::Digit => cp.is_digit(),
            PredefinedClass::Alpha => cp.is_alphabetic(),
        }
    }
}

#[cfg(test)]
mod tests;
