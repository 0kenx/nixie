//! Proof node metadata and annotations.
//!
//! This module provides a flexible metadata system for annotating proof nodes
//! with additional information useful for proof search, analysis, and debugging.

#[cfg(test)] // `attributes` is the tests' alone
use rustc_hash::FxHashMap;
use std::fmt;

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

/// Priority level for proof nodes (for proof search guidance).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum Priority {
    /// Lowest priority
    VeryLow,
    /// Low priority
    Low,
    /// Normal priority (default)
    #[default]
    Normal,
    /// High priority
    High,
    /// Highest priority
    VeryHigh,
}

impl fmt::Display for Priority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Priority::VeryLow => write!(f, "very-low"),
            Priority::Low => write!(f, "low"),
            Priority::Normal => write!(f, "normal"),
            Priority::High => write!(f, "high"),
            Priority::VeryHigh => write!(f, "very-high"),
        }
    }
}

/// Difficulty estimate for proof steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum Difficulty {
    /// Trivial step (e.g., axiom, reflexivity)
    Trivial,
    /// Easy step (e.g., simple resolution)
    Easy,
    /// Medium difficulty
    #[default]
    Medium,
    /// Hard step (e.g., complex theory reasoning)
    Hard,
    /// Very hard step (e.g., quantifier instantiation)
    VeryHard,
}

impl fmt::Display for Difficulty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Difficulty::Trivial => write!(f, "trivial"),
            Difficulty::Easy => write!(f, "easy"),
            Difficulty::Medium => write!(f, "medium"),
            Difficulty::Hard => write!(f, "hard"),
            Difficulty::VeryHard => write!(f, "very-hard"),
        }
    }
}

/// Strategy hint for proof search.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub enum Strategy {
    /// Case splitting
    CaseSplit,
    /// Induction
    Induction,
    /// Contradiction
    Contradiction,
    /// Resolution-based
    Resolution,
    /// Theory reasoning
    Theory,
    /// Quantifier instantiation
    Quantifier,
    /// Rewriting
    Rewrite,
    /// Simplification
    Simplify,
}

impl fmt::Display for Strategy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Strategy::CaseSplit => write!(f, "case-split"),
            Strategy::Induction => write!(f, "induction"),
            Strategy::Contradiction => write!(f, "contradiction"),
            Strategy::Resolution => write!(f, "resolution"),
            Strategy::Theory => write!(f, "theory"),
            Strategy::Quantifier => write!(f, "quantifier"),
            Strategy::Rewrite => write!(f, "rewrite"),
            Strategy::Simplify => write!(f, "simplify"),
        }
    }
}

/// Metadata attached to a proof node.  Its fields are read by the crate's
/// tests alone: a build without them keeps an empty shell, which `Proof`'s
/// serde form skips.
#[derive(Debug, Clone, Default)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub(crate) struct ProofMetadata {
    /// Priority level
    #[cfg(test)] // read by the tests alone
    priority: Priority,
    /// Difficulty estimate
    #[cfg(test)] // read by the tests alone
    difficulty: Difficulty,
    /// Strategy hints
    #[cfg(test)] // read by the tests alone
    strategies: Vec<Strategy>,
    /// User-defined tags
    #[cfg(test)] // read by the tests alone
    tags: Vec<String>,
    /// Custom key-value attributes
    #[cfg(test)] // read by the tests alone
    attributes: FxHashMap<String, String>,
    /// Optional description
    #[cfg(test)] // read by the tests alone
    description: Option<String>,
}

impl ProofMetadata {
    /// Create new empty metadata.
    #[must_use]
    #[cfg(test)]
    pub fn new() -> Self {
        Self::default()
    }

    /// Set priority level.
    #[cfg(test)]
    pub fn with_priority(mut self, priority: Priority) -> Self {
        self.priority = priority;
        self
    }

    /// Set difficulty estimate.
    #[cfg(test)]
    pub fn with_difficulty(mut self, difficulty: Difficulty) -> Self {
        self.difficulty = difficulty;
        self
    }

    /// Add a strategy hint.
    #[cfg(test)]
    pub fn with_strategy(mut self, strategy: Strategy) -> Self {
        self.strategies.push(strategy);
        self
    }

    /// Add a tag.
    #[cfg(test)]
    pub(crate) fn with_tag(mut self, tag: impl Into<String>) -> Self {
        self.tags.push(tag.into());
        self
    }

    /// Set description.
    #[cfg(test)]
    pub fn with_description(mut self, description: impl Into<String>) -> Self {
        self.description = Some(description.into());
        self
    }

    /// Add a custom attribute.
    #[cfg(test)]
    pub(crate) fn with_attribute(
        mut self,
        key: impl Into<String>,
        value: impl Into<String>,
    ) -> Self {
        self.attributes.insert(key.into(), value.into());
        self
    }

    /// Get priority level.
    #[must_use]
    #[cfg(test)]
    pub fn priority(&self) -> Priority {
        self.priority
    }

    /// Get difficulty estimate.
    #[must_use]
    #[cfg(test)]
    pub fn difficulty(&self) -> Difficulty {
        self.difficulty
    }

    /// Get strategy hints.
    #[must_use]
    #[cfg(test)]
    pub fn strategies(&self) -> &[Strategy] {
        &self.strategies
    }

    /// Get tags.
    #[must_use]
    #[cfg(test)]
    pub fn tags(&self) -> &[String] {
        &self.tags
    }

    /// Get description.
    #[must_use]
    #[cfg(test)]
    pub fn description(&self) -> Option<&str> {
        self.description.as_deref()
    }

    /// Get custom attribute.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn get_attribute(&self, key: &str) -> Option<&str> {
        self.attributes.get(key).map(|s| s.as_str())
    }

    /// Check if has tag.
    #[must_use]
    #[cfg(test)]
    pub fn has_tag(&self, tag: &str) -> bool {
        self.tags.iter().any(|t| t == tag)
    }

    /// Check if has strategy.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn has_strategy(&self, strategy: Strategy) -> bool {
        self.strategies.contains(&strategy)
    }

    /// Set priority (mutable).
    #[cfg(test)]
    pub(crate) fn set_priority(&mut self, priority: Priority) {
        self.priority = priority;
    }

    /// Set difficulty (mutable).
    #[cfg(test)]
    pub(crate) fn set_difficulty(&mut self, difficulty: Difficulty) {
        self.difficulty = difficulty;
    }

    /// Add strategy (mutable).
    #[cfg(test)]
    pub(crate) fn add_strategy(&mut self, strategy: Strategy) {
        if !self.strategies.contains(&strategy) {
            self.strategies.push(strategy);
        }
    }

    /// Add tag (mutable).
    #[cfg(test)]
    pub fn add_tag(&mut self, tag: impl Into<String>) {
        let tag = tag.into();
        if !self.tags.contains(&tag) {
            self.tags.push(tag);
        }
    }

    /// Remove tag.
    #[cfg(test)]
    pub(crate) fn remove_tag(&mut self, tag: &str) -> bool {
        if let Some(pos) = self.tags.iter().position(|t| t == tag) {
            self.tags.remove(pos);
            true
        } else {
            false
        }
    }

    /// Clear all metadata.
    #[cfg(test)]
    pub fn clear(&mut self) {
        self.priority = Priority::default();
        self.difficulty = Difficulty::default();
        self.strategies.clear();
        self.tags.clear();
        self.attributes.clear();
        self.description = None;
    }
}

#[cfg(test)]
mod tests;
