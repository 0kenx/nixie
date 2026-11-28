//! `tests`: tests for `metadata`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_metadata_creation() {
    let meta = ProofMetadata::new()
        .with_priority(Priority::High)
        .with_difficulty(Difficulty::Hard)
        .with_strategy(Strategy::Resolution)
        .with_tag("important")
        .with_description("Critical proof step");

    assert_eq!(meta.priority(), Priority::High);
    assert_eq!(meta.difficulty(), Difficulty::Hard);
    assert!(meta.has_strategy(Strategy::Resolution));
    assert!(meta.has_tag("important"));
    assert_eq!(meta.description(), Some("Critical proof step"));
}

#[test]
fn test_metadata_attributes() {
    let meta = ProofMetadata::new()
        .with_attribute("author", "Alice")
        .with_attribute("timestamp", "2024-01-01");

    assert_eq!(meta.get_attribute("author"), Some("Alice"));
    assert_eq!(meta.get_attribute("timestamp"), Some("2024-01-01"));
    assert_eq!(meta.get_attribute("nonexistent"), None);
}

#[test]
fn test_metadata_mutation() {
    let mut meta = ProofMetadata::new();
    meta.set_priority(Priority::VeryHigh);
    meta.set_difficulty(Difficulty::Trivial);
    meta.add_strategy(Strategy::Simplify);
    meta.add_tag("automated");

    assert_eq!(meta.priority(), Priority::VeryHigh);
    assert_eq!(meta.difficulty(), Difficulty::Trivial);
    assert!(meta.has_strategy(Strategy::Simplify));
    assert!(meta.has_tag("automated"));
}

#[test]
fn test_metadata_removal() {
    let mut meta = ProofMetadata::new().with_tag("temp").with_tag("keep");

    assert!(meta.remove_tag("temp"));
    assert!(!meta.has_tag("temp"));
    assert!(meta.has_tag("keep"));
    assert!(!meta.remove_tag("nonexistent"));
}

#[test]
fn test_priority_ordering() {
    assert!(Priority::VeryHigh > Priority::High);
    assert!(Priority::High > Priority::Normal);
    assert!(Priority::Normal > Priority::Low);
    assert!(Priority::Low > Priority::VeryLow);
}

#[test]
fn test_difficulty_ordering() {
    assert!(Difficulty::VeryHard > Difficulty::Hard);
    assert!(Difficulty::Hard > Difficulty::Medium);
    assert!(Difficulty::Medium > Difficulty::Easy);
    assert!(Difficulty::Easy > Difficulty::Trivial);
}

#[test]
fn test_metadata_clear() {
    let mut meta = ProofMetadata::new()
        .with_priority(Priority::High)
        .with_tag("test");

    meta.clear();
    assert_eq!(meta.priority(), Priority::Normal);
    assert!(!meta.has_tag("test"));
}

#[test]
fn test_strategy_display() {
    assert_eq!(Strategy::CaseSplit.to_string(), "case-split");
    assert_eq!(Strategy::Resolution.to_string(), "resolution");
    assert_eq!(Strategy::Quantifier.to_string(), "quantifier");
}

#[test]
fn test_multiple_strategies() {
    let meta = ProofMetadata::new()
        .with_strategy(Strategy::Resolution)
        .with_strategy(Strategy::Theory);

    assert_eq!(meta.strategies().len(), 2);
    assert!(meta.has_strategy(Strategy::Resolution));
    assert!(meta.has_strategy(Strategy::Theory));
    assert!(!meta.has_strategy(Strategy::Induction));
}

#[test]
fn test_duplicate_tag_prevention() {
    let mut meta = ProofMetadata::new();
    meta.add_tag("unique");
    meta.add_tag("unique");

    assert_eq!(meta.tags().len(), 1);
}
