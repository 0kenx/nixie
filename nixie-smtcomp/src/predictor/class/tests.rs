//! `tests`: tests for `class`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_class_boundaries() {
    assert_eq!(
        DifficultyClass::from_runtime_seconds(0.0),
        DifficultyClass::Trivial
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(0.05),
        DifficultyClass::Trivial
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(0.1),
        DifficultyClass::Easy
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(0.5),
        DifficultyClass::Easy
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(1.0),
        DifficultyClass::Medium
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(5.0),
        DifficultyClass::Medium
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(10.0),
        DifficultyClass::Hard
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(30.0),
        DifficultyClass::Hard
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(60.0),
        DifficultyClass::VeryHard
    );
    assert_eq!(
        DifficultyClass::from_runtime_seconds(120.0),
        DifficultyClass::VeryHard
    );
}

#[test]
fn test_ordering() {
    assert!(DifficultyClass::Trivial < DifficultyClass::Easy);
    assert!(DifficultyClass::Easy < DifficultyClass::Medium);
    assert!(DifficultyClass::Medium < DifficultyClass::Hard);
    assert!(DifficultyClass::Hard < DifficultyClass::VeryHard);
}

#[test]
fn test_labels() {
    assert_eq!(DifficultyClass::Trivial.label(), "trivial");
    assert_eq!(DifficultyClass::VeryHard.label(), "very_hard");
}

#[test]
fn test_upper_bound() {
    assert_eq!(DifficultyClass::Trivial.upper_bound_seconds(), Some(0.1));
    assert_eq!(DifficultyClass::VeryHard.upper_bound_seconds(), None);
}
