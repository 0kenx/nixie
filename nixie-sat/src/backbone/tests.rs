//! `tests`: tests for `backbone`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_backbone_detector_creation() {
    let detector = BackboneDetector::new();
    assert_eq!(detector.size(), 0);
    assert!(detector.is_empty());
}

#[test]
fn test_add_backbone() {
    let mut detector = BackboneDetector::new();
    let lit = Lit::pos(Var::new(0));

    assert!(!detector.is_backbone(lit));
    detector.add_backbone(lit);
    assert!(detector.is_backbone(lit));
    assert_eq!(detector.size(), 1);
}

#[test]
fn test_remove_backbone() {
    let mut detector = BackboneDetector::new();
    let lit = Lit::pos(Var::new(0));

    detector.add_backbone(lit);
    assert_eq!(detector.size(), 1);

    detector.remove_backbone(lit);
    assert_eq!(detector.size(), 0);
    assert!(!detector.is_backbone(lit));
}

#[test]
fn test_detect_iterative() {
    let mut detector = BackboneDetector::new();
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // Simulate: a is backbone (formula UNSAT with ~a), b is not
    let is_sat = |lit: Lit| -> bool {
        lit != !a // UNSAT only when testing ~a
    };

    detector.detect_iterative(&[a, b], is_sat);

    assert!(detector.is_backbone(a));
    assert!(!detector.is_backbone(b));
    assert_eq!(detector.size(), 1);
}

#[test]
fn test_compute_rotatable() {
    let mut detector = BackboneDetector::new();
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    detector.add_backbone(a);

    let rotatable = detector.compute_rotatable(&[a, b, c]);

    assert!(!rotatable.contains(&a));
    assert!(rotatable.contains(&b));
    assert!(rotatable.contains(&c));
}

#[test]
fn test_backbone_filter() {
    let mut filter = BackboneFilter::new();
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    filter.detector_mut().add_backbone(a);

    let filtered = filter.filter(&[c, b, a]);

    // Should prioritize backbone (a) first
    assert_eq!(filtered[0], a);
}

#[test]
fn test_statistics() {
    let mut detector = BackboneDetector::new();
    detector.add_backbone(Lit::pos(Var::new(0)));
    detector.add_backbone(Lit::neg(Var::new(1)));

    let stats = detector.stats();
    assert_eq!(stats.backbone_size, 2);
    assert_eq!(stats.positive_lits, 1);
    assert_eq!(stats.negative_lits, 1);
}

#[test]
fn test_algorithm_selection() {
    let mut detector = BackboneDetector::with_algorithm(BackboneAlgorithm::BinarySearch);
    assert_eq!(detector.algorithm(), BackboneAlgorithm::BinarySearch);

    detector.set_algorithm(BackboneAlgorithm::Iterative);
    assert_eq!(detector.algorithm(), BackboneAlgorithm::Iterative);
}

#[test]
fn test_clear() {
    let mut detector = BackboneDetector::new();
    detector.add_backbone(Lit::pos(Var::new(0)));
    assert!(!detector.is_empty());

    detector.clear();
    assert!(detector.is_empty());
    assert_eq!(detector.stats().backbone_size, 0);
}
