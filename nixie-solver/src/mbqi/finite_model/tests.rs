//! `tests`: tests for `finite_model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn an_unevaluated_quantifier_is_not_a_model() {
    let mut manager = TermManager::new();
    let body = manager.mk_false();
    let quantifier = QuantifiedFormula::new(body, smallvec::SmallVec::new(), body, true);
    let result =
        FiniteModelFinder::new().find_model(&[quantifier], &FxHashMap::default(), &mut manager);
    assert!(matches!(result, Err(FinderError::Uncertified)));
}

#[test]
fn test_universe_size_creation() {
    let size = UniverseSize::new(5);
    assert_eq!(size.size(), 5);
}

#[test]
fn test_universe_size_trivial() {
    assert!(UniverseSize::new(0).is_trivial());
    assert!(UniverseSize::new(1).is_trivial());
    assert!(!UniverseSize::new(2).is_trivial());
}

#[test]
fn test_universe_size_next() {
    let size = UniverseSize::new(3);
    assert_eq!(size.next().size(), 4);
}

#[test]
fn test_universe_size_assignments() {
    let size = UniverseSize::new(2);
    assert_eq!(size.total_assignments(3), 8); // 2^3
}

#[test]
fn test_universe_size_display() {
    let size = UniverseSize::new(5);
    assert_eq!(format!("{}", size), "|U|=5");
}

#[test]
fn test_finite_model_creation() {
    let model = CompletedModel::new();
    let finite = FiniteModel::new(model);
    assert_eq!(finite.total_elements, 0);
}

#[test]
fn test_finite_model_finder_creation() {
    let finder = FiniteModelFinder::new();
    assert_eq!(finder.min_size.size(), 1);
    assert_eq!(finder.max_size.size(), 8);
}

#[test]
fn test_finite_model_finder_with_bounds() {
    let finder = FiniteModelFinder::with_bounds(2, 10);
    assert_eq!(finder.min_size.size(), 2);
    assert_eq!(finder.max_size.size(), 10);
}

#[test]
fn test_symmetry_breaker_creation() {
    let breaker = SymmetryBreaker::new();
    assert_eq!(breaker.strategy, SymmetryStrategy::LeastNumber);
}

#[test]
fn test_symmetry_breaker_with_strategy() {
    let breaker = SymmetryBreaker::with_strategy(SymmetryStrategy::OrderConstraints);
    assert_eq!(breaker.strategy, SymmetryStrategy::OrderConstraints);
}

#[test]
fn test_symmetry_strategy_equality() {
    assert_eq!(SymmetryStrategy::None, SymmetryStrategy::None);
    assert_ne!(SymmetryStrategy::None, SymmetryStrategy::LeastNumber);
}

#[test]
fn test_finder_error_display() {
    let err = FinderError::UnsatAtBound;
    assert!(format!("{}", err).contains("Unsatisfiable"));
}
