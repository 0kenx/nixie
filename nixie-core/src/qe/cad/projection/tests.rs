//! `tests`: tests for `projection`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_engine_creation() {
    let vars = vec![0, 1, 2];
    let engine = ProjectionEngine::default_config(vars);
    assert_eq!(engine.stats().polynomials_projected, 0);
}

#[test]
fn test_projection_operator_variants() {
    assert_ne!(ProjectionOperator::Collins, ProjectionOperator::McCallum);
    assert_ne!(ProjectionOperator::McCallum, ProjectionOperator::Brown);
}

#[test]
fn test_default_config() {
    let config = ProjectionConfig::default();
    assert_eq!(config.operator, ProjectionOperator::McCallum);
    assert!(config.early_termination);
    assert!(config.enable_caching);
}

#[test]
fn test_projection_level() {
    let level = ProjectionLevel {
        variable: 0,
        projected_polys: Vec::new(),
        input_count: 5,
        output_count: 10,
    };

    assert_eq!(level.variable, 0);
    assert_eq!(level.input_count, 5);
    assert_eq!(level.output_count, 10);
}

#[test]
fn test_stats() {
    let mut engine = ProjectionEngine::default();
    engine.stats.polynomials_projected = 42;

    assert_eq!(engine.stats().polynomials_projected, 42);

    engine.reset_stats();
    assert_eq!(engine.stats().polynomials_projected, 0);
}

#[test]
fn test_clear_cache() {
    let mut engine = ProjectionEngine::default();
    engine.cache.insert((0, 1));

    assert!(!engine.cache.is_empty());

    engine.clear_cache();
    assert!(engine.cache.is_empty());
}
