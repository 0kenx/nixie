//! `tests`: tests for `minimizer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_sat::Var;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_minimizer_creation() {
    let minimizer = ConflictMinimizer::new();
    assert_eq!(minimizer.stats().conflicts_minimized, 0);
}

#[test]
fn test_minimizer_config() {
    let config = MinimizerConfig {
        recursive: false,
        binary_resolution: false,
        max_depth: 50,
        use_stamping: false,
    };
    let minimizer = ConflictMinimizer::with_config(config);
    assert!(!minimizer.config.recursive);
}

#[test]
fn test_minimize_trivial() {
    let mut minimizer = ConflictMinimizer::new();
    let conflict = vec![lit(0, true), lit(1, false), lit(2, true)];

    let minimized = minimizer.minimize(&conflict);

    // Without implication graph, no literals should be removed
    assert_eq!(minimized.len(), conflict.len());
    assert_eq!(minimizer.stats().conflicts_minimized, 1);
}

#[test]
fn test_stats_update() {
    let mut minimizer = ConflictMinimizer::new();

    minimizer.minimize(&[lit(0, true), lit(1, false)]);
    minimizer.minimize(&[lit(2, true), lit(3, false), lit(4, true)]);

    assert_eq!(minimizer.stats().conflicts_minimized, 2);
}
