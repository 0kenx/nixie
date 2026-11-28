//! `tests`: tests for `allsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::Solver;

#[test]
fn test_enumerate_simple() {
    let mut solver = Solver::new();
    // Formula: x1 ∨ x2
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);

    let models = AllSatEnumerator::enumerate_all(&mut solver, 2);
    // Should find 3 models: {x1}, {x2}, {x1, x2}
    // (plus variations with negative literals)
    assert!(!models.is_empty());
}

#[test]
fn test_enumerate_unsat() {
    let mut solver = Solver::new();
    // Contradictory clauses
    solver.add_clause([Lit::pos(Var(0))]);
    solver.add_clause([Lit::neg(Var(0))]);

    let mut enumerator = AllSatEnumerator::new(EnumerationConfig::all());
    let result = enumerator.enumerate(&mut solver, 1);

    assert!(matches!(result, EnumerationResult::Unsat));
    assert_eq!(result.count(), 0);
}

#[test]
fn test_enumerate_limited() {
    let mut solver = Solver::new();
    // Formula that has multiple solutions: x1 ∨ x2
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);

    let models = AllSatEnumerator::enumerate_limited(&mut solver, 2, 2);
    assert!(models.len() <= 2);
}

#[test]
fn test_enumerate_single_var() {
    let mut solver = Solver::new();
    // No constraints - x1 can be true or false
    // Actually, with no constraints, everything is a model
    // Add a trivial tautology to make it non-trivial
    solver.add_clause([Lit::pos(Var(0)), Lit::neg(Var(0))]);

    let models = AllSatEnumerator::enumerate_all(&mut solver, 1);
    // With a tautology, we should find models (any assignment works)
    // But in practice, the solver might find multiple assignments
    assert!(!models.is_empty());
}

#[test]
fn test_count_models() {
    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);

    let count = AllSatEnumerator::count_models(&mut solver, 2, Some(5));
    assert!(count >= 1);
    assert!(count <= 5);
}

#[test]
fn test_enumerator_stats() {
    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0))]);

    let mut enumerator = AllSatEnumerator::new(EnumerationConfig::limited(10));
    enumerator.enumerate(&mut solver, 1);

    let stats = enumerator.stats();
    assert!(stats.models_found >= 1);
    assert!(stats.solver_calls >= 1);
    assert_eq!(stats.models_found, stats.blocking_clauses);
}

#[test]
fn test_projected_enumeration() {
    let mut solver = Solver::new();
    // Formula: x1 ∧ (x2 ∨ x3)
    solver.add_clause([Lit::pos(Var(0))]);
    solver.add_clause([Lit::pos(Var(1)), Lit::pos(Var(2))]);

    // Project onto x1 and x2 only
    let mut project_vars = HashSet::new();
    project_vars.insert(Var(0));
    project_vars.insert(Var(1));

    let models = AllSatEnumerator::enumerate_projected(&mut solver, 3, project_vars);
    // Should find models with x1=true and different x2 values
    assert!(!models.is_empty());

    // All models should only contain x1 and x2
    for model in &models {
        for lit in model {
            assert!(lit.var() == Var(0) || lit.var() == Var(1));
        }
    }
}

#[test]
fn test_blocking_clause_creation() {
    let enumerator = AllSatEnumerator::new(EnumerationConfig::all());
    let model = vec![Lit::pos(Var(0)), Lit::neg(Var(1)), Lit::pos(Var(2))];

    let blocking = enumerator.create_blocking_clause(&model);

    // Blocking clause should be: ¬x1 ∨ x2 ∨ ¬x3
    assert_eq!(blocking.len(), 3);
    assert!(blocking.contains(&Lit::neg(Var(0))));
    assert!(blocking.contains(&Lit::pos(Var(1))));
    assert!(blocking.contains(&Lit::neg(Var(2))));
}

#[test]
fn test_enumeration_result_methods() {
    let models = vec![vec![Lit::pos(Var(0))], vec![Lit::neg(Var(0))]];
    let result = EnumerationResult::Complete(models.clone());

    assert!(result.is_complete());
    assert_eq!(result.count(), 2);
    assert_eq!(result.models().len(), 2);

    let unsat = EnumerationResult::Unsat;
    assert_eq!(unsat.count(), 0);
    assert!(unsat.models().is_empty());
}

#[test]
fn test_config_builders() {
    let config = EnumerationConfig::all();
    assert!(config.max_models.is_none());

    let config = EnumerationConfig::limited(10);
    assert_eq!(config.max_models, Some(10));

    let mut vars = HashSet::new();
    vars.insert(Var(0));
    let config = EnumerationConfig::projected(vars.clone());
    assert!(config.project_vars.is_some());

    let config = EnumerationConfig::all().minimal().maximal();
    assert!(config.minimal_models);
    assert!(config.maximal_models);
}

#[test]
fn test_stats_avg_model_size() {
    let mut stats = EnumerationStats::default();
    assert_eq!(stats.avg_model_size(), 0.0);

    stats.models_found = 3;
    stats.total_literals = 12;
    assert_eq!(stats.avg_model_size(), 4.0);
}

#[test]
fn test_reset() {
    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0))]);

    let mut enumerator = AllSatEnumerator::new(EnumerationConfig::limited(5));
    enumerator.enumerate(&mut solver, 1);

    assert!(!enumerator.models().is_empty());

    enumerator.reset();
    assert!(enumerator.models().is_empty());
    assert_eq!(enumerator.stats().models_found, 0);
}

/// Brute-force reference: bit `i` of a `u8` is the truth value of
/// `Var(i)` (1 = true) for a 3-variable formula expressed as a list of
/// clauses, each clause a list of `(var_index, wanted_value)`.
fn brute_force_sat_assignments(clauses: &[Vec<(usize, bool)>]) -> Vec<u8> {
    let satisfies = |bits: u8| -> bool {
        let val = |i: usize| (bits >> i) & 1 == 1;
        clauses
            .iter()
            .all(|clause| clause.iter().any(|&(v, want_true)| val(v) == want_true))
    };
    (0u8..8).filter(|&b| satisfies(b)).collect()
}

/// Inclusion-minimal models among `sat`: those whose true-literal set has
/// no *proper subset* that is also in `sat`. (Note: this is the standard
/// logic definition of "minimal model" – Pareto-minimal by the subset
/// order – which is *not* the same as minimum-cardinality; a formula can
/// have several incomparable inclusion-minimal models.)
fn inclusion_minimal(sat: &[u8]) -> HashSet<u8> {
    sat.iter()
        .copied()
        .filter(|&b| !sat.iter().any(|&c| c != b && (c & b) == c))
        .collect()
}

/// Dual of [`inclusion_minimal`]: models with no proper superset in `sat`.
fn inclusion_maximal(sat: &[u8]) -> HashSet<u8> {
    sat.iter()
        .copied()
        .filter(|&b| !sat.iter().any(|&d| d != b && (d & b) == b))
        .collect()
}

fn model_to_bits(model: &Model) -> u8 {
    let mut bits = 0u8;
    for &lit in model {
        if lit.is_pos() {
            bits |= 1 << lit.var().index();
        }
    }
    bits
}

// Regression test for the minimal-model item: previously `minimal_models`
// was accepted but silently ignored (every satisfying assignment was
// reported as if it were a valid minimal model). `(x0 ∨ x1) ∧ (x1 ∨ x2)`
// has two incomparable inclusion-minimal models: {x1} and {x0, x2}
// (e.g. {x0,x1} is satisfying but is *not* minimal, since {x1} ⊊ {x0,x1}
// is itself already satisfying). Verify we find exactly the minimal set
// and nothing dominated.
#[test]
fn test_minimal_model_enumeration_matches_brute_force() {
    let clauses = vec![vec![(0, true), (1, true)], vec![(1, true), (2, true)]];
    let sat = brute_force_sat_assignments(&clauses);
    let expected_minimal = inclusion_minimal(&sat);
    assert_eq!(
        expected_minimal,
        HashSet::from_iter([0b010u8, 0b101u8]),
        "sanity check on the brute-force reference itself"
    );

    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);
    solver.add_clause([Lit::pos(Var(1)), Lit::pos(Var(2))]);

    let mut enumerator = AllSatEnumerator::new(EnumerationConfig::all().minimal());
    let result = enumerator.enumerate(&mut solver, 3);

    let mut found = HashSet::new();
    for model in result.models() {
        let bits = model_to_bits(model);
        assert!(
            expected_minimal.contains(&bits),
            "reported model {bits:03b} is not an inclusion-minimal model of the formula"
        );
        found.insert(bits);
    }
    assert_eq!(
        found, expected_minimal,
        "minimal-model enumeration should find every inclusion-minimal model"
    );
}

// Dual regression test for the maximal-model item. The same formula's
// unique inclusion-maximal model is the all-true assignment (every other
// satisfying assignment is a proper subset of it).
#[test]
fn test_maximal_model_enumeration_matches_brute_force() {
    let clauses = vec![vec![(0, true), (1, true)], vec![(1, true), (2, true)]];
    let sat = brute_force_sat_assignments(&clauses);
    let expected_maximal = inclusion_maximal(&sat);
    assert_eq!(
        expected_maximal,
        HashSet::from_iter([0b111u8]),
        "sanity check on the brute-force reference itself"
    );

    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);
    solver.add_clause([Lit::pos(Var(1)), Lit::pos(Var(2))]);

    let mut enumerator = AllSatEnumerator::new(EnumerationConfig::all().maximal());
    let result = enumerator.enumerate(&mut solver, 3);

    let mut found = HashSet::new();
    for model in result.models() {
        let bits = model_to_bits(model);
        assert!(
            expected_maximal.contains(&bits),
            "reported model {bits:03b} is not an inclusion-maximal model of the formula"
        );
        found.insert(bits);
    }
    assert_eq!(
        found, expected_maximal,
        "maximal-model enumeration should find every inclusion-maximal model"
    );
}

// Regression test for the `block_positive_only` item: outside the
// `minimal_models` combination, `block_positive_only` must never cause
// fewer than the true number of distinct models to be reported while
// still claiming `EnumerationResult::Complete`.
#[test]
fn test_block_positive_only_without_minimal_does_not_under_enumerate() {
    let mut plain_solver = Solver::new();
    plain_solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);
    let full = AllSatEnumerator::enumerate_all(&mut plain_solver, 2);
    assert_eq!(full.len(), 3, "sanity: x0 ∨ x1 has exactly 3 models");

    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);

    let mut config = EnumerationConfig::all();
    config.block_positive_only = true;
    let mut enumerator = AllSatEnumerator::new(config);
    let result = enumerator.enumerate(&mut solver, 2);

    assert!(result.is_complete());
    assert_eq!(
        result.count(),
        3,
        "block_positive_only without minimal_models must not under-enumerate"
    );
}

// The `block_positive_only` dominance-pruning optimization is sound when
// paired with `minimal_models`: it should still find every inclusion
// minimal model (no fewer, no more) since supersets of a found minimal
// model can never themselves be minimal.
#[test]
fn test_block_positive_only_with_minimal_is_still_complete() {
    let clauses = vec![vec![(0, true), (1, true)], vec![(1, true), (2, true)]];
    let sat = brute_force_sat_assignments(&clauses);
    let expected_minimal = inclusion_minimal(&sat);

    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);
    solver.add_clause([Lit::pos(Var(1)), Lit::pos(Var(2))]);

    let mut config = EnumerationConfig::all().minimal();
    config.block_positive_only = true;
    let mut enumerator = AllSatEnumerator::new(config);
    let result = enumerator.enumerate(&mut solver, 3);

    let found: HashSet<u8> = result.models().iter().map(model_to_bits).collect();
    assert_eq!(found, expected_minimal);
}
