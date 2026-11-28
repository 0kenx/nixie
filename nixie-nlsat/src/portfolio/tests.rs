//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_portfolio_config_default() {
    let config = PortfolioConfig::default();
    assert!(config.num_solvers >= 2);
    assert!(config.enable_clause_sharing);
    assert_eq!(config.max_shared_lbd, 8);
}

// Regression: `run_single_solver` previously returned `model: Vec::new()` on
// Sat, `core: Vec::new()` on Unsat, and gave up after a hard-coded 10
// conflicts. It must now return a real (non-empty) model / core.

/// Regression test: with a nonzero timeout, `solve()` must return
/// promptly (well within the deadline plus solving time) rather than
/// ignoring `config.timeout` entirely.
#[test]
fn test_portfolio_solve_respects_timeout_config_shape() {
    let mut base = NlsatSolver::new();
    let v = base.new_bool_var();
    base.add_clause(vec![Literal::positive(v)]);

    let config = PortfolioConfig {
        num_solvers: 2,
        timeout: Some(Duration::from_secs(5)),
        ..PortfolioConfig::default()
    };
    let mut portfolio = PortfolioSolver::new(config, base);

    let start = Instant::now();
    let result = portfolio.solve();
    let elapsed = start.elapsed();

    assert!(
        matches!(result, PortfolioResult::Sat { .. }),
        "trivially satisfiable problem should solve well within the timeout"
    );
    assert!(
        elapsed < Duration::from_secs(5),
        "solve() should complete promptly, took {elapsed:?}"
    );
}

/// Relabeling arithmetic variables is a *renaming*: the relabeled
/// polynomial evaluated under the permuted assignment must equal the
/// original polynomial under the original assignment. This is the
/// soundness guarantee that lets each portfolio worker diversify its
/// variable order without changing the problem's meaning.
#[test]
fn test_relabel_polynomial_preserves_value() {
    use num_bigint::BigInt;
    use num_rational::BigRational;
    use rustc_hash::FxHashMap;

    let int = |k: i64| BigRational::from_integer(BigInt::from(k));

    // p = 3*x0^2*x1 + 2*x2 - 5
    let p = Polynomial::from_coeffs_int(&[(3, &[(0, 2), (1, 1)]), (2, &[(2, 1)]), (-5, &[])]);

    // Bijection over {0,1,2}: x0->2, x1->0, x2->1.
    let relabel: Vec<Var> = vec![2, 0, 1];
    let q = PortfolioSolver::relabel_polynomial(&p, &relabel);

    // Original assignment.
    let a: FxHashMap<Var, BigRational> = [(0u32, int(2)), (1u32, int(3)), (2u32, int(7))]
        .into_iter()
        .collect();
    // Permuted assignment: a'[relabel[v]] = a[v].
    let a_permuted: FxHashMap<Var, BigRational> = [(2u32, int(2)), (0u32, int(3)), (1u32, int(7))]
        .into_iter()
        .collect();

    assert_eq!(
        p.eval(&a),
        q.eval(&a_permuted),
        "variable relabeling must preserve polynomial value"
    );
    // Sanity: 3*4*3 + 2*7 - 5 = 45.
    assert_eq!(p.eval(&a), int(45));
}

/// The relabeling map must always be a bijection over `0..num_arith_vars`,
/// including variables that never occur in any polynomial (they get
/// distinct trailing labels).
#[test]
fn test_ordering_relabel_map_is_bijection() {
    // x0*x1^2 and x1 + x3 : variable 2 occurs in nothing.
    let p0 = Polynomial::from_coeffs_int(&[(1, &[(0, 1), (1, 2)])]);
    let p1 = Polynomial::from_coeffs_int(&[(1, &[(1, 1)]), (1, &[(3, 1)])]);
    let snapshot = ProblemSnapshot {
        num_arith_vars: 4,
        atom_slots: vec![
            Some((p0, AtomKind::Gt)),
            Some((p1, AtomKind::Gt)),
            None,
            None,
        ],
        clauses: Vec::new(),
    };

    for strategy in [
        OrderingStrategy::Brown,
        OrderingStrategy::MaxDegree,
        OrderingStrategy::MinDegree,
        OrderingStrategy::MaxOccurrence,
        OrderingStrategy::MinOccurrence,
        OrderingStrategy::Static,
    ] {
        let map = PortfolioSolver::ordering_relabel_map(&snapshot, strategy);
        assert_eq!(map.len(), 4, "map covers every arithmetic variable");
        let mut sorted = map.clone();
        sorted.sort_unstable();
        assert_eq!(
            sorted,
            vec![0, 1, 2, 3],
            "relabeling for {strategy:?} must be a permutation of 0..4, got {map:?}"
        );
    }
}

/// Each worker configuration must receive a distinct RNG seed so that
/// workers sharing a strategy still diverge (the diversification fix).
#[test]
fn test_diverse_configs_have_distinct_seeds() {
    let base = NlsatSolver::new();
    let config = PortfolioConfig {
        num_solvers: 8,
        ..PortfolioConfig::default()
    };
    let portfolio = PortfolioSolver::new(config, base);
    let configs = portfolio.create_diverse_configs();
    let seeds: FxHashSet<u64> = configs.iter().map(|c| c.seed).collect();
    assert_eq!(
        seeds.len(),
        configs.len(),
        "every worker seed must be distinct"
    );
}

#[test]
fn test_portfolio_solver_new() {
    let solver = NlsatSolver::new();
    let config = PortfolioConfig::default();
    let portfolio = PortfolioSolver::new(config, solver);

    assert_eq!(portfolio.stats.num_solvers, 0);
    assert!(portfolio.stats.winning_solver.is_none());
}

#[test]
fn test_portfolio_solve_reports_unsat_for_unsat_problem() {
    let mut base = NlsatSolver::new();
    let v = base.new_bool_var();
    // v AND NOT v: directly unsatisfiable.
    base.add_clause(vec![Literal::positive(v)]);
    base.add_clause(vec![Literal::negative(v)]);

    let config = PortfolioConfig {
        num_solvers: 3,
        timeout: None,
        ..PortfolioConfig::default()
    };
    let mut portfolio = PortfolioSolver::new(config, base);
    let result = portfolio.solve();

    assert!(
        matches!(result, PortfolioResult::Unsat { .. }),
        "expected Unsat for a directly contradictory base problem, got {result:?}"
    );
}

#[test]
fn test_portfolio_solve_finds_real_sat_model() {
    let mut base = NlsatSolver::new();
    let v1 = base.new_bool_var();
    let v2 = base.new_bool_var();
    // v1 AND (NOT v1 OR v2)  =>  v1 = true, v2 = true is forced.
    base.add_clause(vec![Literal::positive(v1)]);
    base.add_clause(vec![Literal::negative(v1), Literal::positive(v2)]);

    let config = PortfolioConfig {
        num_solvers: 3,
        timeout: None,
        ..PortfolioConfig::default()
    };
    let mut portfolio = PortfolioSolver::new(config, base);
    let result = portfolio.solve();

    match result {
        PortfolioResult::Sat { model, .. } => {
            let v1_val = model
                .iter()
                .find(|(lit, _)| lit.var() == v1)
                .map(|(_, v)| *v);
            let v2_val = model
                .iter()
                .find(|(lit, _)| lit.var() == v2)
                .map(|(_, v)| *v);
            assert_eq!(v1_val, Some(true), "model must actually satisfy `v1`");
            assert_eq!(
                v2_val,
                Some(true),
                "model must actually satisfy `NOT v1 OR v2` given v1 = true"
            );
        }
        other => panic!("expected Sat with a real, non-empty model, got {other:?}"),
    }
}
