//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_strategy_config() {
    let strategies = get_default_strategies();
    assert!(!strategies.is_empty());
    assert!(strategies.len() >= 3);

    // Check that each strategy has a name and options
    for strategy in strategies {
        assert!(!strategy.name.is_empty());
        assert!(!strategy.options.is_empty());
    }
}

#[test]
fn test_strategy_apply() {
    let mut ctx = Context::new();
    let strategy = StrategyConfig {
        name: "test",
        description: "test strategy",
        options: vec![("strategy", "cdcl"), ("simplify", "true")],
        solver_config: SolverConfig::balanced(),
        ordering: AssertOrdering::Original,
    };

    strategy.apply(&mut ctx);
    // `apply` sets the real `SolverConfig` first: confirm it actually
    // landed on the context, not just the advisory `set_option` keys.
    assert_eq!(ctx.solver_config().theory_mode, TheoryMode::Eager);
    assert!(ctx.solver_config().simplify);
}

/// The core diversity claim of this module: every default strategy uses
/// a distinct ordering, so no two threads run byte-identical scripts on
/// a multi-assertion problem.
#[test]
fn test_strategies_have_distinct_orderings() {
    let strategies = get_default_strategies();
    let orderings: Vec<AssertOrdering> = strategies.iter().map(|s| s.ordering).collect();
    for i in 0..orderings.len() {
        for j in (i + 1)..orderings.len() {
            assert_ne!(
                orderings[i], orderings[j],
                "strategies {} and {} share an ordering",
                strategies[i].name, strategies[j].name
            );
        }
    }
}

/// The other genuine diversity claim of this module: every default
/// strategy uses a distinct `(theory_mode, simplify, restart_strategy)`
/// triplet, so no two workers race with an identical `SolverConfig`.
/// `theory_mode`/`simplify` are consumed on every `check_sat` (real,
/// present-day diversity); `restart_strategy` is stored for the
/// construction-time wiring `nixie-solver` does today (see module docs).
#[test]
fn test_default_strategies_have_distinct_solver_configs() {
    let strategies = get_default_strategies();
    let triplets: Vec<(TheoryMode, bool, RestartStrategy)> = strategies
        .iter()
        .map(|s| {
            (
                s.solver_config.theory_mode,
                s.solver_config.simplify,
                s.solver_config.restart_strategy,
            )
        })
        .collect();
    for i in 0..triplets.len() {
        for j in (i + 1)..triplets.len() {
            assert_ne!(
                triplets[i], triplets[j],
                "strategies {} and {} share a (theory_mode, simplify, restart_strategy) \
                     solver config",
                strategies[i].name, strategies[j].name
            );
        }
    }
}

/// `StrategyConfig::apply` must actually install the strategy's
/// `SolverConfig` on the context (not just the advisory string options),
/// and different strategies must produce genuinely different installed
/// configs.
#[test]
fn test_apply_installs_distinct_solver_configs() {
    let strategies = get_default_strategies();
    let mut installed = Vec::new();
    for strategy in &strategies {
        let mut ctx = Context::new();
        strategy.apply(&mut ctx);
        let cfg = ctx.solver_config();
        installed.push((cfg.theory_mode, cfg.simplify, cfg.restart_strategy));
    }
    for i in 0..installed.len() {
        for j in (i + 1)..installed.len() {
            assert_ne!(
                installed[i], installed[j],
                "strategies {} and {} installed the same effective solver config",
                strategies[i].name, strategies[j].name
            );
        }
    }
}

const SAMPLE_SCRIPT: &str = r#"
        (set-logic QF_LIA)
        (declare-const x Int)
        (declare-const y Int)
        (declare-const z Int)
        (assert (> x 0))
        (assert (and (> y 0) (> z 0)))
        (assert (< (+ x y) 100))
        (assert (= z (+ x y)))
        (check-sat)
    "#;

#[test]
fn test_diversify_script_preserves_all_assertions() {
    use std::collections::HashSet;

    let original_asserts: Vec<String> = top_level_forms(SAMPLE_SCRIPT)
        .into_iter()
        .filter(|f| is_assert_form(f))
        .collect();
    assert_eq!(original_asserts.len(), 4);
    let original_set: HashSet<&str> = original_asserts.iter().map(String::as_str).collect();

    for ordering in [
        AssertOrdering::Original,
        AssertOrdering::Reversed,
        AssertOrdering::ShortestFirst,
        AssertOrdering::LongestFirst,
        AssertOrdering::Shuffled(42),
    ] {
        let diversified = diversify_script(SAMPLE_SCRIPT, ordering);
        let got_asserts: Vec<String> = top_level_forms(&diversified)
            .into_iter()
            .filter(|f| is_assert_form(f))
            .collect();

        // Same multiset of assertions -- reordering must not drop, add,
        // or mutate any assertion.
        let got_set: HashSet<&str> = got_asserts.iter().map(String::as_str).collect();
        assert_eq!(
            original_set, got_set,
            "ordering {:?} lost/added an assertion",
            ordering
        );

        // Declarations must still precede check-sat.
        assert!(diversified.contains("declare-const x"));
        assert!(
            diversified.find("check-sat").unwrap() > diversified.find("declare-const x").unwrap()
        );
    }
}

#[test]
fn test_diversify_script_orderings_genuinely_differ() {
    let original = diversify_script(SAMPLE_SCRIPT, AssertOrdering::Original);
    let reversed = diversify_script(SAMPLE_SCRIPT, AssertOrdering::Reversed);
    let shortest = diversify_script(SAMPLE_SCRIPT, AssertOrdering::ShortestFirst);
    let longest = diversify_script(SAMPLE_SCRIPT, AssertOrdering::LongestFirst);

    assert_ne!(original, reversed);
    assert_ne!(original, shortest);
    assert_ne!(original, longest);
    assert_ne!(shortest, longest);
}

#[test]
fn test_is_assert_form_excludes_assert_partition() {
    assert!(is_assert_form("(assert (> x 0))"));
    assert!(is_assert_form("(assert p)"));
    assert!(!is_assert_form("(assert-partition A p)"));
    assert!(!is_assert_form("(declare-const x Int)"));
}

#[test]
fn test_solve_portfolio_custom_runs_real_solve() {
    use clap::Parser;

    let strategies = get_default_strategies();
    let args = Args::parse_from(["nixie"]);
    let ctx = Context::new();
    let result = solve_portfolio_custom(
        "(declare-const p Bool)\n(assert p)\n(check-sat)\n",
        strategies,
        &args,
        None,
        &ctx,
        10,
    );
    let result = result.expect("portfolio solve should succeed");
    assert_eq!(result.output, vec!["sat".to_string()]);
}
