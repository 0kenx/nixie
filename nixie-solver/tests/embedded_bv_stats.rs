//! The embedded bit-vector engine decides a goal on two routes – the lazy
//! one, and the eager dispatch's one bit-blast and one SAT run – and its
//! search was in no report: `--stats` read the main core's counters, another
//! solver's, and showed zero conflicts for a search of a hundred. The
//! counters travel beside the core's now
//! (`nixie_sat::SolverStats::embedded_conflicts` and siblings); these tests
//! hold the record to what was searched, route by route.

use nixie_solver::{Context, SolverConfig, SolverKnobs, SolverStats};

/// `x * y = 221` with `1 < x < y < 14` over 16 bits: no solution, since 221
/// is 13 * 17.
fn no_factor_in_range() -> String {
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 16))\n(declare-const y (_ BitVec 16))\n\
     (assert (= (bvmul x y) (_ bv221 16)))\n(assert (bvugt x (_ bv1 16)))\n\
     (assert (bvugt y x))\n(assert (bvult y (_ bv14 16)))\n(check-sat)\n"
        .to_owned()
}

/// `x / y = 7`, `x % y = 3`, `7y < x < 200`, `x > 100`: satisfiable, and the
/// search for a witness is a long one on either engine.
fn division_with_remainder() -> String {
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 16))\n(declare-const y (_ BitVec 16))\n\
     (assert (= (bvudiv x y) (_ bv7 16)))\n(assert (= (bvurem x y) (_ bv3 16)))\n\
     (assert (bvult (bvmul y (_ bv7 16)) x))\n(assert (bvugt x (_ bv100 16)))\n\
     (assert (bvult x (_ bv200 16)))\n(check-sat)\n"
        .to_owned()
}

fn run(script: &str, config: SolverConfig) -> (Vec<&'static str>, SolverStats) {
    let mut ctx = Context::with_config(config);
    let output = ctx.execute_script(script).unwrap_or_default().join("\n");
    let verdicts: Vec<&'static str> = output
        .lines()
        .filter_map(|line| match line.trim() {
            "sat" => Some("sat"),
            "unsat" => Some("unsat"),
            "unknown" => Some("unknown"),
            _ => None,
        })
        .collect();
    (verdicts, ctx.stats())
}

fn eager_dispatch() -> SolverConfig {
    SolverConfig {
        knobs: SolverKnobs {
            bv_dispatch_unified: false,
            ..SolverKnobs::default()
        },
        ..SolverConfig::default()
    }
}

fn lazy_route() -> SolverConfig {
    SolverConfig {
        knobs: SolverKnobs {
            bv_unified: false,
            ..SolverKnobs::default()
        },
        ..SolverConfig::default()
    }
}

#[test]
fn on_the_eager_dispatch_the_whole_search_is_the_embedded_engines() {
    let (verdicts, stats) = run(&division_with_remainder(), eager_dispatch());
    assert_eq!(verdicts, ["sat"]);
    assert!(
        stats.embedded_conflicts > 100,
        "the embedded engine searched: {stats:?}"
    );
    assert!(stats.embedded_decisions > 0 && stats.embedded_propagations > 0);
    assert_eq!(
        stats.conflicts, 0,
        "and the main core not at all: {stats:?}"
    );
    assert_eq!(stats.decisions, 0);
}

#[test]
fn on_the_lazy_route_both_engines_search_and_each_is_counted_apart() {
    let (verdicts, stats) = run(&no_factor_in_range(), lazy_route());
    assert_eq!(verdicts, ["unsat"]);
    assert!(
        stats.embedded_conflicts > 0 && stats.embedded_decisions > 0,
        "{stats:?}"
    );
    // The two are never summed into one another: the core's conflicts are
    // the core's own, fewer here than the engine's.
    assert!(stats.conflicts < stats.embedded_conflicts, "{stats:?}");
}

#[test]
fn on_the_unified_route_the_main_core_searches_and_the_engine_is_idle() {
    let (verdicts, stats) = run(&division_with_remainder(), SolverConfig::default());
    assert_eq!(verdicts, ["sat"]);
    assert!(
        stats.conflicts > 0 && stats.decisions > 0,
        "the main core searched: {stats:?}"
    );
    assert_eq!(
        (
            stats.embedded_conflicts,
            stats.embedded_decisions,
            stats.embedded_propagations,
            stats.embedded_restarts
        ),
        (0, 0, 0, 0)
    );
}

#[test]
fn the_counters_are_a_total_over_the_checks() {
    // Two goals, each searched on its own: the record after both is their
    // sum, exactly (the counters are deterministic, so this is an equality
    // and not a bound). A second check of one refuted goal searches nothing
    // and is not a second search.
    let b = run(&no_factor_in_range(), eager_dispatch())
        .1
        .embedded_conflicts;
    let c = run(&division_with_remainder(), eager_dispatch())
        .1
        .embedded_conflicts;
    assert!(b > 0 && c > 0, "each alone is searched: {b} {c}");
    let both =
        "(set-logic QF_BV)\n(declare-const x (_ BitVec 16))\n(declare-const y (_ BitVec 16))\n\
         (push 1)\n(assert (= (bvmul x y) (_ bv221 16)))\n(assert (bvugt x (_ bv1 16)))\n\
         (assert (bvugt y x))\n(assert (bvult y (_ bv14 16)))\n(check-sat)\n(pop 1)\n(push 1)\n\
         (assert (= (bvudiv x y) (_ bv7 16)))\n(assert (= (bvurem x y) (_ bv3 16)))\n\
         (assert (bvult (bvmul y (_ bv7 16)) x))\n(assert (bvugt x (_ bv100 16)))\n\
         (assert (bvult x (_ bv200 16)))\n(check-sat)\n(pop 1)\n"
            .to_owned();
    let (verdicts, stats) = run(&both, eager_dispatch());
    assert_eq!(verdicts, ["unsat", "sat"]);
    assert_eq!(
        stats.embedded_conflicts,
        b + c,
        "a total over the checks: {stats:?}"
    );
}
