//! `tests`: tests for `core_min`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Build a context with a known over-constrained problem and confirm the
/// deletion loop shrinks it to a genuine minimal core.
#[test]
fn minimize_core_drops_irrelevant_assertions() {
    let mut ctx = Context::new();
    let script = "(declare-const x Int)\n\
                      (declare-const y Int)\n\
                      (assert (> x 10))\n\
                      (assert (> y 0))\n\
                      (assert (< x 5))\n\
                      (assert (< y 100))\n";
    // Execute the declarations + assertions so the context holds them.
    ctx.execute_script(script).expect("script should execute");

    // Full set is unsat: x > 10 and x < 5 contradict.
    assert_eq!(ctx.check_sat(), SolverResult::Unsat);

    let lines = minimize_core(&mut ctx);
    let report = lines.join("\n");

    // The minimal core must contain exactly the two contradictory
    // constraints on x and neither y constraint.
    assert!(
        report.contains("minimized unsat core: 2 of 4"),
        "expected a 2-of-4 minimal core, got:\n{report}"
    );
    // Both x-constraints must survive.
    assert!(report.contains("(> x 10)") || report.contains("(< 10 x)"));
    assert!(report.contains("(< x 5)") || report.contains("(> 5 x)"));
    // The y-constraints are irrelevant and must be dropped.
    assert!(
        !report.contains("(> y 0)"),
        "y constraint should be dropped:\n{report}"
    );
    assert!(
        !report.contains("(< y 100)"),
        "y constraint should be dropped:\n{report}"
    );
}

#[test]
fn minimize_core_handles_empty_assertions() {
    let mut ctx = Context::new();
    let lines = minimize_core(&mut ctx);
    assert!(lines[0].contains("no assertions"));
}
