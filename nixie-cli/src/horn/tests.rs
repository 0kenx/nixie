//! `tests`: tests for `horn`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// `x` starts at 0 and steps by 1 while below 10; the query asks for
/// `x > 10`, which no derivation reaches: an invariant (`x ≤ 10`) exists.
const SAFE: &str = "(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (< x 10) (= y (+ x 1))) (Inv y))))
(assert (forall ((x Int)) (=> (and (Inv x) (> x 10)) false)))
(check-sat)
";

/// The same loop queried at `x = 10`, which ten steps reach.
fn unsafe_script() -> String {
    SAFE.replace("(> x 10)", "(= x 10)")
}

#[test]
fn set_logic_horn_selects_the_route() {
    assert!(is_horn(SAFE));
    assert!(is_horn(
        "; a header\n(set-info :status sat)\n(set-logic  HORN )\n"
    ));
}

#[test]
fn other_logics_and_comments_do_not() {
    assert!(!is_horn("(set-logic QF_LIA)\n(check-sat)\n"));
    assert!(!is_horn("; (set-logic HORN)\n(set-logic LIA)\n"));
    assert!(!is_horn(
        "(set-info :source |(set-logic HORN)|)\n(set-logic ALL)\n"
    ));
    assert!(!is_horn("(declare-fun x () Int)\n(check-sat)\n"));
    // Only the first top-level `set-logic` names the script's logic.
    assert!(!is_horn("(set-logic LIA)\n(set-logic HORN)\n"));
    // A nested `(set-logic HORN)` inside another command is not a top-level command.
    assert!(!is_horn(
        "(set-info :note (set-logic HORN))\n(set-logic QF_LIA)\n"
    ));
}

#[test]
fn cli_logic_horn_selects_route_unless_script_overrides() {
    let bare = "(declare-fun Inv (Int) Bool)\n(assert (forall ((x Int)) (=> (= x 0) (Inv x))))\n";
    assert!(is_horn_with_logic(bare, Some("HORN")));
    assert!(!is_horn_with_logic(bare, Some("QF_LIA")));
    assert!(!is_horn_with_logic(
        "(set-logic QF_LIA)\n(check-sat)\n",
        Some("HORN")
    ));
    assert!(is_horn_with_logic(SAFE, Some("QF_LIA")));
}

#[test]
fn a_system_with_an_invariant_is_sat() {
    assert_eq!(solve_horn(SAFE), "sat");
}

#[test]
fn a_reachable_query_is_unsat() {
    assert_eq!(solve_horn(&unsafe_script()), "unsat");
}

#[test]
fn a_system_without_a_query_is_sat() {
    let script = "(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(check-sat)
";
    assert_eq!(solve_horn(script), "sat");
}

#[test]
fn malformed_input_is_an_error_not_a_verdict() {
    let out = solve_horn("(set-logic HORN)\n(assert (forall ((x Int)) (=> (P x) false)))\n");
    assert!(out.starts_with("(error"), "{out}");
}

#[test]
fn interrupt_reaches_horn_search() {
    let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true));
    assert_eq!(solve_horn_with_limits(SAFE, None, Some(flag)), "unknown");
}
