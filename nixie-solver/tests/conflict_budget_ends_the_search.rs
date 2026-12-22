//! A conflict budget ends the search when its first conflict is dropped
//! (issue #264).
//!
//! `max-conflicts` has two ceilings for one number: the SAT core stops on
//! its own conflict count, and the theory manager drops a theory conflict
//! once the solver's count reaches the ceiling. A dropped conflict was
//! announced with `Sat` – meant as a stop signal, read as a verdict: the
//! search went on deciding under it, conflict-free, and fed every decision to
//! a theory that had already refuted the assignment, until the assignment was
//! complete. On `QF_IDL/vlsat3_c87` under a budget of one conflict that was
//! a descent that never ended (900 s and no verdict; the deadline's watchdog
//! was the only way out). The search now reads the signal at its loop top and
//! before every decision (`TheoryCallback::search_must_stop`), and the whole
//! goal answers `unknown` as soon as its root is propagated.
//!
//! The goal below is that family's shape: a graph colouring, `u_i` in
//! `{0 .. i - 2}` and the file's own edges. Sixteen of its variables are
//! enough: under a budget of one, the old contract took 93 decisions to
//! answer `unknown`; the search now stops at the two that produced the
//! conflict. Unlimited, the goal is `sat` in 31 conflicts – a model costs
//! more than the budget allows, which is what the `unknown` says.

use nixie_solver::Context;

/// `vlsat3_c87` on its first sixteen variables: the domain
/// `u_i in {0 .. i - 2}`, and the file's 91 edges among them, in its order.
fn colouring() -> String {
    let mut s = String::from("(set-logic QF_IDL)\n");
    for i in 2..=16 {
        s.push_str(&format!("(declare-fun u{i} () Int)\n"));
        let values: Vec<String> = (0..i - 1).map(|v| format!("(= u{i} {v})")).collect();
        s.push_str(&format!("(assert (or {}))\n", values.join(" ")));
    }
    const EDGES: [(usize, usize); 91] = [
        (5, 13),
        (3, 6),
        (10, 13),
        (7, 13),
        (2, 15),
        (5, 14),
        (7, 14),
        (2, 14),
        (9, 11),
        (5, 15),
        (3, 4),
        (4, 6),
        (2, 13),
        (9, 12),
        (5, 16),
        (11, 16),
        (8, 14),
        (2, 4),
        (9, 13),
        (5, 9),
        (8, 13),
        (3, 15),
        (4, 8),
        (9, 14),
        (5, 10),
        (8, 16),
        (3, 16),
        (4, 7),
        (14, 16),
        (9, 15),
        (5, 11),
        (8, 15),
        (3, 13),
        (4, 10),
        (9, 16),
        (5, 12),
        (12, 14),
        (8, 10),
        (3, 14),
        (4, 9),
        (2, 8),
        (8, 9),
        (5, 6),
        (3, 11),
        (4, 12),
        (2, 7),
        (10, 12),
        (6, 16),
        (12, 16),
        (8, 12),
        (5, 7),
        (3, 12),
        (4, 11),
        (2, 6),
        (10, 11),
        (7, 11),
        (6, 15),
        (12, 15),
        (8, 11),
        (5, 8),
        (3, 9),
        (4, 14),
        (2, 5),
        (7, 12),
        (6, 14),
        (2, 12),
        (3, 10),
        (4, 13),
        (7, 9),
        (6, 13),
        (2, 11),
        (3, 7),
        (4, 16),
        (15, 16),
        (10, 16),
        (7, 10),
        (6, 12),
        (2, 10),
        (13, 14),
        (3, 8),
        (4, 15),
        (10, 15),
        (7, 15),
        (6, 11),
        (2, 9),
        (13, 15),
        (3, 5),
        (10, 14),
        (7, 16),
        (2, 16),
        (13, 16),
    ];
    for (a, b) in EDGES {
        s.push_str(&format!("(assert (distinct u{a} u{b}))\n"));
    }
    s.push_str("(check-sat)\n(exit)\n");
    s
}

#[test]
fn a_budget_of_one_conflict_ends_the_search_at_the_dropped_conflict() {
    let mut ctx = Context::new();
    ctx.set_option("max-conflicts", "1");
    let out = ctx.execute_script(&colouring()).expect("the script runs");
    assert_eq!(out.last().map(String::as_str), Some("unknown"));
    // Two decisions produce the first theory conflict; none follows its
    // being dropped. (The old contract: 93, every decision of a
    // conflict-free descent.)
    assert!(
        ctx.stats().decisions <= 3,
        "decisions after the budget was reached: {}",
        ctx.stats().decisions
    );
}

#[test]
fn the_goal_is_satisfiable_beyond_the_budget() {
    // A model costs more conflicts than the budget of one allows: the
    // budget's `unknown` is an honest answer about a satisfiable goal.
    let mut ctx = Context::new();
    let out = ctx.execute_script(&colouring()).expect("the script runs");
    assert_eq!(out.last().map(String::as_str), Some("sat"));
    assert!(ctx.stats().conflicts > 1);
}
