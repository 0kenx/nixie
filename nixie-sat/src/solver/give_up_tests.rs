//! A theory callback that has given up ends the search
//! (`TheoryCallback::search_must_stop`).
//!
//! A dropped conflict used to be announced with `Sat`, which the search read
//! as a verdict and went on deciding under – conflict-free, one assignment at
//! a time, to a "model" the theory had already refuted. On a
//! 20,000-assertion prefix of `QF_IDL/vlsat3_c87` under a budget of one
//! conflict that was 10,643 decisions, each fed to a difference-logic graph
//! that was inconsistent already; the whole goal gave no answer in 900 s
//! (issue #264).

use super::*;

/// Answers `Sat` to everything and gives up on its first assignment, as the
/// theory manager does once it has dropped a conflict at the budget.
/// `stops` says whether it announces that: off, it keeps the old contract,
/// where the `Sat` was read as a verdict.
struct GivesUpOnFirst {
    stops: bool,
    given_up: bool,
    assignments_seen: u32,
}

impl TheoryCallback for GivesUpOnFirst {
    fn on_assignment(&mut self, _lit: Lit) -> TheoryCheckResult {
        self.assignments_seen += 1;
        // The first assignment is a conflict the theory cannot afford: it is
        // dropped, and everything after it is `Sat` by construction.
        self.given_up = true;
        TheoryCheckResult::Sat
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn on_backtrack(&mut self, _level: u32) {}

    fn search_must_stop(&self) -> bool {
        self.stops && self.given_up
    }
}

/// Two independent pairs, `(a ∨ b) (¬a ∨ ¬b)` and `(c ∨ d) (¬c ∨ ¬d)`: no
/// unit, satisfiable, and two decisions under a theory that never objects.
/// VSIDS throughout, so the two decisions are in a known order and the lucky
/// guess is off, so there is a search at all.
fn two_decisions() -> (Solver, [Var; 4]) {
    let mut s = Solver::with_config(SolverConfig {
        use_vmtf: false,
        focused_vmtf: false,
        use_chb_branching: false,
        use_lrb_branching: false,
        enable_lucky: false,
        ..SolverConfig::default()
    });
    let vars = [s.new_var(), s.new_var(), s.new_var(), s.new_var()];
    let [a, b, c, d] = vars.map(Lit::pos);
    s.add_clause([a, b]);
    s.add_clause([a.negate(), b.negate()]);
    s.add_clause([c, d]);
    s.add_clause([c.negate(), d.negate()]);
    (s, vars)
}

#[test]
fn a_silent_theory_is_searched_under_to_the_end() {
    // The old contract: the `Sat` of a theory that gave up is a verdict, and
    // the search completes an assignment over its silence.
    let (mut s, _) = two_decisions();
    let mut theory = GivesUpOnFirst {
        stops: false,
        given_up: false,
        assignments_seen: 0,
    };
    let result = s.solve_with_theory(&mut theory);
    assert_eq!(result, SolverResult::Sat);
    assert_eq!(s.stats().decisions, 2);
    assert_eq!(theory.assignments_seen, 4, "the whole trail was fed to it");
}

#[test]
fn a_theory_that_gives_up_ends_the_search_at_once() {
    let (mut s, _) = two_decisions();
    let mut theory = GivesUpOnFirst {
        stops: true,
        given_up: false,
        assignments_seen: 0,
    };
    let result = s.solve_with_theory(&mut theory);
    assert_eq!(result, SolverResult::Unknown);
    assert_eq!(s.stats().decisions, 1, "no decision after the give-up");
    assert_eq!(
        theory.assignments_seen, 1,
        "one assignment: the one that made it give up"
    );
}
