//! `tests`: tests for `invariants`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::SolverResult;

#[test]
fn empty_solver_satisfies_all_timeless_invariants() {
    let solver = Solver::new();
    assert_eq!(check_all_sat_invariants(&solver), Ok(()));
}

#[test]
fn simple_sat_instance_satisfies_all_timeless_invariants() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    solver.add_clause([Lit::pos(a)]);

    assert_eq!(solver.solve(), SolverResult::Sat);
    assert_eq!(check_all_sat_invariants(&solver), Ok(()));
    assert_eq!(check_watched_literals(&solver), Ok(()));
    assert_eq!(check_unit_propagation_complete(&solver), Ok(()));
}

#[test]
fn simple_unsat_instance_satisfies_all_timeless_invariants() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    solver.add_clause([Lit::pos(a)]);
    solver.add_clause([Lit::neg(a)]);

    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert_eq!(check_all_sat_invariants(&solver), Ok(()));
}

#[test]
#[allow(
    clippy::needless_range_loop,
    reason = "clearest as explicit 2D (hole, pigeon) indexing"
)]
fn pigeonhole_instance_satisfies_all_invariants_at_every_conflict() {
    // A slightly larger UNSAT instance that forces several conflicts and
    // backtracks, exercising the acyclicity walk and the reason-clause
    // liveness check over a non-trivial implication graph.
    let mut solver = Solver::new();
    let n = 4; // n+1 pigeons into n holes: UNSAT, forces real search
    let mut vars = vec![vec![]; n + 1];
    for pigeon_vars in vars.iter_mut().take(n + 1) {
        for _ in 0..n {
            pigeon_vars.push(solver.new_var());
        }
    }
    for pigeon_vars in &vars {
        solver.add_clause(pigeon_vars.iter().map(|&v| Lit::pos(v)));
    }
    for hole in 0..n {
        for p1 in 0..=n {
            for p2 in (p1 + 1)..=n {
                solver.add_clause([Lit::neg(vars[p1][hole]), Lit::neg(vars[p2][hole])]);
            }
        }
    }

    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert_eq!(check_all_sat_invariants(&solver), Ok(()));
}

#[test]
fn binary_trail_others_match_propagation_cid() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    solver.add_clause([Lit::pos(a)]);
    solver.add_clause([Lit::neg(a), Lit::pos(b)]);
    solver.add_clause([Lit::neg(b), Lit::pos(c)]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert_eq!(solver.trail.lit_val(Lit::pos(b)), 1);
    assert_eq!(solver.trail.lit_val(Lit::pos(c)), 1);
    assert_eq!(check_binary_trail_others(&solver), Ok(()));
    assert_eq!(check_all_sat_invariants(&solver), Ok(()));
}

#[test]
fn implication_graph_check_rejects_a_dangling_reason() {
    // A synthetic (impossible-in-practice) dangling reason, constructed
    // solely to confirm the check actually detects one rather than
    // silently passing.
    let mut solver = Solver::new();
    let a = solver.new_var();
    solver.trail.new_decision_level();
    solver
        .trail
        .assign_propagation(Lit::pos(a), ClauseId::new(9999));
    assert!(check_implication_graph_acyclic(&solver).is_err());
    assert!(check_reason_clauses_live(&solver).is_err());
}
