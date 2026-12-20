//! The model a `Sat` hands out satisfies every clause an elimination
//! retired, in every build (#226).  Until the fix the check was a
//! `debug_assert!` on an exit the main `solve` path never takes, and a
//! reconstruction that did not complete went out as a model from release and
//! debug builds alike.

use super::*;

/// Two retired clauses no model satisfies together: the unit `3` and the unit
/// `¬3`, each with itself for its witness.  The reconstruction flips variable
/// 3 one way and the other for its whole bound of passes.
fn contradicting_retired_clauses(solver: &mut Solver) {
    solver.recon.ext_stack.clear();
    for witness in [Lit::pos(Var::new(2)), Lit::neg(Var::new(2))] {
        solver.recon.ext_stack.push(witness.code());
        solver.recon.ext_stack.push(witness.code());
        solver.recon.ext_stack.push(u32::MAX);
    }
}

fn satisfiable_solver() -> Solver {
    let mut solver = Solver::new();
    for _ in 0..3 {
        solver.new_var();
    }
    solver.add_clause_dimacs(&[1, 2]);
    solver
}

/// The checker on its own: a model it did not build, and the stack.
#[test]
fn a_retired_clause_left_false_is_found() {
    let mut solver = satisfiable_solver();
    let satisfied = [Lit::pos(Var::new(1)), Lit::pos(Var::new(1))];
    let falsified = [Lit::pos(Var::new(0)), Lit::neg(Var::new(2))];
    for entry in [&satisfied, &falsified] {
        solver.recon.ext_stack.push(entry[0].code());
        solver
            .recon
            .ext_stack
            .extend(entry.iter().map(|l| l.code()));
        solver.recon.ext_stack.push(u32::MAX);
    }
    // `1` false, `3` true: the second entry `(1 ∨ ¬3)` is false, the first
    // `(2)` is not.
    solver.model = vec![LBool::False, LBool::True, LBool::True];
    let (index, lits) = solver
        .first_unsatisfied_retired_clause()
        .expect("the second entry is false under this model");
    assert_eq!(
        index, 1,
        "entries are numbered from the bottom of the stack"
    );
    assert_eq!(lits, falsified);
}

#[test]
fn satisfied_retired_clauses_pass() {
    let mut solver = satisfiable_solver();
    // `1` and `(¬3 ∨ 1)`: the walk leaves variable 3 alone and both hold.
    for entry in [
        vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(0))],
        vec![
            Lit::neg(Var::new(2)),
            Lit::neg(Var::new(2)),
            Lit::pos(Var::new(0)),
        ],
    ] {
        solver.recon.ext_stack.push(entry[0].code());
        solver
            .recon
            .ext_stack
            .extend(entry.iter().skip(1).map(|l| l.code()));
        solver.recon.ext_stack.push(u32::MAX);
    }
    solver.save_model();
    assert_eq!(solver.model_value(Var::new(0)), LBool::True);
    assert!(
        solver.first_unsatisfied_retired_clause().is_none(),
        "every retired clause holds"
    );
}

/// A debug build panics – the loud form – and a release build answers
/// `unknown`; neither publishes the model.  On the tree without the check
/// both answered `sat` here.
#[test]
fn solve_never_publishes_a_model_that_leaves_a_retired_clause_false() {
    let mut solver = satisfiable_solver();
    contradicting_retired_clauses(&mut solver);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.solve()));
    if cfg!(debug_assertions) {
        assert!(
            result.is_err(),
            "the debug net panics on a model that leaves a retired clause false; got {result:?}"
        );
    } else {
        assert_eq!(
            result.expect("release: no panic, a verdict"),
            SolverResult::Unknown
        );
    }
}
