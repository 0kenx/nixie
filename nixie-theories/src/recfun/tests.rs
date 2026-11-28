//! `tests`: tests for `recfun`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::interner::Key;

#[test]
fn test_recfun_id() {
    let id1 = RecFunId::new(0);
    let id2 = RecFunId::new(1);
    assert_ne!(id1, id2);
    assert_eq!(id1.id(), 0);
    assert_eq!(id2.id(), 1);
}

#[test]
fn test_case_def_creation() {
    let guards = vec![];
    let rhs = TermId::new(1);
    let predicate = Spur::try_from_usize(0).expect("valid spur");

    let case = CaseDef::new(guards, rhs, predicate);
    assert!(!case.is_immediate);
    assert_eq!(case.guards.len(), 0);
}

#[test]
fn test_recfun_solver_creation() {
    let solver = RecFunSolver::new();
    assert_eq!(solver.stats().case_expansions, 0);
    assert_eq!(solver.stats().body_expansions, 0);
    assert_eq!(solver.stats().macro_expansions, 0);
}

#[test]
fn test_recfun_config() {
    let config = RecFunConfig::default();
    assert_eq!(config.max_depth, 10);
    assert!(config.enable_immediate);
    assert!(config.enable_macros);
}

#[test]
fn test_push_pop() {
    let mut solver = RecFunSolver::new();
    solver.push();
    solver.push();
    solver.pop();
    solver.pop();
}

/// A solver with a definition registered and nothing else.
fn solver_with_one_definition() -> (RecFunSolver, Spur) {
    let mut solver = RecFunSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let predicate = Spur::try_from_usize(1).expect("valid spur");
    solver
        .define_function(
            name,
            vec![Spur::try_from_usize(2).expect("valid spur")],
            vec![SortId::new(0)],
            SortId::new(0),
            vec![CaseDef::new(Vec::new(), TermId::new(0), predicate)],
        )
        .expect("definition should register");
    (solver, name)
}

/// `pop` must retract exactly the applications recorded since the matching
/// `push` – no more (an enclosing scope's application would look unseen and
/// be re-counted) and no fewer (a retracted scope's application would
/// survive, so re-entering the scope would silently skip it).
///
/// The old implementation took `seen_apps.iter().skip(n)`, which names an
/// arbitrary hash-ordered subset. Thirty-two outer applications are enough
/// that the set's iteration order differs from the insertion order, so this
/// test fails against it.
#[test]
fn pop_retracts_exactly_the_applications_of_the_popped_scope() {
    let (mut solver, name) = solver_with_one_definition();

    for i in 0..32u32 {
        solver
            .register_application(name, vec![TermId::new(i)])
            .expect("registration should succeed");
    }
    let outer = solver.seen_apps.clone();
    assert_eq!(outer.len(), 32);

    solver.push();
    for i in 100..116u32 {
        solver
            .register_application(name, vec![TermId::new(i)])
            .expect("registration should succeed");
    }
    assert_eq!(solver.seen_apps.len(), 48, "the scope adds 16 applications");

    solver.pop();
    assert_eq!(
        solver.seen_apps, outer,
        "pop must restore exactly the pre-push application set"
    );
    assert_eq!(solver.app_trail.len(), 32, "the trail shrinks with the set");
    assert!(
        solver.app_depth.keys().all(|app| outer.contains(app)),
        "no depth entry may outlive its application"
    );
}

/// Re-registering an application already seen must not grow the trail, or
/// `pop` would retract it once per registration and lose an enclosing
/// scope's entry.
#[test]
fn repeated_registration_does_not_double_count_the_trail() {
    let (mut solver, name) = solver_with_one_definition();
    solver.push();
    for _ in 0..5 {
        solver
            .register_application(name, vec![TermId::new(7)])
            .expect("registration should succeed");
    }
    assert_eq!(solver.app_trail.len(), 1);
    solver.pop();
    assert!(solver.seen_apps.is_empty());
    assert!(solver.app_trail.is_empty());
}

#[test]
fn test_define_function() {
    let mut solver = RecFunSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let params = vec![];
    let param_sorts = vec![];
    let return_sort = SortId::new(0);
    let cases = vec![CaseDef::new(
        vec![],
        TermId::new(0),
        Spur::try_from_usize(1).expect("valid spur"),
    )];

    let id = solver.define_function(name, params, param_sorts, return_sort, cases);
    assert!(id.is_ok());
    assert!(solver.is_defined(name));
}
