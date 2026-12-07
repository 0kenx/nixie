//! `tests`: tests for `maxsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Two unit soft clauses that contradict each other and no hard clause:
/// every model falsifies exactly one, so the optimum is the cheaper
/// weight (1, by making `x1` true).
#[test]
fn optimum_is_the_cheaper_contradiction() {
    let wcnf = "p wcnf 1 2 16\n1 -1 0\n2 1 0\n";
    let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
    assert_eq!(out.verdict, "optimal 1");
    assert_eq!(out.model.as_deref(), Some("v 1"));
}

/// A hard clause makes the expensive soft clause unsatisfiable: the
/// cost is that soft clause's weight, and it is still optimal.
#[test]
fn hard_clauses_win_over_soft_costs() {
    let wcnf = "p wcnf 1 3 16\n16 -1 0\n1 1 0\n2 -1 0\n";
    let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
    assert_eq!(out.verdict, "optimal 1");
    assert_eq!(out.model.as_deref(), Some("v -1"));
}

#[test]
fn unsatisfiable_hard_clauses_are_unsat() {
    let wcnf = "p wcnf 1 3 16\n16 1 0\n16 -1 0\n1 1 0\n";
    let out = solve_wcnf(wcnf.as_bytes(), false).expect("solves");
    assert_eq!(out.verdict, "unsat");
    assert!(out.model.is_none());
}

/// Weights the old weight-copying route refused (`unknown` past 200 000
/// copies) are ordinary to the RC2 engine (issue #175).
#[test]
fn huge_weights_are_solved() {
    let top = 10_000_000_000_000u64;
    let wcnf = format!(
        "p wcnf 3 6 {top}\n{top} 1 2 0\n{top} -1 -2 0\n{top} 2 3 0\n\
         1000000000000 -1 0\n999999999999 -2 0\n5 -3 0\n"
    );
    let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
    // x1 xor x2 is forced; dropping ¬x2 costs 999 999 999 999 and makes
    // x3 free, so ¬x3 holds as well.
    assert_eq!(out.verdict, "optimal 999999999999");
    assert_eq!(out.model.as_deref(), Some("v -1 2 -3"));
}

/// A declared variable that no clause names still gets a value.
#[test]
fn every_declared_variable_is_in_the_model() {
    let wcnf = "p wcnf 4 1 16\n1 -1 0\n";
    let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
    assert_eq!(out.verdict, "optimal 0");
    assert_eq!(out.model.as_deref().map(|m| m.split(' ').count()), Some(5));
}
