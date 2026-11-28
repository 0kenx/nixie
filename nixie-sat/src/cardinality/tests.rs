//! `tests`: tests for `cardinality`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::SolverResult;

#[test]
fn signed_and_repeated_literals_match_exhaustive_counts() {
    for polarity in 0u32..32 {
        for assignment in 0u32..32 {
            for k in 0..=6 {
                for lower in [false, true] {
                    let mut solver = Solver::new();
                    let vars: Vec<_> = (0..5).map(|_| solver.new_var()).collect();
                    let mut lits: Vec<_> = vars
                        .iter()
                        .enumerate()
                        .map(|(i, &v)| {
                            if polarity & (1 << i) != 0 {
                                Lit::neg(v)
                            } else {
                                Lit::pos(v)
                            }
                        })
                        .collect();
                    // A repeated occurrence counts twice, even when negated.
                    lits.push(lits[0]);
                    let count = (0..6)
                        .filter(|&i| {
                            let i = if i == 5 { 0 } else { i };
                            (assignment & (1 << i) != 0) ^ (polarity & (1 << i) != 0)
                        })
                        .count();
                    for (i, &v) in vars.iter().enumerate() {
                        solver.add_clause([if assignment & (1 << i) != 0 {
                            Lit::pos(v)
                        } else {
                            Lit::neg(v)
                        }]);
                    }
                    let encoded = if lower {
                        CardinalityEncoder::encode_at_least_k(&mut solver, &lits, k)
                    } else {
                        CardinalityEncoder::encode_at_most_k(&mut solver, &lits, k)
                    };
                    let expected = if lower { count >= k } else { count <= k };
                    assert!(encoded);
                    assert_eq!(
                        solver.solve(),
                        if expected {
                            SolverResult::Sat
                        } else {
                            SolverResult::Unsat
                        },
                        "polarity={polarity} assignment={assignment} k={k} lower={lower}"
                    );
                }
            }
        }
    }
}

#[test]
fn test_at_most_0() {
    let mut solver = Solver::new();
    let vars: Vec<Var> = (0..3).map(|_| solver.new_var()).collect();
    let lits: Vec<Lit> = vars.iter().map(|&v| Lit::pos(v)).collect();

    CardinalityEncoder::encode_at_most_k(&mut solver, &lits, 0);

    let result = solver.solve();
    // At most 0 means all must be false, which is satisfiable
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_at_most_1() {
    let mut solver = Solver::new();
    let vars: Vec<Var> = (0..3).map(|_| solver.new_var()).collect();
    let lits: Vec<Lit> = vars.iter().map(|&v| Lit::pos(v)).collect();

    CardinalityEncoder::encode_at_most_k(&mut solver, &lits, 1);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_at_least_1() {
    let mut solver = Solver::new();
    let vars: Vec<Var> = (0..3).map(|_| solver.new_var()).collect();
    let lits: Vec<Lit> = vars.iter().map(|&v| Lit::pos(v)).collect();

    CardinalityEncoder::encode_at_least_k(&mut solver, &lits, 1);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_exactly_2() {
    let mut solver = Solver::new();
    let vars: Vec<Var> = (0..3).map(|_| solver.new_var()).collect();
    let lits: Vec<Lit> = vars.iter().map(|&v| Lit::pos(v)).collect();

    CardinalityEncoder::encode_exactly_k(&mut solver, &lits, 2);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_at_most_exceeds_length() {
    let mut solver = Solver::new();
    let vars: Vec<Var> = (0..3).map(|_| solver.new_var()).collect();
    let lits: Vec<Lit> = vars.iter().map(|&v| Lit::pos(v)).collect();

    let success = CardinalityEncoder::encode_at_most_k(&mut solver, &lits, 5);
    assert!(success);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}
