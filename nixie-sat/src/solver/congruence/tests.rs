//! The gate-congruence pass on the solver, under a tracer: what its lemmas
//! make of the clause database.  (The brute-force tests of `closure` run the
//! closure against a host of their own, whose lemma path sorted before it
//! removed repeats – so they could not see the solver's host, which removed
//! the adjacent ones only.)

use super::*;

/// Under a DRAT tracer an XOR whose negated output is among its inputs lifts
/// to the clause `(¬o ∨ a ∨ ¬o)`.  The host removed adjacent repeats only, so
/// that clause reached the database with a repeated literal and broke its
/// invariant (#226).
#[test]
fn a_lifted_xor_clause_never_repeats_a_literal() {
    let path = std::env::temp_dir().join(format!("nixie_sat_xor_lift_{}.drat", std::process::id()));
    let mut solver = Solver::new();
    solver
        .enable_drat_proof(&path)
        .expect("open the DRAT proof");
    let (o, a, b) = (1, 2, 3);
    // o = a ⊕ b, as its four clauses.
    for clause in [[-o, a, b], [o, -a, b], [o, a, -b], [-o, -a, -b]] {
        assert!(solver.add_clause_dimacs(&clause));
    }
    // b ≡ ¬a.  Once the closure has merged them, the gate `a ↔ o ⊕ b` reads
    // `a ↔ o ⊕ ¬a`, whose lifted clauses name `¬a` twice with `o` between.
    assert!(solver.add_clause_dimacs(&[a, b]));
    assert!(solver.add_clause_dimacs(&[-a, -b]));

    solver.run_gate_congruence();
    let _ = std::fs::remove_file(&path);

    // o = a ⊕ ¬a = 1: the fact the lifted clauses are for.
    assert_eq!(solver.trail.value(Var::new(0)), LBool::True);
    if let Err(message) = crate::invariants::check_clause_database(&solver) {
        panic!("a lemma of the closure carries a repeated literal: {message}");
    }
}
