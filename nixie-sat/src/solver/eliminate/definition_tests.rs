//! `definition_tests`: tests for `eliminate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// x ≡ y gate plus 10+10 antecedent occurrences of both x and y: the
/// full cross product needs 100 resolvents against a bound of ~38, so
/// only the gate-aware products (10+10+tautologies ≈ 20) fit. With
/// the knob off the variables survive the phase; with it on at least
/// one is eliminated through a proved definition.
#[test]
fn definition_gate_elimination_beats_cross_product() {
    let formula = |s: &mut Solver| {
        for _ in 0..12 {
            s.new_var();
        }
        // gate: x(1) ≡ y(2)
        s.add_clause_dimacs(&[-1, 2]);
        s.add_clause_dimacs(&[1, -2]);
        for i in 3..=12 {
            s.add_clause_dimacs(&[1, i]); // x ∨ a_i
            s.add_clause_dimacs(&[-1, i]); // ¬x ∨ a_i
            s.add_clause_dimacs(&[2, i]); // y ∨ a_i
            s.add_clause_dimacs(&[-2, i]); // ¬y ∨ a_i
        }
    };

    // Knob off: the path must be inert (checked counter zero).
    crate::test_knobs::set_definitions(Some(false));
    let mut base = Solver::new();
    formula(&mut base);
    let _ = base.eliminate_phase();
    assert_eq!(base.stats.definitions_checked, 0);
    assert_eq!(base.stats.definition_eliminated, 0);

    // Knob on: at least one of x/y falls to a proved definition and
    // the formula still solves SAT (all a_i are free).
    crate::test_knobs::set_definitions(Some(true));
    let mut armed = Solver::new();
    formula(&mut armed);
    let _ = armed.eliminate_phase();
    assert!(
        armed.stats.definitions_extracted >= 1,
        "the x≡y gate must be provable: checked={}",
        armed.stats.definitions_checked
    );
    assert!(armed.stats.definition_eliminated >= 1);
    let eliminated_var = (0..2).find(|&i| armed.var_eliminated(Var::new(i)));
    assert!(
        eliminated_var.is_some(),
        "x or y must be gate-eliminated, not merely definition-checked"
    );
    crate::test_knobs::set_definitions(None);

    assert_eq!(armed.solve(), crate::SolverResult::Sat);
    // The eliminated partner reconstructs from its definition: x and y
    // must take the same value in the model.
    let v = eliminated_var.unwrap();
    let x = crate::literal::Lit::pos(Var::new(0));
    let y = crate::literal::Lit::pos(Var::new(1));
    let _ = v;
    assert_eq!(
        armed.trail.lit_value(x),
        armed.trail.lit_value(y),
        "x and y must reconstruct equal (x ≡ y)"
    );
}

/// A one-sided core (the ¬x-side clauses alone are contradictory
/// without ¬x) proves ¬x is forced – kissat's `definition_units`.
/// The helper `a` is protected with 10+10 non-eliminable occurrences
/// so the cheap-first schedule reaches `x` (rank 3) before `a` could
/// be resolution-eliminated (which would derive the same unit through
/// the normal path and mask the definition mechanism).
#[test]
fn one_sided_definition_forces_unit() {
    crate::test_knobs::set_definitions(Some(true));
    let mut s = Solver::new();
    for _ in 0..13 {
        s.new_var();
    }
    s.add_clause_dimacs(&[1, 3]); // x ∨ b   (x side)
    s.add_clause_dimacs(&[-1, 2]); // ¬x ∨ a
    s.add_clause_dimacs(&[-1, -2]); // ¬x ∨ ¬a  (¬x side alone: x→a, x→¬a)
    // Freeze the protection variables: they are one-sided (only
    // positive occurrences), and the in-round one-sided elimination
    // (cadical parity, 2026-09-13) would retire the protection clauses
    // before the definition extractor reaches `x` – the old fixture
    // relied on one-sided variables surviving to the pure-literal
    // pass.  Frozen variables are refused by every elimination gate.
    // `b` (var 3) is one-sided too – eliminating it would empty `x`'s
    // positive side and turn `x` itself one-sided before the
    // definition extractor runs.
    s.freeze_theory_vars((3..=13).map(|i| Var::new(i - 1)));
    for i in 4..=13 {
        s.add_clause_dimacs(&[2, i]); // a ∨ d_i
        s.add_clause_dimacs(&[-2, i]); // ¬a ∨ d_i
    }
    let _ = s.eliminate_phase();
    crate::test_knobs::set_definitions(None);
    assert!(
        s.stats.definition_units >= 1,
        "checked={} extracted={}",
        s.stats.definitions_checked,
        s.stats.definitions_extracted
    );
    assert_eq!(s.solve(), crate::SolverResult::Sat);
    let x = crate::literal::Lit::pos(Var::new(0));
    assert_eq!(
        s.trail.lit_value(x),
        crate::literal::LBool::False,
        "x must be forced false"
    );
}

/// Seeded differential: definitions armed vs base must agree on every
/// verdict over random 3-CNF fragments (the soundness canary for the
/// gate-aware resolvent set).
#[test]
fn definitions_verdict_differential() {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _case in 0..150 {
        let n_vars = 4 + (next() % 5) as usize;
        let n_clauses = 3 + (next() % 30) as usize;
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        for _ in 0..n_clauses {
            let len = 2 + (next() % 2) as usize;
            let mut c: Vec<i32> = Vec::new();
            for _ in 0..len {
                let var = 1 + (next() % n_vars as u64) as i32;
                let lit = if next() & 1 == 0 { var } else { -var };
                c.push(lit);
            }
            clauses.push(c);
        }

        crate::test_knobs::set_definitions(Some(false));
        let mut base = Solver::new();
        for _ in 0..n_vars {
            base.new_var();
        }
        for c in &clauses {
            base.add_clause_dimacs(c);
        }
        let base_res = base.solve();
        crate::test_knobs::set_definitions(Some(true));
        let mut armed = Solver::new();
        for _ in 0..n_vars {
            armed.new_var();
        }
        for c in &clauses {
            armed.add_clause_dimacs(c);
        }
        let armed_res = armed.solve();
        crate::test_knobs::set_definitions(None);
        assert_eq!(
            base_res, armed_res,
            "verdict divergence on {clauses:?} (definitions {} extracted)",
            armed.stats.definitions_extracted
        );
    }
}
