//! The 2026-09-21 class-crossing-unit false-sat regression (found by the
//! `gate_subsume_soundness` generator; root cause in
//! `substitute_equivalent_literals_round` – see the class-units block in
//! `equiv.rs`).
//!
//! Bug shape: an equivalence class containing a level-0-ASSIGNED literal
//! whose representative was UNASSIGNED.  The fold retired every clause
//! connecting the two (satisfied/tautology through the very same class
//! and trail values) without deriving the forced representative unit, so
//! the search branched the representative freely, answered `sat` on an
//! UNSAT formula, and the model reconstruction assigned the member from
//! the representative – clobbering the level-0 fact.  (Pinned by
//! `ce2_min` below, found by the `gate_subsume_soundness` generator.)
//!
//! `ce2_min` (16 clauses, default config, plain solve): unit ¬2 with
//! class {2 ≡ 1 ≡ 18} built from the binaries 1≡18 and the AND-gate
//! 2 ↔ 18∧13 (`(¬18∨¬13∨2)`, `(¬2∨18)`, `(¬2∨13)`); the formula is
//! UNSAT (kissat-verified) but answered `sat` with a model violating
//! the unit ¬2.

use std::io::Cursor;

use nixie_sat::{DimacsParser, SatKnobs, Solver, SolverConfig, SolverResult};

const CE2_MIN: &str = "p cnf 18 16\n\
-3 0\n\
1 -18 0\n\
-11 0\n\
-8 10 0\n\
-18 -13 1 0\n\
-1 18 0\n\
-1 13 0\n\
-18 -13 2 0\n\
-2 18 0\n\
-2 13 0\n\
8 17 0\n\
18 -10 0\n\
-11 0\n\
-2 0\n\
6 -17 0\n\
1 -6 0\n";

fn solve(knobs: SatKnobs) -> SolverResult {
    let mut s = Solver::with_config(SolverConfig {
        enable_inprocessing: true,
        inprocessing_interval: 5,
        enable_equiv_substitution: true,
        enable_gate_congruence: true,
        knobs,
        ..SolverConfig::default()
    });
    let mut p = DimacsParser::new();
    p.parse_reader(Cursor::new(CE2_MIN.as_bytes()), &mut s)
        .expect("parse");
    s.solve()
}

#[test]
fn class_crossing_unit_never_false_sats() {
    assert_eq!(solve(SatKnobs::default()), SolverResult::Unsat);
}

#[test]
fn class_crossing_unit_survives_the_fold_knob_matrix() {
    for ssr_binaries in [false, true] {
        for els_presearch in [false, true] {
            for gate_subsume in [false, true] {
                let knobs = SatKnobs {
                    ssr_binaries,
                    els_presearch,
                    gate_subsume,
                    gate_subsume_min: 0,
                    ..Default::default()
                };
                assert_eq!(solve(knobs), SolverResult::Unsat, "{knobs:?}");
            }
        }
    }
}
