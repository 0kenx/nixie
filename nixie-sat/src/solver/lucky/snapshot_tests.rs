//! `snapshot_tests`: tests for `lucky`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn compare(a: &mut Solver, b: &mut Solver) {
    let result = a.lucky_phases_impl::<false>();
    let control = b.lucky_phases_impl::<true>();
    assert_eq!(result, control);
    assert_eq!(a.export_problem_dimacs(), b.export_problem_dimacs());
    assert_eq!(a.trail.assignments(), b.trail.assignments());
    assert_eq!(a.trail.decision_level(), b.trail.decision_level());
    assert_eq!(a.trivially_unsat, b.trivially_unsat);
    assert_eq!(a.restarts.ticks_focused, b.restarts.ticks_focused);
    assert_eq!(a.restarts.ticks_stable, b.restarts.ticks_stable);
    assert_eq!(format!("{:?}", a.stats), format!("{:?}", b.stats));
    assert_eq!(
        format!("{:?}", a.watches.packed_snapshot()),
        format!("{:?}", b.watches.packed_snapshot())
    );
    if result == Some(SolverResult::Sat) {
        a.save_model();
        b.save_model();
        assert_eq!(a.model(), b.model());
    }
}

#[test]
fn complete_and_partial_root_trails_match_forced_snapshot_across_scopes() {
    for mask in 0..64 {
        for fixed in [0, 3, 6] {
            let mut a = Solver::new();
            let mut b = Solver::new();
            for s in [&mut a, &mut b] {
                s.new_vars_bulk(6);
                for i in 0..6 {
                    // Long clauses exercise both snapshot buffers; the
                    // chosen mask is a witness, even when some bits stay free.
                    s.add_clause((0..3).map(|j| {
                        let k = (i + j) % 6;
                        if mask & (1 << k) != 0 {
                            Lit::pos(Var::new(k))
                        } else {
                            Lit::neg(Var::new(k))
                        }
                    }));
                }
                for i in 0..fixed {
                    s.add_clause([if mask & (1 << i) != 0 {
                        Lit::pos(Var::new(i))
                    } else {
                        Lit::neg(Var::new(i))
                    }]);
                }
            }
            compare(&mut a, &mut b);
            for s in [&mut a, &mut b] {
                s.push();
                s.add_clause([Lit::pos(Var::new(0))]);
                s.add_clause([Lit::neg(Var::new(0))]);
            }
            compare(&mut a, &mut b);
            a.pop();
            b.pop();
            compare(&mut a, &mut b);
        }
    }
}
