//! `region_tests`: tests for `propagate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn region_census_excludes_binary_and_long_conflict_tails() {
    for binary in [false, true] {
        let mut s = Solver::new();
        let vars: Vec<_> = (0..5).map(|_| s.new_var()).collect();
        let t = Lit::pos(vars[0]);
        let a = Lit::pos(vars[1]);
        let b = Lit::pos(vars[2]);
        let mut ids = Vec::new();
        for tail in [a, Lit::pos(vars[3])] {
            let mut lits = vec![t.negate(), tail];
            if !binary {
                lits.push(b);
            }
            let id = s.clauses.add_original(lits);
            s.attach_watchers(id, t.negate(), tail);
            ids.push(id);
        }
        assert!(s.enable_region_stats(std::num::NonZeroU64::MIN).is_ok());
        s.trail.new_decision_level();
        s.trail.assign_decision(a.negate());
        s.trail.assign_decision(b.negate());
        while s.trail.next_to_propagate().is_some() {}
        s.trail.assign_decision(t);
        assert_eq!(s.propagate(), Some(ids[0]));
        let mut output = Vec::new();
        assert!(s.write_region_report(&mut output).is_ok());
        let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output) else {
            panic!("invalid report");
        };
        let channel = usize::from(!binary);
        assert_eq!(report["counts"][channel][5][0], 1);
        assert_eq!(report["counts"][channel][5][5], 1);
        assert_eq!(report["counts"][channel][5][2], u64::from(!binary));
        assert_eq!(report["counts"][channel][5][3], u64::from(!binary));
        if !binary {
            assert_eq!(s.watches.get(t).len(), 2);
        }
    }
}
