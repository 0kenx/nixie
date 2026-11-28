//! `traffic_tests`: tests for `propagate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn clause_census_counts_only_the_binary_or_long_conflict_prefix() {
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
            let id = s.clauses.add_learned(lits);
            s.attach_watchers(id, t.negate(), tail);
            ids.push(id);
        }
        s.enable_clause_traffic(std::num::NonZeroU64::MIN);
        s.trail.new_decision_level();
        s.trail.assign_decision(a.negate());
        s.trail.assign_decision(b.negate());
        while s.trail.next_to_propagate().is_some() {}
        s.trail.assign_decision(t);
        assert_eq!(s.propagate(), Some(ids[0]));
        let mut out = Vec::new();
        assert!(s.write_clause_traffic(&mut out).is_ok());
        let Ok(report) = serde_json::from_slice::<serde_json::Value>(&out) else {
            panic!("invalid report");
        };
        let Some(rows) = report["rows"].as_array() else {
            panic!("missing rows");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["id"], ids[0].0);
        let expected = if binary {
            [1, 0, 0, 0, 0, 1, 0]
        } else {
            [1, 0, 1, 1, 0, 1, 0]
        };
        assert_eq!(
            rows[0]["counts"][usize::from(!binary)],
            serde_json::json!(expected)
        );
        assert_eq!(s.propagate(), Some(ids[0]));
    }
}

#[test]
fn clause_census_observes_a_blocker_becoming_true_in_visit_order() {
    let mut s = Solver::new();
    let vars: Vec<_> = (0..3).map(|_| s.new_var()).collect();
    let [t, b, a] = [Lit::pos(vars[0]), Lit::pos(vars[1]), Lit::pos(vars[2])];
    let ids: Vec<_> = (0..2)
        .map(|_| {
            let id = s.clauses.add_learned([t.negate(), b, a]);
            s.attach_watchers(id, t.negate(), b);
            id
        })
        .collect();
    s.enable_clause_traffic(std::num::NonZeroU64::MIN);
    s.trail.new_decision_level();
    s.trail.assign_decision(a.negate());
    while s.trail.next_to_propagate().is_some() {}
    s.trail.assign_decision(t);
    assert_eq!(s.propagate(), None);
    let mut out = Vec::new();
    assert!(s.write_clause_traffic(&mut out).is_ok());
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&out) else {
        panic!("invalid report");
    };
    assert_eq!(report["rows"][0]["id"], ids[0].0);
    assert_eq!(report["rows"][1]["id"], ids[1].0);
    assert_eq!(
        report["rows"][0]["counts"][1],
        serde_json::json!([1, 0, 1, 1, 1, 0, 0])
    );
    assert_eq!(
        report["rows"][1]["counts"][1],
        serde_json::json!([1, 1, 0, 0, 0, 0, 0])
    );
}
