//! `hall_tests`: the independent CP lemma checker decides an all-different
//! refutation by Hall's condition on the whole constraint before it
//! enumerates tuples (issue #122).  Kept in a file of its own so the
//! production module holds no test code (issue #64).
#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::*;

/// `n` variables over `0..values`, all different; the statement and the
/// conclusion/premise terms.
fn model(values: usize, vars: usize) -> (CpModel, Vec<Vec<TermId>>, TermManager) {
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let mut indicators = Vec::new();
    let mut variables = Vec::new();
    for i in 0..vars {
        let entries: Vec<_> = (0..values)
            .map(|j| {
                let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        indicators.push(entries.iter().map(|(_, atom)| *atom).collect());
        variables.push(cp.variable(entries, &mut tm).unwrap());
    }
    cp.alldifferent(variables).unwrap();
    (cp, indicators, tm)
}

/// The work a lemma check spends: the budget it consumed.
fn work_of(statement: &proof::CpStatement, conclusion: TermId, premises: &[TermId]) -> u64 {
    let mut budget = u64::MAX;
    statement
        .check_lemma(conclusion, premises, &mut budget)
        .expect("the lemma holds");
    u64::MAX - budget
}

/// Eight variables over seven values: the constraint alone is refuted, and
/// the checker certifies the empty lemma in a few hundred work units where
/// the enumeration of 7⁸ tuples exhausted a 5 000 000-unit budget.  With
/// seven variables and six values the same.
#[test]
fn a_pigeonhole_conflict_is_certified_by_halls_condition() {
    for (values, vars) in [(6, 7), (7, 8), (3, 4)] {
        let (cp, _, tm) = model(values, vars);
        let statement = cp.statement();
        let work = work_of(&statement, tm.mk_false(), &[]);
        assert!(
            work < 1_000,
            "{vars} variables over {values} values: {work} work units"
        );
        // The enumeration's shape is still reachable: with a budget of the
        // former order the check used to exhaust, it now succeeds too.
        let mut budget = 5_000_000u64;
        statement
            .check_lemma(tm.mk_false(), &[], &mut budget)
            .expect("certified");
    }
    // Where Hall does not apply the enumeration decides as before: eight
    // variables over eight values admit an assignment, so the empty lemma
    // is not certified.
    let (cp, _, tm) = model(8, 8);
    let mut tm = tm;
    let statement = cp.statement();
    let mut budget = u64::MAX;
    assert!(
        statement
            .check_lemma(tm.mk_false(), &[], &mut budget)
            .is_err()
    );
    // A repeated position refutes the constraint outright.
    let mut cp2 = CpModel::new(&tm);
    let entries: Vec<_> = (0..3)
        .map(|j| {
            let atom = tm.mk_var(&format!("r{j}"), tm.sorts.bool_sort);
            (BigInt::from(j), atom)
        })
        .collect();
    let var = cp2.variable(entries, &mut tm).unwrap();
    cp2.alldifferent(vec![var, var]).unwrap();
    let mut budget = 100u64;
    cp2.statement()
        .check_lemma(tm.mk_false(), &[], &mut budget)
        .expect("a repeated position is a refutation on its own");
}

/// A value exclusion through Hall's condition: with `x1 … x7` pinned to
/// `1 … 7`, the conclusion `x0 ≠ 1` follows – once `x0 = 1` is assumed, the
/// remaining domains of the eight positions hold the union `{1, …, 7}` of
/// size 7.  A non-lemma is still rejected: `x0 ≠ 0` does not follow (x0
/// is then 0).
#[test]
fn a_value_exclusion_is_certified_through_halls_condition() {
    let (cp, indicators, tm) = model(8, 8);
    let mut tm = tm;
    let statement = cp.statement();
    let premises: Vec<TermId> = (1..8).map(|i| indicators[i][i]).collect();
    // The domain restriction under eight premises and the negated
    // conclusion is the cost here (eight domains × eight values × nine
    // terms × eight indicators); Hall then reads the union in 64 units
    // where the enumeration would try 1⁷ tuples.
    let work = work_of(&statement, tm.mk_not(indicators[0][1]), &premises);
    assert!(work < 5_000, "{work} work units");
    let mut budget = u64::MAX;
    assert!(
        statement
            .check_lemma(tm.mk_not(indicators[0][0]), &premises, &mut budget)
            .is_err(),
        "x0 ≠ 0 is not entailed: x0 is then 0"
    );
    // A conflict from premises alone: x0 = 1 on top of the seven pins.
    let mut premises_conflict = premises.clone();
    premises_conflict.push(indicators[0][1]);
    let work = work_of(&statement, tm.mk_false(), &premises_conflict);
    assert!(work < 5_500, "{work} work units");
    // The enumeration is charged to the budget when Hall does not decide:
    // a tight budget refuses before any tuple is tried.
    let (cp, _, tm) = model(8, 8);
    let statement = cp.statement();
    let mut budget = 3u64;
    assert!(
        statement
            .check_lemma(tm.mk_false(), &[], &mut budget)
            .is_err()
    );
    let _ = cp;
}
