//! `matching_support_tests`: the per-candidate check of an all-different
//! reads one matching of the snapshot (issue #108) instead of cloning every
//! domain and running the augmenting search again per candidate.  Kept in a
//! file of its own so the production module holds no test code (issue #64).
#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::feasibility::Feasibility;
use super::*;
use crate::user_propagator::UserPropagatorManager;

/// The former per-candidate check: every domain cloned, the candidate's
/// variable pinned to one value, the matching searched again.
fn reference(domains: &[Vec<BigInt>], vars: &[CpVar], var: CpVar, value: &BigInt) -> bool {
    let mut candidate = domains.to_vec();
    candidate[var.0] = vec![value.clone()];
    Feasibility::new(&candidate)
        .feasible(&Constraint::AllDifferent(vars.to_vec()), &[])
        .unwrap()
}

/// By enumeration: some assignment of the domains, `var` at `value`, gives
/// the variables pairwise different values.
fn enumerates(domains: &[Vec<BigInt>], vars: &[CpVar], var: CpVar, value: &BigInt) -> bool {
    fn go(
        domains: &[Vec<BigInt>],
        vars: &[CpVar],
        var: CpVar,
        value: &BigInt,
        chosen: &mut Vec<BigInt>,
    ) -> bool {
        if chosen.len() == vars.len() {
            return true;
        }
        let k = chosen.len();
        let candidates: Vec<BigInt> = if vars[k] == var {
            vec![value.clone()]
        } else {
            domains[vars[k].0].clone()
        };
        for candidate in candidates {
            if chosen.contains(&candidate) {
                continue;
            }
            chosen.push(candidate);
            if go(domains, vars, var, value, chosen) {
                return true;
            }
            chosen.pop();
        }
        false
    }
    go(domains, vars, var, value, &mut Vec::new())
}

/// Every combination of one to three positions over three or four values
/// with arbitrary domains (empty ones included), every position and every
/// value – in its domain or out of it, since the candidate loop asks about
/// a value whose indicator the snapshot no longer lists when another value
/// is fixed: the support's answer equals the former search's, and both
/// equal the enumeration's.  A repeated position is infeasible throughout.
#[test]
fn the_matching_support_answer_as_the_search_and_the_enumeration_did() {
    let mut cases = 0usize;
    for arity in 1..=3usize {
        for values in [3usize, 4] {
            // Each position's domain is any subset of `0..values`.
            let subsets: Vec<Vec<BigInt>> = (0..1usize << values)
                .map(|mask| {
                    (0..values)
                        .filter(|j| mask & (1 << j) != 0)
                        .map(BigInt::from)
                        .collect()
                })
                .collect();
            let domains_of = |combo: usize| -> Vec<Vec<BigInt>> {
                (0..arity)
                    .map(|k| {
                        subsets[(combo / (1usize << values).pow(k as u32)) % subsets.len()].clone()
                    })
                    .collect()
            };
            for combo in 0..(1usize << values).pow(arity as u32) {
                let domains = domains_of(combo);
                let vars: Vec<CpVar> = (0..arity).map(CpVar).collect();
                let constraint = Constraint::AllDifferent(vars.clone());
                let feasibility = Feasibility::new(&domains);
                for (vi, _) in domains.iter().enumerate() {
                    for value in (0..values).map(BigInt::from) {
                        cases += 1;
                        let expected = enumerates(&domains, &vars, CpVar(vi), &value);
                        assert_eq!(reference(&domains, &vars, CpVar(vi), &value), expected);
                        let got = feasibility
                            .feasible_at(&constraint, &[], CpVar(vi), &value)
                            .unwrap();
                        assert_eq!(
                            got, expected,
                            "domains {domains:?}, position {vi} = {value}"
                        );
                    }
                }
            }
        }
    }
    // A repeated position: infeasible under the snapshot, every candidate
    // refuted, the search's answer.
    let domains: Vec<Vec<BigInt>> = vec![vec![0.into(), 1.into()]];
    let vars = vec![CpVar(0), CpVar(0)];
    let constraint = Constraint::AllDifferent(vars.clone());
    let feasibility = Feasibility::new(&domains);
    assert_eq!(feasibility.feasible(&constraint, &[]), Some(false));
    for value in (0..3).map(BigInt::from) {
        assert_eq!(
            feasibility.feasible_at(&constraint, &[], CpVar(0), &value),
            Some(false)
        );
    }
    assert!(cases > 3_000, "{cases} cases");
}

fn install(cp: CpModel) -> UserPropagatorManager {
    let (_, watches, callback) = cp.into_propagator();
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(callback);
    for watch in watches {
        manager.watch_term(watch);
    }
    manager
}

/// `n` positions over `0..n` (dense: no exclusion), and the Hall shape –
/// two positions confined to `{0, 1}` force those two values out of every
/// other position: one unfixed callback runs the search twice (the whole-
/// constraint check and the support) and clones no domain, whatever `n`,
/// where the per-candidate search ran `n(n + 1)` of them; the exclusions
/// come in domain order.
#[test]
fn one_matching_answers_every_candidate() {
    for (n, hall) in [
        (8usize, false),
        (16, false),
        (32, false),
        (64, false),
        (8, true),
        (32, true),
        (64, true),
    ] {
        let mut tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        let mut vars = Vec::new();
        let mut rows = Vec::new();
        for i in 0..n {
            let entries: Vec<_> = (0..n)
                .filter(|j| !(hall && i < 2) || *j < 2)
                .map(|j| {
                    let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                    (BigInt::from(j), atom)
                })
                .collect();
            rows.push(entries.iter().map(|(_, atom)| *atom).collect::<Vec<_>>());
            vars.push(cp.variable(entries, &mut tm).unwrap());
        }
        cp.alldifferent(vars).unwrap();
        let mut manager = install(cp);
        manager.push();
        reset_matching_calls();
        reset_domain_clones();
        let result = format!("{:?}", manager.final_check());
        let excluded: Vec<(usize, usize)> = manager
            .get_consequences()
            .iter()
            .filter_map(|c| {
                rows.iter().enumerate().find_map(|(i, row)| {
                    row.iter()
                        .position(|&atom| c.term == tm.mk_not(atom))
                        .map(|j| (i, j))
                })
            })
            .collect();
        manager.pop(1);
        assert_eq!(result, "Unknown", "n = {n}, hall = {hall}");
        let expected: Vec<(usize, usize)> = if hall {
            (2..n).flat_map(|i| [(i, 0), (i, 1)]).collect()
        } else {
            Vec::new()
        };
        assert_eq!(excluded, expected, "n = {n}, hall = {hall}");
        assert_eq!(matching_calls(), 2, "n = {n}: the check and the support");
        assert_eq!(domain_clones(), 0, "n = {n}");
    }
}

/// The sparse and the surplus shapes through the solver's callback.  A
/// chain `x_i ∈ {i, i+1}` leaves every position open at the root (two
/// solutions); pinning `x_0` to `1` forces `x_i = i + 1` throughout.  With
/// `n` positions over `n + 1` values and one position pinned, the pinned
/// value leaves every other position; a popped scope widens the snapshot
/// again.
#[test]
fn sparse_and_surplus_shapes_keep_their_exclusions() {
    let n = 6;
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let mut vars = Vec::new();
    let mut negations = Vec::new();
    for i in 0..n {
        let entries: Vec<_> = [i, i + 1]
            .into_iter()
            .enumerate()
            .map(|(j, value)| {
                let atom = tm.mk_var(&format!("c{i}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(value), atom)
            })
            .collect();
        negations.push(
            entries
                .iter()
                .map(|(_, atom)| tm.mk_not(*atom))
                .collect::<Vec<_>>(),
        );
        vars.push(cp.variable(entries, &mut tm).unwrap());
    }
    cp.alldifferent(vars).unwrap();
    let read = |manager: &mut UserPropagatorManager| {
        manager
            .get_consequences()
            .iter()
            .filter_map(|c| {
                negations.iter().enumerate().find_map(|(i, row)| {
                    row.iter()
                        .position(|negation| c.term == *negation)
                        .map(|j| (i, j))
                })
            })
            .collect::<Vec<(usize, usize)>>()
    };
    let mut manager = install(cp);
    manager.push();
    assert_eq!(format!("{:?}", manager.final_check()), "Unknown");
    assert_eq!(
        read(&mut manager),
        Vec::<(usize, usize)>::new(),
        "both chain solutions survive"
    );
    manager.pop(1);

    // Surplus: n positions over 0..=n, position 0 pinned to 3.
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let mut vars = Vec::new();
    let mut rows = Vec::new();
    let mut negations = Vec::new();
    for i in 0..n {
        let entries: Vec<_> = (0..=n)
            .map(|j| {
                let atom = tm.mk_var(&format!("u{i}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        rows.push(entries.iter().map(|(_, atom)| *atom).collect::<Vec<_>>());
        negations.push(
            entries
                .iter()
                .map(|(_, atom)| tm.mk_not(*atom))
                .collect::<Vec<_>>(),
        );
        vars.push(cp.variable(entries, &mut tm).unwrap());
    }
    cp.alldifferent(vars).unwrap();
    let read = |manager: &mut UserPropagatorManager| {
        manager
            .get_consequences()
            .iter()
            .filter_map(|c| {
                negations.iter().enumerate().find_map(|(i, row)| {
                    row.iter()
                        .position(|negation| c.term == *negation)
                        .map(|j| (i, j))
                })
            })
            .collect::<Vec<(usize, usize)>>()
    };
    let mut manager = install(cp);
    manager.push();
    assert_eq!(format!("{:?}", manager.final_check()), "Unknown");
    assert_eq!(
        read(&mut manager),
        Vec::<(usize, usize)>::new(),
        "a value to spare: nothing excluded"
    );
    manager.pop(1);
    manager.push();
    manager.notify_fixed(rows[0][3], tm.mk_true());
    let _ = read(&mut manager);
    assert_eq!(format!("{:?}", manager.final_check()), "Unknown");
    let excluded = read(&mut manager);
    // The pinned position's other indicators go on its fixed premise, in
    // domain order; then the pinned value leaves every other position.
    let mut expected: Vec<(usize, usize)> = (0..=n).filter(|j| *j != 3).map(|j| (0, j)).collect();
    expected.extend((1..n).map(|i| (i, 3)));
    assert_eq!(
        excluded, expected,
        "the pinned value leaves every other position"
    );
    manager.pop(1);
    manager.push();
    assert_eq!(format!("{:?}", manager.final_check()), "Unknown");
    assert!(
        read(&mut manager).is_empty(),
        "the wide snapshot again: nothing excluded"
    );
    manager.pop(1);
}
