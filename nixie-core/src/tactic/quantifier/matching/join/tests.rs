//! `tests`: tests for `join`, kept in a file of their own so the
//! production module holds no test code (issue #64).

#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::*;
use crate::ast::TermManager;

/// The variable names the tests bind, by index.
const NAMES: [&str; 4] = ["w", "x", "y", "z"];

/// `NAMES`, interned.
fn spurs(tm: &mut TermManager) -> [Spur; 4] {
    NAMES
        .iter()
        .map(|name| tm.intern_str(name))
        .collect::<Vec<_>>()
        .try_into()
        .unwrap()
}

fn subst(spurs: &[Spur; 4], pairs: &[(&str, u32)]) -> Subst {
    pairs
        .iter()
        .map(|&(name, value)| {
            let index = NAMES.iter().position(|&n| n == name).unwrap();
            (spurs[index], TermId::new(value))
        })
        .collect()
}

/// A level's substitutions from `(name, value)` pairs.
fn level(spurs: &[Spur; 4], rows: &[&[(&str, u32)]]) -> Vec<Subst> {
    rows.iter().map(|row| subst(spurs, row)).collect()
}

/// `subst` as sorted `(name, term id)` pairs.
fn spelled<'m>(tm: &'m TermManager, subst: &Subst) -> Vec<(&'m str, u32)> {
    let mut pairs: Vec<(&str, u32)> = subst
        .iter()
        .map(|(name, term)| (tm.resolve_str(*name), term.raw()))
        .collect();
    pairs.sort();
    pairs
}

fn spelled_all<'m>(tm: &'m TermManager, substs: &[Subst]) -> Vec<Vec<(&'m str, u32)>> {
    substs.iter().map(|s| spelled(tm, s)).collect()
}

/// The retired cross product, kept as the oracle: the pairwise merge
/// of the accumulated substitutions with each next level's, in order.
fn cross_product(levels: &[Vec<Subst>]) -> Vec<Subst> {
    let mut combined = levels.first().cloned().unwrap_or_default();
    for next in levels.iter().skip(1) {
        let mut merged = Vec::new();
        for s1 in &combined {
            for s2 in next {
                if consistent(s1, s2) {
                    merged.push(merge(s1, s2));
                }
            }
        }
        combined = merged;
    }
    combined
}

fn joined(levels: &[Vec<Subst>]) -> Vec<Subst> {
    let mut out = Vec::new();
    for_each_merge(levels, |subst| {
        out.push(subst);
        true
    });
    out
}

/// Two triggers sharing their one variable: n values on each side give
/// n bindings, each in the other side's order.
#[test]
fn shared_variable_joins_in_output_order() {
    let mut tm = TermManager::new();
    let spurs = spurs(&mut tm);
    let n = 50u32;
    let f: Vec<Subst> = (0..n).rev().map(|i| subst(&spurs, &[("x", i)])).collect();
    let g: Vec<Subst> = (0..n).map(|i| subst(&spurs, &[("x", i)])).collect();
    let levels = vec![f, g];
    let result = joined(&levels);
    assert_eq!(result.len(), n as usize);
    assert_eq!(spelled(&tm, &result[0]), [("x", n - 1)]);
    assert_eq!(spelled(&tm, &result[n as usize - 1]), [("x", 0)]);
    assert_eq!(
        spelled_all(&tm, &result),
        spelled_all(&tm, &cross_product(&levels))
    );
}

/// The indexed join agrees with the cross product, binding for binding
/// in order, on three triggers: one sharing a variable with the first,
/// one disjoint, one sharing both – and on a level whose matches bind
/// differing variables, which is scanned.
#[test]
fn indexed_join_matches_the_cross_product_in_order() {
    let mut tm = TermManager::new();
    let spurs = spurs(&mut tm);
    let a = level(&spurs, &[&[("x", 1), ("y", 10)], &[("x", 2), ("y", 20)]]);
    let b = level(
        &spurs,
        &[
            &[("x", 2), ("z", 30)],
            &[("x", 1), ("z", 31)],
            &[("x", 1), ("z", 32)],
        ],
    );
    let disjoint = level(&spurs, &[&[("w", 40)], &[("w", 41)]]);
    let varying = level(&spurs, &[&[("x", 1)], &[("y", 10)], &[]]);
    for levels in [
        vec![a.clone(), b.clone()],
        vec![a.clone(), disjoint.clone()],
        vec![a.clone(), b.clone(), disjoint.clone()],
        vec![a.clone(), varying.clone()],
        vec![a.clone(), b.clone(), varying.clone(), disjoint.clone()],
        vec![a.clone()],
        vec![Vec::new()],
        vec![a.clone(), Vec::new()],
        Vec::new(),
    ] {
        assert_eq!(
            spelled_all(&tm, &joined(&levels)),
            spelled_all(&tm, &cross_product(&levels)),
            "levels {levels:?}"
        );
    }
}

/// The enumeration stops when the visitor declines: a disjoint pair with
/// 256 matches a side yields its first 100 merges and no more.
#[test]
fn visitor_can_stop_the_enumeration() {
    let mut tm = TermManager::new();
    let spurs = spurs(&mut tm);
    let f: Vec<Subst> = (0..256).map(|i| subst(&spurs, &[("x", i)])).collect();
    let g: Vec<Subst> = (0..256).map(|i| subst(&spurs, &[("y", i)])).collect();
    let levels = vec![f, g];
    assert_eq!(cross_product(&levels).len(), 65_536);
    let mut count = 0usize;
    for_each_merge(&levels, |_| {
        count += 1;
        count < 100
    });
    assert_eq!(count, 100);
    // ...and the first 100 are the cross product's first 100.
    let mut head = Vec::new();
    for_each_merge(&levels, |subst| {
        head.push(subst);
        head.len() < 100
    });
    assert_eq!(
        spelled_all(&tm, &head),
        spelled_all(&tm, &cross_product(&levels)[..100])
    );
}
