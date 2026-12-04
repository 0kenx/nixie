//! `table_support_tests`: the per-candidate check of a table constraint reads
//! the supports of the snapshot (issue #114) instead of cloning every domain
//! and rescanning the rows.  Kept in a file of its own so the production
//! module holds no test code (issue #64).
#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::feasibility::Feasibility;
use super::*;
use crate::user_propagator::UserPropagatorManager;

/// A small deterministic generator: xorshift64*, so a failing seed names its
/// case.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        self.0 = x;
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn table(vars: Vec<CpVar>, rows: Vec<Vec<BigInt>>) -> TableStatement {
    TableStatement(Arc::new(table_proof::TableData {
        variables: vars,
        rows,
        domains: BTreeMap::new(),
        false_term: TermId::new(0),
    }))
}

/// The former per-candidate check: every domain cloned, the candidate's
/// variable pinned to one value, the rows rescanned for a compatible tuple.
fn reference(
    domains: &[Vec<BigInt>],
    statement: &TableStatement,
    var: CpVar,
    value: &BigInt,
) -> bool {
    let mut candidate = domains.to_vec();
    candidate[var.0] = vec![value.clone()];
    Feasibility::new(&candidate)
        .feasible(&Constraint::Table(statement.clone()), &[])
        .unwrap()
}

/// Every random case: for a random table over one to three variables (a
/// repeated variable included) with random rows, and random subdomains of
/// `0..4`, the support's answer to "may `var` take `value`?" equals the
/// reference's, for every variable and every value of `0..4` – outside the
/// variable's domain too, since the candidate loop asks about a value whose
/// indicator the snapshot no longer lists when another value is fixed.
#[test]
fn the_supports_answer_every_candidate_as_the_rescan_did() {
    for seed in 0..3000u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let arity = 1 + rng.below(3);
        // Columns over two variables, so a variable may repeat.
        let vars: Vec<CpVar> = (0..arity).map(|_| CpVar(rng.below(2))).collect();
        let domains: Vec<Vec<BigInt>> = (0..2)
            .map(|_| {
                (0..4)
                    .filter(|_| rng.below(3) != 0)
                    .map(BigInt::from)
                    .collect()
            })
            .collect();
        let rows: Vec<Vec<BigInt>> = (0..rng.below(7))
            .map(|_| (0..arity).map(|_| BigInt::from(rng.below(4))).collect())
            .collect();
        let statement = table(vars.clone(), rows);
        let feasibility = Feasibility::new(&domains);
        for vi in 0..domains.len() {
            for value in (0..4).map(BigInt::from) {
                if !vars.contains(&CpVar(vi)) {
                    continue;
                }
                let got = feasibility
                    .feasible_at(
                        &Constraint::Table(statement.clone()),
                        &[],
                        CpVar(vi),
                        &value,
                    )
                    .unwrap();
                let expected = reference(&domains, &statement, CpVar(vi), &value);
                assert_eq!(
                    got,
                    expected,
                    "seed {seed}: vars {vars:?} rows {:?} domains {domains:?}, var {vi} = {value}",
                    statement.rows()
                );
            }
        }
    }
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

/// Two variables over `0..n` and the table `rows`; one unfixed callback.
/// Returns the callback's result, the excluded (variable, value) pairs it
/// propagated, the row visits and the domain clones it took.
fn callback(
    rows: Vec<Vec<BigInt>>,
    n: usize,
    extra_domains: usize,
) -> (String, Vec<(usize, BigInt)>, usize, usize) {
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let mut vars = Vec::new();
    let mut names = Vec::new();
    for i in 0..2 {
        let entries: Vec<_> = (0..n)
            .map(|j| {
                let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        names.push(entries.iter().map(|(_, a)| *a).collect::<Vec<_>>());
        vars.push(cp.variable(entries, &mut tm).unwrap());
    }
    for k in 0..extra_domains {
        let entries: Vec<_> = (0..4)
            .map(|j| {
                let atom = tm.mk_var(&format!("u{k}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        cp.variable(entries, &mut tm).unwrap();
    }
    cp.table(vars, rows).unwrap();
    let mut manager = install(cp);
    manager.push();
    reset_table_row_visits();
    reset_domain_clones();
    let result = format!("{:?}", manager.final_check());
    let mut excluded = Vec::new();
    for consequence in manager.get_consequences() {
        // The negated indicator `s{i}_{j}` names the excluded pair.
        let text = format!("{consequence:?}");
        for (i, row) in names.iter().enumerate() {
            for (j, &atom) in row.iter().enumerate() {
                let negation = tm.mk_not(atom);
                if consequence.term == negation {
                    let _ = text;
                    excluded.push((i, BigInt::from(j)));
                }
            }
        }
    }
    let visits = table_row_visits();
    let clones = domain_clones();
    manager.pop(1);
    (result, excluded, visits, clones)
}

/// The edge shapes, each against what the former rescan decides: an empty
/// table excludes everything; the zero-arity relation is feasible exactly
/// when it holds the empty tuple; duplicate rows count once; a repeated
/// variable with agreeing columns is one column and with disagreeing
/// columns no row ever fits.  Nothing is cloned on the way.
#[test]
fn the_edge_shapes_keep_their_exclusions() {
    let (result, _excluded, _, clones) = callback(vec![], 3, 0);
    assert!(
        result.starts_with("Unsat"),
        "{result} (an empty table over two variables)"
    );
    assert_eq!(clones, 0);
    // A table with a row no domain can hold is infeasible outright.
    let (result, _, _, _) = callback(vec![vec![9.into(), 9.into()]], 3, 0);
    assert!(result.starts_with("Unsat"), "{result}");
    // The diagonal table leaves every value supported: nothing excluded, one
    // support pass and the whole-constraint scan over the rows.
    let n = 64;
    let diagonal: Vec<Vec<BigInt>> = (0..n).map(|i| vec![i.into(), i.into()]).collect();
    let (result, excluded, visits, clones) = callback(diagonal, n, 0);
    assert_eq!(result, "Unknown", "nothing to exclude on the diagonal");
    assert!(excluded.is_empty(), "{excluded:?}");
    assert_eq!(clones, 0, "no domain clone on a table-only model");
    assert!(visits <= 2 * n, "{visits} row visits for {n} rows");
    // No row with a first entry of 1: that value is excluded from the first
    // variable alone, and `n` duplicate copies of one row change nothing.
    let without_one: Vec<Vec<BigInt>> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, _)| i != 1)
        .map(|(i, j)| vec![i.into(), j.into()])
        .chain((0..n).map(|_| vec![0.into(), 0.into()]))
        .collect();
    let (result, excluded, _, clones) = callback(without_one, n, 16);
    assert_eq!(result, "Unknown");
    assert_eq!(
        excluded,
        vec![(0, 1.into())],
        "the missing first entry excludes 1 from one side"
    );
    assert_eq!(clones, 0);
}

/// The zero-arity relation and repeated variables through the solver's own
/// callback: with no columns there is no candidate to test and the relation
/// is feasible exactly when it holds the empty tuple; a repeated variable's
/// agreeing columns behave as one column and disagreeing ones never fit.
#[test]
fn zero_arity_and_repeated_variables() {
    let zero_arity = |rows: Vec<Vec<BigInt>>| {
        let tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        cp.table(vec![], rows).unwrap();
        let mut manager = install(cp);
        manager.push();
        let result = format!("{:?}", manager.final_check());
        manager.pop(1);
        result
    };
    // No variables: every domain is fixed, so a feasible relation is `Sat`.
    assert_eq!(zero_arity(vec![vec![]]), "Sat", "the empty tuple is held");
    assert!(
        zero_arity(vec![]).starts_with("Unsat"),
        "no tuple, no model"
    );

    let repeated = |rows: Vec<Vec<BigInt>>| {
        let mut tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        let entries: Vec<_> = (0..3)
            .map(|j| {
                let atom = tm.mk_var(&format!("s{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        let var = cp.variable(entries, &mut tm).unwrap();
        cp.table(vec![var, var], rows).unwrap();
        let mut manager = install(cp);
        manager.push();
        let result = format!("{:?}", manager.final_check());
        let exclusions = manager.get_consequences().len();
        manager.pop(1);
        (result, exclusions)
    };
    assert_eq!(
        repeated(vec![vec![1.into(), 1.into()]]),
        ("Unknown".to_string(), 2),
        "x = 1 is the only value: 0 and 2 are excluded"
    );
    assert!(
        repeated(vec![vec![0.into(), 2.into()]])
            .0
            .starts_with("Unsat"),
        "a row with disagreeing columns never fits"
    );
    assert!(repeated(vec![]).0.starts_with("Unsat"));
}

/// The diagonal table of the issue, `n` rows `(i, i)` over two domains of
/// `n` values: every one of the `2n` candidates survives, and the callback
/// visits the rows once for the supports and at most once more for the
/// whole-constraint scan – where the per-candidate rescan visited
/// `2(1 + … + n)` rows and cloned the domains `2n` times.
#[test]
fn the_diagonal_table_costs_one_pass() {
    let n = 1024;
    let diagonal: Vec<Vec<BigInt>> = (0..n).map(|i| vec![i.into(), i.into()]).collect();
    let (result, excluded, visits, clones) = callback(diagonal, n, 64);
    assert_eq!(result, "Unknown");
    assert!(excluded.is_empty());
    assert_eq!(clones, 0);
    assert!(visits <= 2 * n, "{visits} row visits for {n} rows");
}
