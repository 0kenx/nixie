//! An extensionality witness is demanded by what the **input** relates, not
//! by the branch the search happens to be in.
//!
//! Two store chains over one base, each named by a variable, that differ at
//! one index: satisfiable, and no hard instance – z3 answers in 17 ms. The
//! separation check read the `(= S_i S_j)` atom of a store-congruence lemma
//! between two chain links, which the finished search's branch had assigned
//! false, as a demand for that pair; a witness for every pair of links, and
//! the reads of both chains at every witness, made twelve-store chains a
//! minute of search (4 300 lemma instances in the first minute alone). The
//! atom is either forced true by its lemma, or free – and a free atom the
//! input does not state carries no consequence of the input. A witness is
//! now minted for an input equality atom, an interface pair, or the base of
//! a store a variable is asserted equal to: the pairs Z3's `new_diseq_eh`
//! and `mk_interface_eqs` name.

use nixie_solver::{Context, SolverResult};

/// The shape: `n` stores over `b`, two of them at the two positions `p`
/// and `q` with `idx_q = idx_p`, the two chains writing `v9` and `v16`
/// there in opposite orders, and the top of each chain read at `idx_q`.
fn chains(n: usize, same_value: bool) -> String {
    let idx: Vec<String> = (0..n).map(|i| format!("idx{i}")).collect();
    let (p, q) = (n - 3, n - 1);
    let mut s = String::from("(set-logic QF_AUFLIA)\n");
    for i in &idx {
        s.push_str(&format!("(declare-fun {i} () Int)\n"));
    }
    s.push_str("(declare-fun v9 () Int)\n(declare-fun v16 () Int)\n");
    s.push_str(&format!("(assert (distinct {}))\n", idx[..q].join(" ")));
    s.push_str(&format!("(assert (= {} {}))\n", idx[q], idx[p]));
    s.push_str(&format!(
        "(assert (= v9 {}))\n(assert (= v16 {}))\n",
        if same_value { 5 } else { 7 },
        if same_value { 5 } else { 9 }
    ));
    s.push_str("(declare-fun b () (Array Int Int))\n");
    let chain = |first: &str, second: &str| {
        let mut t = String::from("b");
        for (i, name) in idx.iter().enumerate() {
            let v = if i == p {
                first
            } else if i == q {
                second
            } else {
                "100"
            };
            t = format!("(store {t} {name} {v})");
        }
        t
    };
    s.push_str(&format!(
        "(declare-fun a1 () (Array Int Int))\n(assert (= a1 {}))\n",
        chain("v16", "v9")
    ));
    s.push_str(&format!(
        "(declare-fun a2 () (Array Int Int))\n(assert (= a2 {}))\n",
        chain("v9", "v16")
    ));
    s.push_str(&format!(
        "(assert (distinct (select a1 {}) (select a2 {})))\n",
        idx[q], idx[q]
    ));
    s.push_str("(check-sat)\n");
    s
}

fn run(script: &str, max_conflicts: u64) -> SolverResult {
    let mut context = Context::new();
    context.set_max_conflicts(max_conflicts);
    let out = context
        .execute_script(script)
        .expect("script executes")
        .join(" ");
    if out.contains("unsat") {
        SolverResult::Unsat
    } else if out.contains("sat") {
        SolverResult::Sat
    } else {
        SolverResult::Unknown
    }
}

/// A budget the chain-link witnesses used to exhaust: 1 571 conflicts now,
/// against 31 467 and a minute of search when every pair of links was
/// compared.
const BUDGET: u64 = 4_000;

/// The two chains differ at `idx_q`, so the read is a difference and the
/// problem is satisfiable – within the budget.
#[test]
fn two_chains_differing_at_one_index_are_satisfiable_within_the_budget() {
    assert_eq!(run(&chains(12, false), BUDGET), SolverResult::Sat);
}

/// The same values at both positions: one array, and the `distinct` on the
/// reads is refuted.
#[test]
fn two_chains_writing_the_same_values_are_one_array() {
    assert_eq!(run(&chains(12, true), BUDGET), SolverResult::Unsat);
}

/// Longer chains stay polynomial: what grew as the cube of the length (a
/// witness per pair of links, the reads of both chains per witness) is now
/// the flat read-over-write family, quadratic in the length – and under
/// the same budget at sixteen stores.
#[test]
fn sixteen_store_chains_are_still_decided_within_the_budget() {
    assert_eq!(run(&chains(16, false), BUDGET), SolverResult::Sat);
    assert_eq!(run(&chains(16, true), BUDGET), SolverResult::Unsat);
}

/// The demand is still read where the input makes it: Stump, Barrett, Dill
/// and Levitt's `array_incompleteness1` (two stores equated to one variable,
/// their indices apart) is refuted, and a store that writes a cell's own
/// value back is still proved equal to its base – the input's `v != b` gets
/// the differing index it asks for.
#[test]
fn an_input_disequality_still_demands_its_witness() {
    let incompleteness1 = "
(set-logic QF_AUFLIA)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const v Int)
(declare-const w Int)
(declare-const x Int)
(declare-const y Int)
(declare-fun f (Int) Int)
(declare-fun g ((Array Int Int)) Int)
(assert (= (store a x v) b))
(assert (= (store a y w) b))
(assert (not (= (f x) (f y))))
(assert (not (= (g a) (g b))))
(check-sat)
";
    assert_eq!(run(incompleteness1, BUDGET), SolverResult::Unsat);

    let base_pair = "
(set-logic QF_AUFLIA)
(declare-const b (Array Int Int))
(declare-const v (Array Int Int))
(declare-const k Int)
(assert (= v (store b k (select b k))))
(assert (not (= v b)))
(check-sat)
";
    assert_eq!(run(base_pair, BUDGET), SolverResult::Unsat);

    let control = "
(set-logic QF_AUFLIA)
(declare-const b (Array Int Int))
(declare-const v (Array Int Int))
(declare-const k Int)
(assert (= v (store b k 7)))
(assert (not (= v b)))
(check-sat)
";
    assert_eq!(run(control, BUDGET), SolverResult::Sat);
}
