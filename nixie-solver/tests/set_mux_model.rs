//! A set-valued `ite` under a function update: the shape every TLA+
//! specification with a function over a symbolic domain writes
//! (`nixie-tla`'s `f @@ g`, `[x \\in S |-> e]`), and the three ways the
//! solver used to lose it.
//!
//! The non-Bool `ite` elimination turns `(ite c {1} ∅)` into a variable
//! with `(=> c (= v {1}))` and `(=> (not c) (= v ∅))`. With `c` true the
//! first equality is forced and the second stays free, and:
//!
//! * nothing related either equality to the memberships, since the set
//!   reduction had run *before* the mux pass and never saw the atoms – so
//!   a model could hold `(= v ∅)` beside `(= v {1})`;
//! * the model builder read both as committed class merges and declined
//!   the whole sort (`unknown`);
//! * even alone, a variable's class took its value from the *wrong* peers:
//!   the union's operand read the union's peers, not the mux variable's.
//!
//! Each test is one of those, with the honest answers (`sat` and a model
//! that reads back) as the expectation.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.replace(' ', ""))
        .collect()
}

/// `(assert (= a@{j} {prev}[i := IF i ∈ dom@{p} THEN prev[i] ELSE 42] …))`
/// over `idx` – one function update over a domain through a mux, as the
/// TLA+ encoder writes `[x \\in S |-> e]` and `f @@ g`.
fn update_over(prev: &str, j: usize, p: usize, idx: &[usize]) -> String {
    let mut arr = prev.to_string();
    for &i in idx {
        arr = format!("(store {arr} {i} (ite (set.member {i} dom@{p}) (select {prev} {i}) 42))");
    }
    format!("(assert (= a@{j} {arr}))\n")
}

/// `dom@{j}` as the union of a guarded `{1}` and `{2}`, `{3}`: the merged
/// domain of `f @@ g` where `1 ∈ DOMAIN f` is not decided.
fn domain_through_a_mux(j: usize, p: usize) -> String {
    let guarded =
        format!("(ite (set.member 1 dom@{p}) (set.singleton 1) (as set.empty (Set Int)))");
    format!(
        "(declare-fun dom@{j} () (Set Int))\n\
         (assert (= dom@{j} (set.union (set.union {guarded} (set.singleton 2)) (set.singleton 3))))\n"
    )
}

/// The TLA+ encoder's own query, reduced: `dom@0 = (ite c {1} ∅) ∪ {2}`,
/// `a@0 = base[2 := 2]`, `a@1 = a@0` updated over `dom@0`, and a fact about
/// `a@1` that needs a model.
#[test]
fn a_domain_through_a_mux_yields_a_model() {
    let out = run(&format!(
        "(set-logic ALL)\n\
         (declare-fun base () (Array Int Int))\n\
         (declare-fun c () Bool)\n\
         (declare-fun a@0 () (Array Int Int))\n\
         (declare-fun a@1 () (Array Int Int))\n\
         (declare-fun dom@0 () (Set Int))\n\
         (assert (= dom@0 (set.union (ite c (set.singleton 1) (as set.empty (Set Int))) (set.singleton 2))))\n\
         (assert (= a@0 (store base 2 2)))\n\
         {}\
         (assert (not (= (select a@1 2) (select a@1 3))))\n\
         (check-sat)\n\
         (get-value ((set.member 2 dom@0) (= dom@0 (set.singleton 2)) (= dom@0 (set.union (set.singleton 1) (set.singleton 2)))))\n",
        update_over("a@0", 1, 0, &[1, 2, 3])
    ));
    assert_eq!(
        out[0], "sat",
        "a satisfiable update must not be refused: {out:?}"
    );
    // The model is one of the two: `c` false and `dom@0 = {2}`, or `c` true
    // and `dom@0 = {1, 2}` – and whichever it is, 2 is in it.
    assert!(out[1].contains("(set.member2dom@0)true"), "{out:?}");
    let exactly_two = out[1].contains("(=dom@0(set.singleton2))true");
    let one_and_two = out[1].contains("(=dom@0(set.union(set.singleton1)(set.singleton2)))true");
    assert!(
        exactly_two || one_and_two,
        "the domain must be one of its two shapes: {out:?}"
    );
}

/// With the condition decided by the formula, the value is decided: `1` is
/// in `dom@0`, so the mux is `{1}`, `dom@1 = {1, 2, 3}`, and the values
/// follow the memberships: every index is in the domain, so the update
/// keeps `a@0`'s values.
#[test]
fn the_taken_branch_decides_the_domain() {
    let out = run(&format!(
        "(set-logic ALL)\n\
         (declare-fun base () (Array Int Int))\n\
         (declare-fun a@0 () (Array Int Int))\n\
         (declare-fun a@1 () (Array Int Int))\n\
         (declare-fun dom@0 () (Set Int))\n\
         (assert (= dom@0 (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3))))\n\
         (assert (= a@0 (store (store (store base 1 1) 2 2) 3 3)))\n\
         {}\
         {}\
         (check-sat)\n\
         (get-value ((set.member 1 dom@1) (set.member 3 dom@1) (select a@1 1) (select a@1 3)))\n",
        domain_through_a_mux(1, 0),
        update_over("a@0", 1, 1, &[1, 2, 3])
    ));
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(
        out[1].contains("(set.member1dom@1)true") && out[1].contains("(set.member3dom@1)true"),
        "{out:?}"
    );
    // `a@1[1] = a@0[1] = 1` and `a@1[3] = a@0[3] = 3`: 1 and 3 are in the
    // domain, so the update keeps `f`'s values there.
    assert!(
        out[1].contains("(selecta@11)1") && out[1].contains("(selecta@13)3"),
        "{out:?}"
    );
}

/// A chain of updates, each over a domain through a mux: the shape
/// `Test951.tla`'s `myfun' = myfun @@ [e \\in 2..4 |-> 42]` gives at every
/// step. Every query of a bounded check is one of these, so an undecided
/// model here is `Unknown` for the whole check at the depth it starts.
#[test]
fn a_chain_of_updates_keeps_deciding() {
    let script = |k: usize| {
        let mut s = String::from(
            "(set-logic ALL)\n(declare-fun base () (Array Int Int))\n\
             (declare-fun a@0 () (Array Int Int))\n(declare-fun dom@0 () (Set Int))\n\
             (assert (= dom@0 (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3))))\n\
             (assert (= a@0 (store (store (store base 1 1) 2 2) 3 3)))\n",
        );
        for j in 1..=k {
            let p = j - 1;
            s.push_str(&format!("(declare-fun a@{j} () (Array Int Int))\n"));
            s.push_str(&domain_through_a_mux(j, p));
            s.push_str(&update_over(&format!("a@{p}"), j, p, &[1, 2, 3]));
        }
        s.push_str(&format!(
            "(assert (not (= (select a@{k} 2) (select a@{k} 3))))\n(check-sat)\n(get-value ((set.member 1 dom@{k}) (select a@{k} 2)))\n"
        ));
        s
    };
    for k in [1usize, 2, 3, 4] {
        let out = run(&script(k));
        assert_eq!(out[0], "sat", "depth {k}: {out:?}");
        // Each update is `f @@ g` with `g` over `{1, 2, 3}` keeping `f`'s
        // values where `f` is defined, so the domain and `a@k[2]` are
        // unchanged from step 0: `{1, 2, 3}` and `2`.
        assert!(
            out[1].contains(&format!("(set.member1dom@{k})true"))
                && out[1].contains(&format!("(selecta@{k}2)2")),
            "depth {k}: {out:?}"
        );
    }
}

/// An implicit pair is insurance for terms congruence can merge; a set
/// *variable* is merged only through an equality atom. With the pairs gone,
/// a join's value is its one composed pair, not that pair and every
/// spelling the witnesses of `r` and `s` against the singletons could
/// produce (`finite_sets_relations::join_value_prints`,
/// `product_value_prints_pairs`).
#[test]
fn a_set_variable_is_not_paired_with_every_constructor() {
    let out = run("(set-logic ALL)\n\
         (declare-const r (Set Int))\n\
         (declare-const s (Set Int))\n\
         (declare-const t (Set Int))\n\
         (assert (= r (set.union s (set.singleton 1))))\n\
         (assert (= t (set.union s (set.singleton 2))))\n\
         (assert (not (= r t)))\n\
         (check-sat)\n\
         (get-value (r s t))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    // `r ≠ t` is witnessed at 1 or 2 (the only places two unions over the
    // same `s` with distinct singletons can differ), and nothing is minted:
    // each of `r` and `t` is `s` and its one singleton, in the canonical
    // spelling, and `r` and `t` differ.
    let lines: Vec<&str> = out[1].split('\n').collect();
    assert_eq!(lines.len(), 3, "{out:?}");
    let (r, t) = (lines[0], lines[2]);
    assert!(
        r.contains("(set.singleton1)") && t.contains("(set.singleton2)") && r != t,
        "{out:?}"
    );
}

/// A next-state set under a disjunction of updates has no pin, but an
/// asserted subset of a confined universe bounds it: a disequality witness
/// for a pair it is in is drawn from that bound, not minted
/// (`Bug1682.tla`'s `messages' = messages ∪ {m}` under 45 disjuncts).
#[test]
fn a_subset_of_a_confined_set_needs_no_fresh_witness() {
    let out = run("(set-logic ALL)\n\
         (declare-const m0 (Set Int))\n\
         (declare-const m1 (Set Int))\n\
         (declare-const u (Set Int))\n\
         (assert (= u (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3))))\n\
         (assert (set.subset m0 u))\n\
         (assert (set.subset m1 u))\n\
         (assert (or (= m1 (set.union m0 (set.singleton 1))) (= m1 (set.union m0 (set.singleton 2)))))\n\
         (assert (= m0 (as set.empty (Set Int))))\n\
         (assert (= (set.card m1) 1))\n\
         (check-sat)\n\
         (get-value (m1))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(
        out[1].contains("(m1(set.singleton1))") || out[1].contains("(m1(set.singleton2))"),
        "{out:?}"
    );
    // And a difference the bound places is still found: `m0 = u` and
    // `m1 = m0 ∪ {4}` cannot both hold under `m1 ⊆ u`.
    let out = run("(set-logic ALL)\n\
         (declare-const m0 (Set Int))\n\
         (declare-const m1 (Set Int))\n\
         (declare-const u (Set Int))\n\
         (assert (= u (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3))))\n\
         (assert (set.subset m0 u))\n\
         (assert (set.subset m1 u))\n\
         (assert (= m0 u))\n\
         (assert (= m1 (set.union m0 (set.singleton 4))))\n\
         (check-sat)\n");
    assert_eq!(out[0], "unsat", "4 is outside the universe: {out:?}");
}
