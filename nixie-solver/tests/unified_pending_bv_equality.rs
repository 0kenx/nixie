//! A unified bit-vector generation records only bit-vector equalities as
//! pending (issue #218, the `unknown` behind its reproducer).
//!
//! The generation opens for every quantifier-free, non-incremental goal.  A
//! negative equality assigned by the theory manager was recorded as pending
//! whatever the sort of its sides, although the embedded path it mirrors
//! declines every non-bit-vector pair; the link pass stops at the first
//! operand it cannot encode, so nothing links, the refinements re-record the
//! atoms each round, and the `Sat` exit's honesty gate concedes `unknown`
//! after eight – on a goal with no bit-vector in it.  A large integer
//! `distinct` (the injective-map encoding, with uninterpreted-sort atoms
//! beside integer ones) whose refutation needs the search hit exactly that.
use nixie_solver::Context;

/// `script`'s output lines, each with its runs of blanks folded to one.
fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// Nine arguments in seven values beside one pinned by an equality: no
/// window for Hall's condition to read, a search the theory must finish.
#[test]
fn a_large_distinct_refuted_by_the_search_is_unsat() {
    let mut script = String::from("(set-logic QF_LIA)\n");
    for i in 0..10 {
        script.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    script.push_str("(assert (= x0 3))\n");
    for i in 1..10 {
        let hi = if i < 8 { 6 } else { 60 };
        script.push_str(&format!("(assert (and (<= 0 x{i}) (<= x{i} {hi})))\n"));
    }
    script.push_str("(assert (distinct x0 x1 x2 x3 x4 x5 x6 x7 x8 x9))\n(check-sat)\n");
    let out = run(&script);
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// The same shape with room to spare: a model with distinct values the
/// publication check accepts.
#[test]
fn a_large_distinct_with_room_to_spare_is_sat() {
    let mut script = String::from("(set-logic QF_LIA)\n");
    for i in 0..10 {
        script.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    for i in 0..10 {
        let hi = if i < 8 { 7 } else { 60 };
        script.push_str(&format!("(assert (and (<= 0 x{i}) (<= x{i} {hi})))\n"));
    }
    script
        .push_str("(assert (distinct x0 x1 x2 x3 x4 x5 x6 x7 x8 x9))\n(check-sat)\n(get-model)\n");
    let out = run(&script);
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(
        out[1..].iter().any(|l| l.starts_with("(model")),
        "the model is published: {out:?}"
    );
}
