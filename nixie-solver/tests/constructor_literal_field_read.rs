//! A **constructor literal's field that reads another datatype's field** is
//! valued from the model's entry for that read (issue #191).
//!
//! `b = (mk (+ (f a) 1))` rebuilds the literal before `a`, and the evaluator
//! reads `(f a)` only through `a`'s value – not built yet – so the field read
//! nothing and fell to the sort default `0`. That default happened to be right
//! when the search left `(f a) = -1`, and wrong for any other value: a script
//! that merely names `(f b)` (a `get-value` the whole-script parse interns
//! before the check) moved the search to `(f a) = 0`, the printed model read
//! the assertion false, and the answer was `unknown`.
use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// The shape that answered `unknown`: the field read named in a later
/// `get-value`.
#[test]
fn a_field_named_only_in_get_value_keeps_the_answer_sat() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype P ((mk_p (f Int))))\n\
         (declare-fun a () P)\n\
         (declare-fun b () P)\n\
         (assert (= b (mk_p (+ (f a) 1))))\n\
         (check-sat)\n\
         (get-value ((- (f b) (f a))))\n");
    assert_eq!(out, ["sat", "(((- (f b) (f a)) 1))"], "{out:?}");
}

/// A value the search fixes away from the default: the literal's field is
/// that value plus one, not the default.
#[test]
fn a_literal_field_reads_the_value_the_search_fixed() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype P ((mk_p (f Int))))\n\
         (declare-fun a () P)\n\
         (declare-fun b () P)\n\
         (assert (= (f a) 7))\n\
         (assert (= b (mk_p (+ (f a) 1))))\n\
         (check-sat)\n\
         (get-value (b (f b)))\n");
    assert_eq!(out, ["sat", "((b (mk_p 8)) ((f b) 8))"], "{out:?}");
}
