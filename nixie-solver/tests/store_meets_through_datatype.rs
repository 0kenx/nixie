//! Two **`store`s that meet only through a datatype** contradict through
//! their own reads (issue #191).
//!
//! `b = (mk (store X 1 "x"))` and `b = (mk (store X 1 "y"))` make the two
//! arrays one by the datatype's injectivity, and `select(store(a, i, v), i) =
//! v` makes them differ at `1`. With no `select`, no array equality and no
//! array disequality written in the formula, the array axioms were never
//! instantiated, and the search answered `sat` – the model check then read
//! the printed model true, since it read no string. `nixie-tla` emits this
//! shape for a sequence appended to in two actions of one step: the two
//! actions' appends were both taken, and the counterexample read back empty.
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

/// The shape that answered `sat`.
#[test]
fn two_stores_of_different_strings_at_one_index_are_not_one_field() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype Q ((mk_q (items (Array Int String)))))\n\
         (declare-fun X () (Array Int String))\n\
         (declare-fun b () Q)\n\
         (assert (= b (mk_q (store X 1 \"x\"))))\n\
         (assert (= b (mk_q (store X 1 \"y\"))))\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// The same over `Int` elements, which answered `unknown`.
#[test]
fn two_stores_of_different_numbers_at_one_index_are_not_one_field() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype Q ((mk_q (items (Array Int Int)))))\n\
         (declare-fun X () (Array Int Int))\n\
         (declare-fun b () Q)\n\
         (assert (= b (mk_q (store X 1 5))))\n\
         (assert (= b (mk_q (store X 1 6))))\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// The step shape: one of two appends is taken, and the queue reads the
/// appended record back.
#[test]
fn the_append_a_step_takes_is_read_back() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype R ((mk_r (tag String))))\n\
         (declare-datatype Q ((mk_q (n Int) (items (Array Int R)))))\n\
         (declare-fun a () Q)\n\
         (declare-fun b () Q)\n\
         (declare-fun s () String)\n\
         (assert (= (n a) 0))\n\
         (assert (or (and (= s \"idle\") (= b (mk_q (+ (n a) 1) (store (items a) (+ (n a) 1) (mk_r \"x\")))))\n\
                     (and (= s \"busy\") (= b (mk_q (+ (n a) 1) (store (items a) (+ (n a) 1) (mk_r \"y\")))))))\n\
         (assert (= s \"busy\"))\n\
         (check-sat)\n\
         (get-value ((n b) (select (items b) 1)))\n");
    assert_eq!(
        out,
        ["sat", "(((n b) 1) ((select (items b) 1) (mk_r \"y\")))"],
        "{out:?}"
    );
}
