//! A **read of an array the search merged with another** is a read of that
//! array too (issue #191).
//!
//! The array refinement reached a store through syntax or through a
//! variable's alias, and a constant array only through a read written on it.
//! An array merged with a constant by a chain of variable equalities, or with
//! a second store through a datatype, kept a read that contradicted nothing:
//! the search answered with a model no array is, and the model check
//! answered `unknown`. Z3 asserts both axioms for every `select` parent of a
//! class; so does the refinement now – guarded by the merge where the
//! chains meet through a datatype, as Z3's own keyed instance elsewhere. `nixie-tla`
//! emits the second shape for a lasso that returns a queue to a store chain
//! over itself.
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

/// A store equal to a constant array through two variables.
#[test]
fn a_store_merged_with_a_constant_by_variables_reads_the_constant() {
    let out = run("(set-logic ALL)\n\
         (declare-fun a () (Array Int Int))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun c () (Array Int Int))\n\
         (assert (= b ((as const (Array Int Int)) 0)))\n\
         (assert (= c (store a 1 5)))\n\
         (assert (= c b))\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// The same through a record's field, which the datatype theory merges.
#[test]
fn a_store_merged_with_a_constant_by_a_field_reads_the_constant() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype Q ((mk (items (Array Int Int)))))\n\
         (declare-fun a () (Array Int Int))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun q () Q)\n\
         (assert (= b ((as const (Array Int Int)) 0)))\n\
         (assert (= q (mk (store a 1 5))))\n\
         (assert (= (items q) b))\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// Writing the constant's own value is no contradiction.
#[test]
fn a_store_of_the_constant_value_stays_sat() {
    let out = run("(set-logic ALL)\n\
         (declare-fun a () (Array Int Int))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun c () (Array Int Int))\n\
         (assert (= b ((as const (Array Int Int)) 0)))\n\
         (assert (= c (store a 1 0)))\n\
         (assert (= c b))\n\
         (check-sat)\n\
         (get-value ((select a 2) (select c 1)))\n");
    assert_eq!(
        out,
        ["sat", "(((select a 2) 0) ((select c 1) 0))"],
        "{out:?}"
    );
}

/// A record whose array is a store over itself, merged with a store over
/// another record's array: reading index 1 through the second store reads
/// the other array, which holds 8, not 7.
#[test]
fn a_read_through_a_store_merged_with_another_store_reaches_its_base() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype Q ((mk (n Int) (items (Array Int Int)))))\n\
         (declare-fun q () Q)\n\
         (declare-fun r () Q)\n\
         (assert (= (select (items q) 1) 8))\n\
         (assert (= r (mk (n q) (store (items q) 3 9))))\n\
         (assert (= r (mk 0 (store (items r) 1 7))))\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat"], "{out:?}");
}

/// The same lasso with agreeing values is satisfiable, and reads back.
#[test]
fn the_lasso_with_agreeing_values_reads_back() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype Q ((mk (n Int) (items (Array Int Int)))))\n\
         (declare-fun q () Q)\n\
         (declare-fun r () Q)\n\
         (assert (= (select (items q) 1) 7))\n\
         (assert (= r (mk (n q) (store (items q) 3 9))))\n\
         (assert (= r (mk 0 (store (items r) 1 7))))\n\
         (check-sat)\n\
         (get-value ((select (items r) 1) (select (items r) 3) (n q)))\n");
    assert_eq!(
        out,
        [
            "sat",
            "(((select (items r) 1) 7) ((select (items r) 3) 9) ((n q) 0))"
        ],
        "{out:?}"
    );
}
