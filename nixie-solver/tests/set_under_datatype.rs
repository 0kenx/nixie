//! A set as a **field of another theory's term** – a record's set-valued
//! field, a function's domain, a set stored in an array – is compared by
//! *that* theory's congruence: two constructor applications made equal
//! decompose into an equality of their set fields, an equality no formula
//! states. The set reduction surveyed only asserted atoms, so EUF was free to
//! keep two spellings of one set apart: `(= (@p {1} ∪ {2})) (@p {2} ∪ {1}))`
//! was answered `sat` for its negation. Such terms are now surveyed as
//! *exposed* and paired like opaque ones, and extensionality decides them.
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

const PAIR: &str = "(declare-datatype @P ((@P (@x (Set Int)))))\n";

/// Two spellings of one set under one constructor are one value.
#[test]
fn equal_fields_under_a_constructor_are_equal() {
    let out = run(&format!(
        "(set-logic ALL)\n{PAIR}\
         (declare-fun p () @P)\n\
         (assert (= p (@P (set.union (set.singleton 1) (set.singleton 2)))))\n\
         (assert (not (= p (@P (set.union (set.singleton 2) (set.singleton 1))))))\n\
         (check-sat)\n"
    ));
    assert_eq!(out[0], "unsat", "{out:?}");
}

/// And different fields are different: the pairing must not equate anything.
#[test]
fn different_fields_under_a_constructor_differ() {
    let out = run(&format!(
        "(set-logic ALL)\n{PAIR}\
         (declare-fun p () @P)\n\
         (assert (= p (@P (set.union (set.singleton 1) (set.singleton 2)))))\n\
         (assert (not (= p (@P (set.union (set.singleton 1) (set.singleton 3))))))\n\
         (check-sat)\n"
    ));
    assert_eq!(out[0], "sat", "{out:?}");
}

/// The shape `nixie-tla` writes for a function as a value: a domain set and
/// a graph under one constructor. Equal domains in two orders, one graph.
#[test]
fn a_function_value_with_its_domain_in_two_orders() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype @F ((@F (@fd (Set Int)) (@fa (Array Int Int)))))\n\
         (declare-fun f () @F)\n\
         (declare-fun x () Int)\n\
         (assert (= f (@F (set.union (set.singleton 1) (set.singleton 2)) (store ((as const (Array Int Int)) 0) 1 7))))\n\
         (assert (= f (@F (set.union (set.singleton 2) (set.singleton 1)) (store ((as const (Array Int Int)) 0) 1 7))))\n\
         (assert (not (set.member x (@fd f))))\n\
         (assert (and (> x 0) (< x 3)))\n\
         (check-sat)\n");
    assert_eq!(
        out[0], "unsat",
        "the domain is 1,2 under either spelling: {out:?}"
    );
}

/// A set stored in an array is exposed the same way: the array theory merges
/// the read-back with what was stored, and the set fields must then agree.
#[test]
fn a_set_stored_in_an_array() {
    let out = run("(set-logic ALL)\n\
         (declare-fun a () (Array Int (Set Int)))\n\
         (declare-fun x () Int)\n\
         (assert (= (select a 1) (set.union (set.singleton 1) (set.singleton 2))))\n\
         (assert (not (= (select a 1) (set.union (set.singleton 2) (set.singleton 1)))))\n\
         (check-sat)\n");
    assert_eq!(out[0], "unsat", "{out:?}");
}
