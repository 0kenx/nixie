//! An **array as a field of a datatype** in the model (issue #187).
//!
//! `nixie-tla` encodes a sequence as the datatype `(off, len, fun)` with `fun`
//! an array, every literal built over one shared free base array. The model
//! builder read an array field's value from the model entry of the
//! constructor's argument, unchecked – and for `q = (mk b)` that entry was the
//! alias `b -> (sf q)` the injectivity equality committed, so `q`'s value was
//! `(mk (sf q))`, a term about itself. The printed-model check could not read
//! it back and the verdict was `unknown`; z3 answers `sat`.
//!
//! The field is now read from its congruence class – the standard array
//! model: the classes `store` links, every point a `store` writes or a
//! `select` reads, carried across each `store` at every other index – in a
//! second phase, once every datatype value (and so every `store` index) is
//! built. Every check here is `sat`, and every value read back agrees with the
//! assertions.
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

/// The smallest shape: a one-field datatype over a free array.
#[test]
fn a_constructor_over_a_free_array_has_a_model() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype D ((mk (sf (Array Int Int)))))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun q () D)\n\
         (assert (= q (mk b)))\n\
         (check-sat)\n\
         (get-model)\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(!out[1].contains("error"), "{out:?}");
}

/// A point the free array is constrained at is the field's point too.
#[test]
fn a_point_of_the_base_is_a_point_of_the_field() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype D ((mk (sf (Array Int Int)))))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun q () D)\n\
         (assert (= (select b 1) 5))\n\
         (assert (= q (mk b)))\n\
         (check-sat)\n\
         (get-value ((select (sf q) 1)))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(out[1], "(((select (sf q) 1) 5))", "{out:?}");
}

/// One `Append`: the integer fields come from the first value, read through
/// it (`(+ (sl q0) 1)` where `(sl q0)` has no model entry of its own), and
/// the array field is the base with the one point written.
#[test]
fn an_append_reads_the_value_it_appends_to() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype D ((mk (so Int) (sl Int) (sf (Array Int Int)))))\n\
         (declare-fun b () (Array Int Int))\n\
         (declare-fun q0 () D)\n\
         (declare-fun q1 () D)\n\
         (assert (= q0 (mk 0 0 b)))\n\
         (assert (= q1 (mk (so q0) (+ (sl q0) 1) (store (sf q0) (+ (so q0) (+ (sl q0) 1)) 5))))\n\
         (check-sat)\n\
         (get-value ((sl q1) (select (sf q1) 1)))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(out[1], "(((sl q1) 1) ((select (sf q1) 1) 5))", "{out:?}");
}

/// A string-element array, the shape of a TLA+ `Seq(Str)`.
#[test]
fn a_string_array_field_reads_its_string() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype S ((mk (sl Int) (sf (Array Int String)))))\n\
         (declare-fun b () (Array Int String))\n\
         (declare-fun q0 () S)\n\
         (declare-fun q1 () S)\n\
         (assert (= q0 (mk 0 b)))\n\
         (assert (= q1 (mk (+ (sl q0) 1) (store (sf q0) (+ (sl q0) 1) \"issued\"))))\n\
         (check-sat)\n\
         (get-value ((sl q1) (select (sf q1) 1)))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(
        out[1], "(((sl q1) 1) ((select (sf q1) 1) \"issued\"))",
        "{out:?}"
    );
}

/// The query of the issue, as `nixie-tla` writes it for a sequence variable
/// that grows by two appends over three steps, each step a disjunction of
/// equalities with constructor terms over the shared base. The search may
/// decide the base equal to a later `store` (`b = store(store(b, 1, 5), 2,
/// 5)` – the empty sequence's disjunct, false, still has its injectivity
/// atoms), which only the propagated class reading keeps consistent; the
/// model, `(get-value)` of a read through the field, and the base all agree.
#[test]
fn a_sequence_grown_by_two_appends_has_a_consistent_model() {
    let mk = "@tla_x7B@so_x3AInt_x2C@sl_x3AInt_x2C@sf_x3AArr_x28Int_x2CInt_x29_x7D";
    let step = |from: &str, to: &str| {
        format!(
            "(assert (or (and (< (@sl {from}) 2) (= {to} ({mk} (@so {from}) (+ (@sl {from}) 1) \
             (store (@sf {from}) (+ (@so {from}) (+ (@sl {from}) 1)) 5)))) \
             (and (= (@sl {from}) 1) (= ({mk} 0 0 @tla_fun_base_4) {to})) (= {from} {to})))\n"
        )
    };
    let script = format!(
        "(set-logic ALL)\n\
         (declare-datatype {mk} (({mk} (@so Int) (@sl Int) (@sf (Array Int Int)))))\n\
         (declare-fun @tla_fun_base_4 () (Array Int Int))\n\
         (declare-fun q@0 () {mk})\n\
         (declare-fun q@1 () {mk})\n\
         (declare-fun q@2 () {mk})\n\
         (assert (= q@0 ({mk} 0 0 @tla_fun_base_4)))\n\
         {}{}\
         (assert (= 2 (@sl q@2)))\n\
         (check-sat)\n\
         (get-value ((@sl q@1) (@sl q@2) (select (@sf q@2) 1) (select (@sf q@2) 2)))\n",
        step("q@0", "q@1"),
        step("q@1", "q@2"),
    );
    let out = run(&script);
    assert_eq!(out[0], "sat", "{out:?}");
    assert_eq!(
        out[1], "(((@sl q@1) 1) ((@sl q@2) 2) ((select (@sf q@2) 1) 5) ((select (@sf q@2) 2) 5))",
        "{out:?}"
    );
}
