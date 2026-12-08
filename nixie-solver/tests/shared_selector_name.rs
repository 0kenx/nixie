//! A **field name two datatypes share** resolves by its argument's sort
//! (issue #191).
//!
//! `nixie-tla` names the fields of every sequence sort alike (`@so`, `@sl`,
//! `@sf`), so a query holding two sequence sorts declares each name twice.
//! The parser kept one field sort per name – the last declaration's – so
//! `(f a)` of the first datatype took the second's field sort, and the query
//! answered `unknown` where z3 answers `sat`. Each application now takes the
//! field of its argument's own datatype, whichever was declared last.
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

/// The smallest shape: an `Int` field and a `String` field named alike, the
/// `Int` one read. Answered `unknown` before.
#[test]
fn a_field_name_two_datatypes_declare_has_its_own_sort() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype P ((mk_p (f Int))))\n\
         (declare-datatype S ((mk_s (f String))))\n\
         (declare-fun a () P)\n\
         (declare-fun b () P)\n\
         (assert (= (f a) 4))\n\
         (assert (= b (mk_p (+ (f a) 1))))\n\
         (check-sat)\n\
         (get-value ((f b)))\n");
    assert_eq!(out, ["sat", "(((f b) 5))"], "{out:?}");
}

/// Either declaration order, and both datatypes' fields in one query.
#[test]
fn each_datatype_reads_its_own_field_in_either_order() {
    for (first, second) in [("P", "S"), ("S", "P")] {
        let decl = |name: &str| match name {
            "P" => "(declare-datatype P ((mk_p (n Int) (f Int))))\n",
            _ => "(declare-datatype S ((mk_s (n Int) (f String))))\n",
        };
        let script = format!(
            "(set-logic ALL)\n{}{}\
             (declare-fun p () P)\n\
             (declare-fun s () S)\n\
             (assert (= (f p) (+ (n p) 2)))\n\
             (assert (= (n p) 3))\n\
             (assert (= (f s) \"x\"))\n\
             (assert (= (n s) (f p)))\n\
             (check-sat)\n\
             (get-value ((f p) (f s) (n s)))\n",
            decl(first),
            decl(second)
        );
        let out = run(&script);
        assert_eq!(
            out,
            ["sat", "(((f p) 5) ((f s) \"x\") ((n s) 5))"],
            "{first} then {second}: {out:?}"
        );
    }
}

/// The sequence shape `nixie-tla` emits: two sequence sorts sharing their
/// field names, one appended to. The appended value is read back.
#[test]
fn an_append_to_one_of_two_sequence_sorts_is_read_back() {
    let out = run("(set-logic ALL)\n\
         (declare-datatype R ((mk_r (tag String))))\n\
         (declare-datatype Q ((mk_q (so Int) (sl Int) (sf (Array Int R)))))\n\
         (declare-datatype QS ((mk_qs (so Int) (sl Int) (sf (Array Int String)))))\n\
         (declare-fun a () Q)\n\
         (declare-fun b () Q)\n\
         (assert (= (so a) 0))\n\
         (assert (= (sl a) 0))\n\
         (assert (= b (mk_q (so a) (+ (sl a) 1) (store (sf a) (+ (so a) (+ (sl a) 1)) (mk_r \"x\")))))\n\
         (check-sat)\n\
         (get-value ((sl b) (select (sf b) 1)))\n");
    assert_eq!(
        out,
        ["sat", "(((sl b) 1) ((select (sf b) 1) (mk_r \"x\")))"],
        "{out:?}"
    );
}

/// A shared name applied to a term of neither datatype is an error, not a
/// guess at one of the two fields.
#[test]
fn a_shared_field_name_on_a_foreign_sort_is_an_error() {
    let mut context = Context::new();
    let result = context.execute_script(
        "(set-logic ALL)\n\
         (declare-datatype P ((mk_p (f Int))))\n\
         (declare-datatype S ((mk_s (f String))))\n\
         (declare-fun x () Int)\n\
         (assert (= (f x) 1))\n\
         (check-sat)\n",
    );
    let text = match result {
        Ok(lines) => lines.join("\n"),
        Err(e) => e.to_string(),
    };
    assert!(
        text.contains("selector f is declared by 2 datatypes"),
        "{text}"
    );
}
