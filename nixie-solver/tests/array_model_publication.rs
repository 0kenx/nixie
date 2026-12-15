//! What a `sat` publishes for an array goal: a read no asserted lemma
//! carries adds no point to an array, and a `store` chain is followed to its
//! base however long it is (issue #159).
//!
//! Both shapes answered `sat` in the search and `unknown` from the honesty
//! net: the published model read an assertion false.  An element of an
//! uninterpreted sort has no literal, so the model names it by a witness per
//! congruence class, and the array renderer prints every `select` term in the
//! term manager as a point of the class it reads.  The encoder mints an
//! extensionality witness and its two reads for every array-sorted equality it
//! encodes, and a pair nothing separates leaves those reads in the manager
//! unasserted and outside the congruence closure: each was a class of its
//! own, got a witness of its own, and printed as a point of its array.  Two
//! rows that one assertion made equal outside their writes then printed apart
//! at every such point.  The renderer also followed a chain of stores under
//! the limit meant for an array-of-arrays *range*, so a 50-link chain
//! published its 33rd link without the base's entries.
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

/// The nested store equality of the issue: `N` is `M` with its row at `b0`
/// written at `o0` and its row at `b1` written again at `o1`.  The two rows
/// the equation makes equal outside `o0` and `o1` printed apart at every
/// index an unasserted witness read named.
#[test]
fn a_nested_store_equality_publishes_one_model_of_its_two_rows() {
    let out = run("(set-logic QF_AUFLIA)\n\
         (declare-sort I 0)(declare-sort E 0)\n\
         (declare-fun c16 () E)(declare-fun xx () E)\n\
         (declare-fun M () (Array I (Array I E)))\n\
         (declare-fun N () (Array I (Array I E)))\n\
         (declare-fun b0 () I)(declare-fun o0 () I)(declare-fun b1 () I)(declare-fun o1 () I)\n\
         (assert (let ((M1 (store M b0 (store (select M b0) o0 c16))))\n\
           (= N (store M1 b1 (store (select M1 b1) o1 xx)))))\n\
         (check-sat)\n\
         (get-model)\n");
    assert_eq!(out[0], "sat", "{out:?}");
    assert!(
        out[1].starts_with("(model"),
        "the model is published, not withheld: {out:?}"
    );
}

/// The same goal with the rows read at an index that is neither write: the
/// two reads are one point of one row, and `(get-value)` prints one element
/// for both.
#[test]
fn reads_of_the_two_rows_outside_the_writes_agree() {
    let out = run("(set-logic QF_AUFLIA)\n\
         (declare-sort I 0)(declare-sort E 0)\n\
         (declare-fun c16 () E)(declare-fun xx () E)(declare-fun k () I)\n\
         (declare-fun M () (Array I (Array I E)))\n\
         (declare-fun N () (Array I (Array I E)))\n\
         (declare-fun b0 () I)(declare-fun o0 () I)(declare-fun b1 () I)(declare-fun o1 () I)\n\
         (assert (let ((M1 (store M b0 (store (select M b0) o0 c16))))\n\
           (= N (store M1 b1 (store (select M1 b1) o1 xx)))))\n\
         (assert (not (= k o0)))\n\
         (assert (not (= k o1)))\n\
         (check-sat)\n\
         (get-value ((select (select M b0) k) (select (select N b1) k)))\n");
    assert_eq!(out[0], "sat", "{out:?}");
    let line = &out[1];
    let witnesses: Vec<&str> = line
        .split(['(', ')', ' '])
        .filter(|w| w.starts_with("@uc_E_"))
        .collect();
    assert_eq!(witnesses.len(), 2, "{line:?}");
    assert_eq!(witnesses[0], witnesses[1], "one point, one value: {line:?}");
}

/// A chain of stores past the range-nesting limit keeps the base's entries:
/// the 40th link still reads the base's point at 33.  A chain 50 links long
/// published its 33rd link without them.
#[test]
fn a_long_store_chain_keeps_its_base_entries() {
    let mut script = String::from(
        "(set-logic QF_AUFLIA)\n\
         (declare-fun a1 () (Array Int Int))\n\
         (assert (= (select a1 33) (- 3)))\n\
         (assert (= (select a1 32) (- 2)))\n",
    );
    let links = 40;
    for k in 2..=links {
        script.push_str(&format!("(declare-fun a{k} () (Array Int Int))\n"));
        // Each link writes an index of its own, far from the base's two.
        let at = 100 + k;
        script.push_str(&format!("(assert (= a{k} (store a{} {at} {at})))\n", k - 1));
    }
    script.push_str(&format!(
        "(assert (= (select a{links} 33) (- 3)))\n\
         (check-sat)\n\
         (get-value ((select a{links} 33) (select a{links} 32)))\n"
    ));
    let out = run(&script);
    assert_eq!(
        out,
        [
            "sat".to_string(),
            format!("(((select a{links} 33) -3) ((select a{links} 32) -2))"),
        ],
        "{out:?}"
    );
}
