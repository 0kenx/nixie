//! The array ground check indexes its evaluated bit-vector reads by their
//! (array, index value, index width) and answers a read-consistency
//! conflict on the first disagreement (issue #113) – the pair scan it
//! replaces compared every two reads of one array, `n(n−1)/2` unsuccessful
//! comparisons for `n` distinct indices.

use nixie_solver::{Context, SolverResult};

fn run(script: &str) -> SolverResult {
    let mut ctx = Context::new();
    let outputs = ctx.execute_script(script).unwrap_or_default();
    outputs
        .iter()
        .rev()
        .find_map(|line| match line.trim() {
            "sat" => Some(SolverResult::Sat),
            "unsat" => Some(SolverResult::Unsat),
            "unknown" => Some(SolverResult::Unknown),
            _ => None,
        })
        .unwrap_or(SolverResult::Unknown)
}

const PRELUDE: &str = "(set-logic QF_ABV)
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (= x #x05))
";

/// The shape the check exists for: a read at a pinned variable whose value
/// is an expression of the variable, beside a read at the pin's constant
/// with a different value, is `unsat`; with the agreeing value, `sat`.
#[test]
fn a_pinned_index_read_disagreeing_with_the_constant_read_is_unsat() {
    assert_eq!(
        run(&format!(
            "{PRELUDE}\
             (assert (= (select a x) (bvadd x #x01)))\n\
             (assert (= (select a #x05) #x10))\n\
             (check-sat)\n"
        )),
        SolverResult::Unsat
    );
    assert_eq!(
        run(&format!(
            "{PRELUDE}\
             (assert (= (select a x) (bvadd x #x01)))\n\
             (assert (= (select a #x05) #x06))\n\
             (check-sat)\n"
        )),
        SolverResult::Sat
    );
}

/// Unrelated arrays, aliases and unevaluable terms: the same index of
/// another array is no conflict; an alias of the array is the array; an
/// index expression of the pinned variable evaluates; a read whose value is
/// an unpinned variable contributes nothing.
#[test]
fn unrelated_arrays_aliases_and_unevaluable_terms() {
    // Another array at the same index with another value: no conflict.
    assert_eq!(
        run(&format!(
            "{PRELUDE}\
             (assert (= (select a x) (bvadd x #x01)))\n\
             (assert (= (select b #x05) #x10))\n\
             (check-sat)\n"
        )),
        SolverResult::Sat
    );
    // `b` is `a`: the reads disagree → unsat; agreeing → sat.
    for (value, expected) in [("#x10", SolverResult::Unsat), ("#x06", SolverResult::Sat)] {
        assert_eq!(
            run(&format!(
                "{PRELUDE}\
                 (assert (= b a))\n\
                 (assert (= (select b x) (bvadd x #x01)))\n\
                 (assert (= (select a #x05) {value}))\n\
                 (check-sat)\n"
            )),
            expected
        );
    }
    // An index expression of a pinned variable: `bvadd(y #x01)` with
    // y = 4 reads index 5.
    for (value, expected) in [("#x10", SolverResult::Unsat), ("#x06", SolverResult::Sat)] {
        assert_eq!(
            run(&format!(
                "{PRELUDE}\
                 (assert (= y #x04))\n\
                 (assert (= (select a (bvadd y #x01)) (bvadd x #x01)))\n\
                 (assert (= (select a #x05) {value}))\n\
                 (check-sat)\n"
            )),
            expected
        );
    }
    // A value the evaluator cannot pin (an unpinned variable) is no entry:
    // nothing can disagree with it.
    assert_eq!(
        run(&format!(
            "{PRELUDE}\
             (declare-const v (_ BitVec 8))\n\
             (assert (= (select a x) v))\n\
             (assert (= (select a #x05) #x10))\n\
             (check-sat)\n"
        )),
        SolverResult::Sat
    );
    // An index nobody pinned: no entry either.
    assert_eq!(
        run(&format!(
            "{PRELUDE}\
             (declare-const i (_ BitVec 8))\n\
             (assert (= (select a i) #x06))\n\
             (assert (= (select a #x05) #x10))\n\
             (check-sat)\n"
        )),
        SolverResult::Sat
    );
}

/// Many distinct evaluated indices beside one pinned variable: the reads
/// at distinct indices never conflict and the goal is `sat`; a second read
/// disagreeing at one of those indices – first, middle or last – is
/// `unsat`.  The pair scan this replaced compared every two of the 1 024
/// reads: `n(n−1)/2` comparisons, all unsuccessful, on the `sat` case.
#[test]
fn many_distinct_indices_with_a_disagreement_anywhere() {
    for (at, expected) in [
        (u32::MAX, SolverResult::Sat),
        (0, SolverResult::Unsat),
        (512, SolverResult::Unsat),
        (1023, SolverResult::Unsat),
    ] {
        let mut script = format!("{PRELUDE}(assert (= (select a x) #x06))\n");
        for i in 0..1024u32 {
            script.push_str(&format!("(assert (= (select a #x{i:02X}) #x06))\n"));
        }
        if at != u32::MAX {
            script.push_str(&format!("(assert (= (select a #x{at:02X}) #x07))\n"));
        }
        script.push_str("(check-sat)\n");
        assert_eq!(run(&script), expected, "disagreement at {at}");
    }
}
