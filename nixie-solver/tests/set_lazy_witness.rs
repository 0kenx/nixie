//! A set equality the formula states only conditionally gets its differing
//! element when a candidate denies it – not at assert time (issue #195).
//!
//! The eager reduction minted a fresh element for every equality between
//! sets, so a transition's disjuncts paid one per assigned variable per
//! disjunct, every set a membership axiom against each, and every counting
//! sum a summand. A cardinality bound on the intersection of a literal with
//! a free set, read by a six-disjunct transition, went past the counting
//! caps and answered `unknown` where the answer is `sat` in half a second.
//! The witness is lazy now: a candidate that denies the equality is given a
//! differing element among the ones the model has, and a fresh one only when
//! none differs. The cardinality reduction reads an opaque set's pin (an
//! asserted equality with a confined term) as an exact count, and the
//! arithmetic front end no longer mints a trichotomy for a definitional
//! equality – an `ite` result or a purification proxy – whose two strict
//! atoms were free decisions the search paid for in every branch.

use nixie_solver::{Context, SolverResult};

fn run(script: &str, max_conflicts: u64) -> Vec<String> {
    let mut context = Context::new();
    context.set_max_conflicts(max_conflicts);
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// The verdict of the script's `check-sat`, wherever a `get-value` follows it.
fn verdict(out: &[String]) -> SolverResult {
    match out
        .iter()
        .map(String::as_str)
        .find(|l| l.starts_with("unsat") || l.starts_with("sat") || l.starts_with("unknown"))
    {
        Some("unsat") => SolverResult::Unsat,
        Some("sat") => SolverResult::Sat,
        _ => SolverResult::Unknown,
    }
}

/// The issue's query: a five-member literal intersected with a free set,
/// its cardinality above two, equated to a state variable a six-disjunct
/// transition reads. Satisfiable (`f = {1, 2, 3}`), and undecided on the
/// tree before: 18 eager witnesses, 41 cone sets, the caps, then `unknown`.
#[test]
fn the_cardinality_of_an_intersection_read_by_a_transition_is_sat() {
    let script = r#"
(set-logic ALL)
(declare-fun Done@0 () (Set Int))
(declare-fun Done@1 () (Set Int))
(declare-fun In@0 () (Set Int))
(declare-fun In@1 () (Set Int))
(declare-fun Out@0 () (Set Int))
(declare-fun Out@1 () (Set Int))
(declare-fun f () (Set Int))
(assert (and (> (set.card (set.inter (set.union (set.union (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3)) (set.singleton 4)) (set.singleton 5)) f)) 2)
            (= (set.inter (set.union (set.union (set.union (set.union (set.singleton 1) (set.singleton 2)) (set.singleton 3)) (set.singleton 4)) (set.singleton 5)) f) In@0)
            (= (as set.empty (Set Int)) Done@0)
            (= (as set.empty (Set Int)) Out@0)))
(assert (or (and (set.member 1 In@0) (= In@1 (set.minus In@0 (set.singleton 1))) (= Done@1 (set.union Done@0 (set.singleton 1))) (= Out@1 (set.union Out@0 (set.singleton 2))))
            (and (set.member 2 In@0) (= In@1 (set.minus In@0 (set.singleton 2))) (= Done@1 (set.union Done@0 (set.singleton 2))) (= Out@1 (set.union Out@0 (set.singleton 4))))
            (and (set.member 3 In@0) (= In@1 (set.minus In@0 (set.singleton 3))) (= Done@1 (set.union Done@0 (set.singleton 3))) (= Out@1 (set.union Out@0 (set.singleton 6))))
            (and (set.member 4 In@0) (= In@1 (set.minus In@0 (set.singleton 4))) (= Done@1 (set.union Done@0 (set.singleton 4))) (= Out@1 (set.union Out@0 (set.singleton 8))))
            (and (set.member 5 In@0) (= In@1 (set.minus In@0 (set.singleton 5))) (= Done@1 (set.union Done@0 (set.singleton 5))) (= Out@1 (set.union Out@0 (set.singleton 10))))
            (and (= (as set.empty (Set Int)) In@0) (= In@0 In@1) (= Done@0 Done@1) (= Out@0 Out@1))))
(check-sat)
"#;
    // 614 conflicts now; the eager encoding did not decide it at any budget
    // under the caps, and 31 467 conflicts without them.
    let out = run(script, 2_000);
    assert_eq!(verdict(&out), SolverResult::Sat, "{out:?}");
}

/// The same intersection with the two values swapped is one array – the
/// control for the array witness, and here a plain cardinality check.
#[test]
fn a_literal_intersected_with_a_free_set_counts_its_known_members() {
    let sat = run(
        "(set-logic ALL)\n\
         (declare-fun f () (Set Int))\n\
         (assert (> (set.card (set.inter (set.union (set.singleton 1) (set.singleton 2)) f)) 1))\n\
         (check-sat)\n\
         (get-value (f))\n",
        1_000,
    );
    assert_eq!(verdict(&sat), SolverResult::Sat, "{sat:?}");
    assert!(
        sat.last()
            .is_some_and(|l| l.contains("1") && l.contains("2")),
        "{sat:?}"
    );
    let unsat = run(
        "(set-logic ALL)\n\
         (declare-fun f () (Set Int))\n\
         (assert (> (set.card (set.inter (set.union (set.singleton 1) (set.singleton 2)) f)) 2))\n\
         (check-sat)\n",
        1_000,
    );
    assert_eq!(verdict(&unsat), SolverResult::Unsat, "{unsat:?}");
}

/// A denied equality whose two sets are one set by commutativity is refuted
/// through its witness: the disjunction needs `s ∪ t ≠ t ∪ s`, no known
/// element differs, and the witness the candidate mints differs nowhere
/// either. The clause is valid, so the search flips the atom and finds the
/// disjunction false. With a true second disjunct the same mint is only a
/// detour, and the model is the obvious one.
#[test]
fn a_denied_equality_of_one_set_written_two_ways_is_refuted_through_its_witness() {
    let unsat = run(
        "(set-logic ALL)\n\
         (declare-fun s () (Set Int))\n\
         (declare-fun t () (Set Int))\n\
         (assert (= s (set.singleton 1)))\n\
         (assert (= t (set.singleton 2)))\n\
         (assert (or (not (= (set.union s t) (set.union t s))) (set.member 3 (as set.empty (Set Int)))))\n\
         (check-sat)\n",
        2_000,
    );
    assert_eq!(verdict(&unsat), SolverResult::Unsat, "{unsat:?}");
    let sat = run(
        "(set-logic ALL)\n\
         (declare-fun s () (Set Int))\n\
         (declare-fun t () (Set Int))\n\
         (assert (= s (set.singleton 1)))\n\
         (assert (= t (set.singleton 2)))\n\
         (assert (or (not (= (set.union s t) (set.union t s))) (set.member 1 (set.union s t))))\n\
         (check-sat)\n",
        2_000,
    );
    assert_eq!(verdict(&sat), SolverResult::Sat, "{sat:?}");
}

/// The asserted disequality keeps its eager witness, and an opaque set
/// pinned by an asserted equality to a confined term has an exact count: a
/// model with no known member cannot satisfy the count through a slack.
#[test]
fn a_pinned_set_has_an_exact_count() {
    let unsat = run(
        "(set-logic ALL)\n\
         (declare-fun In () (Set Int))\n\
         (declare-fun f () (Set Int))\n\
         (declare-fun L () (Set Int))\n\
         (assert (= L (set.union (set.singleton 1) (set.singleton 2))))\n\
         (assert (= In (set.inter L f)))\n\
         (assert (> (set.card In) 2))\n\
         (assert (= (set.card In) 0))\n\
         (check-sat)\n",
        2_000,
    );
    assert_eq!(verdict(&unsat), SolverResult::Unsat, "{unsat:?}");
    let unsat = run(
        "(set-logic ALL)\n\
         (declare-fun a () (Set Int))\n\
         (declare-fun b () (Set Int))\n\
         (assert (= a (set.singleton 1)))\n\
         (assert (= b (set.union (set.singleton 1) (as set.empty (Set Int)))))\n\
         (assert (not (= a b)))\n\
         (check-sat)\n",
        2_000,
    );
    assert_eq!(verdict(&unsat), SolverResult::Unsat, "{unsat:?}");
}

/// Push and pop around a lazy mint: the witness goes with its scope, and a
/// later check in the outer scope is decided as if it had never been.
#[test]
fn a_lazy_witness_is_scoped() {
    let mut context = Context::new();
    context.set_max_conflicts(4_000);
    let out = context
        .execute_script(
            "(set-logic ALL)\n\
             (declare-fun s () (Set Int))\n\
             (declare-fun t () (Set Int))\n\
             (assert (= s (set.singleton 1)))\n\
             (assert (= t (set.singleton 2)))\n\
             (push 1)\n\
             (assert (or (not (= (set.union s t) (set.union t s))) (set.member 3 (as set.empty (Set Int)))))\n\
             (check-sat)\n\
             (pop 1)\n\
             (assert (= (set.card (set.union s t)) 2))\n\
             (check-sat)\n\
             (get-value ((set.card (set.union t s))))\n",
        )
        .expect("script executes");
    let flat: Vec<String> = out
        .iter()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    assert_eq!(
        flat,
        ["unsat", "sat", "(((set.card (set.union t s)) 2))"],
        "{flat:?}"
    );
}
