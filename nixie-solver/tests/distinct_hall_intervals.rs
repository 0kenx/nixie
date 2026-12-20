//! Hall's condition for an integer `distinct` over bounded arguments: more
//! than `b − a + 1` arguments confined to `[a, b]` cannot be pairwise
//! distinct (issue #218).
//!
//! The clause is asserted before the search, so a refuted root propagates at
//! the root.  Every test here that answers `unsat` does so without a
//! decision; the satisfiable siblings show the rule concludes nothing where
//! there is room to spare, where a guard leaves the bounds unasserted, where
//! the `distinct` is negated, or where an argument is not bounded.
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

/// The issue's family: `n` integers, the first `n − 2` confined to
/// `[0, n − 4]` and the last two to `[0, n + 50]`, all distinct.  With
/// `room` the third-to-last argument gets one more value.
fn family(n: usize, room: bool) -> String {
    let mut s = String::from("(set-logic QF_LIA)\n");
    for i in 0..n {
        s.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    for i in 0..n {
        let mut hi = if i < n - 2 { n - 4 } else { n + 50 };
        if room && i == n - 3 {
            hi += 1;
        }
        s.push_str(&format!("(assert (and (<= 0 x{i}) (<= x{i} {hi})))\n"));
    }
    s.push_str("(assert (distinct");
    for i in 0..n {
        s.push_str(&format!(" x{i}"));
    }
    s.push_str("))\n(check-sat)\n");
    s
}

/// n = 8 is refuted by the search alone; the larger ones were `unknown`, and
/// are now refuted at the root.
#[test]
fn the_four_originals_are_unsat() {
    for n in [8, 10, 12, 16] {
        let out = run(&family(n, false));
        assert_eq!(out, ["unsat"], "n = {n}: {out:?}");
    }
}

/// One more value in the window: satisfiable, with a model of distinct
/// values the publication check accepts.
#[test]
fn the_control_with_room_to_spare_is_sat() {
    let out = run(&format!("{}(get-model)\n", family(10, true)));
    assert_eq!(out[0], "sat", "{out:?}");
    let printed = out[1..]
        .iter()
        .map(|l| l.matches("(define-fun x").count())
        .sum::<usize>();
    assert_eq!(printed, 10, "{out:?}");
}

/// A negated `distinct` asserts a collision; the clause is satisfied by its
/// negated head alone.
#[test]
fn a_negated_distinct_is_no_confinement() {
    let out = run("(set-logic QF_LIA)\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
         (assert (and (<= 0 x) (<= x 1)))\n\
         (assert (and (<= 0 y) (<= y 1)))\n\
         (assert (and (<= 0 z) (<= z 1)))\n\
         (assert (not (distinct x y z)))\n\
         (check-sat)\n");
    assert_eq!(out, ["sat"], "{out:?}");
}

/// Bounds under a guard conclude nothing while the guard is false, and
/// refute once it holds.
#[test]
fn bounds_under_a_guard_follow_the_guard() {
    let defs = "(set-logic QF_LIA)\n\
        (declare-const g Bool)\n\
        (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
        (assert (=> g (and (<= 0 x) (<= x 1) (<= 0 y) (<= y 1) (<= 0 z) (<= z 1))))\n\
        (assert (distinct x y z))\n";
    let guarded = run(&format!("{defs}(assert (not g))\n(check-sat)\n"));
    assert_eq!(guarded, ["sat"], "{guarded:?}");
    let taken = run(&format!("{defs}(assert g)\n(check-sat)\n"));
    assert_eq!(taken, ["unsat"], "{taken:?}");
}

/// Strict bounds take the first integer they admit, negative ends are read
/// as they are, and a numeral on the left of a comparison bounds the
/// variable on its right: three arguments each confined to `{-2, -1}`,
/// spelled three ways, against a window of two.
#[test]
fn strict_negative_and_reversed_bounds() {
    let strict = "(set-logic QF_LIA)\n\
        (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
        (assert (> x (- 3)))(assert (< x 0))\n\
        (assert (>= y (- 3)))(assert (not (= y (- 3))))(assert (< y 0))\n\
        (assert (< (- 3) z))(assert (> 0 z))\n\
        (assert (distinct x y z))\n";
    let out = run(&format!("{strict}(check-sat)\n"));
    assert_eq!(out, ["unsat"], "{out:?}");
    // One more value for the first argument: satisfiable.
    let widened = strict.replace("(assert (< x 0))", "(assert (<= x 0))");
    let out = run(&format!("{widened}(check-sat)\n"));
    assert_eq!(out, ["sat"], "{out:?}");
}

/// An argument without both bounds takes part in no window.
#[test]
fn an_unbounded_argument_is_outside_every_window() {
    let out = run("(set-logic QF_LIA)\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
         (assert (and (<= 0 x) (<= x 1)))\n\
         (assert (and (<= 0 y) (<= y 1)))\n\
         (assert (>= z 0))\n\
         (assert (distinct x y z))\n\
         (check-sat)\n");
    assert_eq!(out, ["sat"], "{out:?}");
}

/// An exclusion only removes values.  One on a single argument leaves the
/// window with room, and the rule is silent; on all three it empties the
/// window of the one value that was needed, which the search then finds –
/// the rule reading intervals, not exclusions, concludes nothing either way.
#[test]
fn exclusions_inside_the_window_change_nothing() {
    let defs = "(set-logic QF_LIA)\n\
        (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
        (assert (and (<= 0 x) (<= x 2)))\n\
        (assert (and (<= 0 y) (<= y 2)))\n\
        (assert (and (<= 0 z) (<= z 2)))\n\
        (assert (distinct x y z))\n";
    let one = run(&format!("{defs}(assert (not (= y 1)))\n(check-sat)\n"));
    assert_eq!(one, ["sat"], "{one:?}");
    let all = run(&format!(
        "{defs}(assert (not (= x 1)))\n(assert (not (= y 1)))\n(assert (not (= z 1)))\n(check-sat)\n"
    ));
    assert_eq!(all, ["unsat"], "{all:?}");
}

/// The clause lives in its scope: after a `pop` the same assertions refute
/// again, the key having gone with the clause.
#[test]
fn the_clause_is_retracted_with_its_scope_and_reasserted() {
    let out = run("(set-logic QF_LIA)\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
         (assert (distinct x y z))\n\
         (push 1)\n\
         (assert (and (<= 0 x) (<= x 1)))\n\
         (assert (and (<= 0 y) (<= y 1)))\n\
         (assert (and (<= 0 z) (<= z 1)))\n\
         (check-sat)\n\
         (pop 1)\n\
         (check-sat)\n\
         (push 1)\n\
         (assert (and (<= 0 x) (<= x 1)))\n\
         (assert (and (<= 0 y) (<= y 1)))\n\
         (assert (and (<= 0 z) (<= z 1)))\n\
         (check-sat)\n\
         (pop 1)\n\
         (check-sat)\n");
    assert_eq!(out, ["unsat", "sat", "unsat", "sat"], "{out:?}");
}

/// Ends past `i64` are the numerals' own: a window of two values just above
/// `i64::MAX` holds no three arguments, and a window of `2^63` values is
/// read without overflow.
#[test]
fn ends_past_i64_are_exact() {
    let big = "9223372036854775808";
    let tight = format!(
        "(set-logic QF_LIA)\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
         (assert (> x {big}))(assert (<= x (+ {big} 1)))\n\
         (assert (> y {big}))(assert (<= y (+ {big} 1)))\n\
         (assert (> z {big}))(assert (<= z (+ {big} 1)))\n\
         (assert (distinct x y z))\n\
         (check-sat)\n"
    );
    let out = run(&tight);
    assert_eq!(out, ["unsat"], "{out:?}");
    let wide = format!(
        "(set-logic QF_LIA)\n\
         (declare-const x Int)(declare-const y Int)(declare-const z Int)\n\
         (assert (>= x 0))(assert (<= x {big}))\n\
         (assert (>= y 0))(assert (<= y {big}))\n\
         (assert (>= z 0))(assert (<= z {big}))\n\
         (assert (distinct x y z))\n\
         (check-sat)\n"
    );
    let out = run(&wide);
    assert_eq!(out, ["sat"], "{out:?}");
}

/// The core names the `distinct` and the bounds of the overloaded window,
/// and neither of the two wide arguments.
#[test]
fn the_unsat_core_names_the_distinct_and_the_tight_bounds() {
    let mut script = String::from("(set-option :produce-unsat-cores true)\n(set-logic QF_LIA)\n");
    for i in 0..10 {
        script.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    for i in 0..10 {
        let hi = if i < 8 { 6 } else { 60 };
        script.push_str(&format!(
            "(assert (! (and (<= 0 x{i}) (<= x{i} {hi})) :named b{i}))\n"
        ));
    }
    script.push_str("(assert (! (distinct x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) :named d))\n");
    script.push_str("(check-sat)\n(get-unsat-core)\n");
    let out = run(&script);
    assert_eq!(out[0], "unsat", "{out:?}");
    let core: Vec<&str> = out[1]
        .trim_matches(|c| c == '(' || c == ')')
        .split_whitespace()
        .collect();
    assert!(core.contains(&"d"), "{out:?}");
    for i in 0..8 {
        assert!(core.contains(&&*format!("b{i}")), "{out:?}");
    }
    assert!(!core.contains(&"b8") && !core.contains(&"b9"), "{out:?}");
}

/// Groups of three confined to two values, with unrelated bounded variables
/// between them: each group's `distinct` is refuted on its own arguments'
/// bounds, and the bounds on no `distinct`'s argument conclude nothing.  The
/// bounds are read once for every `distinct` together (#264).
#[test]
fn groups_among_unrelated_bounds() {
    let mut script = String::from("(set-logic QF_LIA)\n");
    for g in 0..40 {
        for j in 0..3 {
            script.push_str(&format!("(declare-const x{g}_{j} Int)\n"));
        }
        script.push_str(&format!("(declare-const y{g} Int)\n"));
    }
    for g in 0..40 {
        for j in 0..3 {
            script.push_str(&format!("(assert (and (<= 0 x{g}_{j}) (<= x{g}_{j} 1)))\n"));
        }
        script.push_str(&format!("(assert (and (<= 0 y{g}) (<= y{g} 9)))\n"));
        script.push_str(&format!("(assert (distinct x{g}_0 x{g}_1 x{g}_2))\n"));
    }
    script.push_str("(check-sat)\n");
    assert_eq!(run(&script), ["unsat"]);

    // With a third value for every argument there is room for each group.
    script = script.replace("<= x0_0 1)", "<= x0_0 2)");
    for g in 0..40 {
        for j in 0..3 {
            script = script.replace(&format!("(<= x{g}_{j} 1)"), &format!("(<= x{g}_{j} 2)"));
        }
    }
    assert_eq!(run(&script), ["sat"]);
}
