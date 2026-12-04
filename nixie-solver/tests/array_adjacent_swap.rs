//! An adjacent store swap between two chains over one base has an exact
//! Boolean equivalence (issue #117): `(= a b)` holds exactly when the two
//! swapped writes touch different cells, or write the same value, or a later
//! write of the shared suffix overwrites the cell.  Two flat clauses state
//! it, where the write-map path guarded `a = b` by both chains' pairwise
//! index distinctness and the witness clause unfolded the chains.

use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut ctx = Context::new();
    ctx.execute_script(script).expect("script must execute")
}

fn verdicts(script: &str) -> Vec<String> {
    script
        .split("(check-sat)")
        .count()
        .checked_sub(1)
        .map(|n| {
            let out = run(script);
            out.iter()
                .filter(|l| matches!(l.trim(), "sat" | "unsat" | "unknown"))
                .take(n)
                .cloned()
                .collect()
        })
        .unwrap_or_default()
}

const BASE: &str = "(set-logic QF_AUFLIA)
(declare-fun a () (Array Int Int))
(declare-fun i () Int)
(declare-fun j () Int)
(declare-fun k () Int)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
";

/// The swap outermost: `a = b ↔ i ≠ j ∨ x = y`.  Both polarities, both
/// equal and distinct values, both distinct and coinciding indices – the
/// expected verdict is the arrays' for each combination.
#[test]
fn the_outermost_swap_is_decided_by_its_equivalence() {
    let swapped = "(= (store (store a i x) j y) (store (store a j y) i x))";
    for (pins, equal) in [
        // i = j, x ≠ y: the two writes collide on one cell with two values
        // and nothing overwrites them: the arrays differ.
        ("(assert (= i j)) (assert (not (= x y)))", false),
        // i = j, x = y: the same write twice: equal.
        ("(assert (= i j)) (assert (= x y))", true),
        // i ≠ j: two cells, two writes in either order: equal.
        ("(assert (not (= i j)))", true),
    ] {
        let expected = |asserted_equal: bool| {
            vec![
                if asserted_equal == equal {
                    "sat"
                } else {
                    "unsat"
                }
                .to_string(),
            ]
        };
        let got = verdicts(&format!("{BASE}{pins}\n(assert {swapped})\n(check-sat)\n"));
        assert_eq!(got, expected(true), "a = b asserted with {pins}");
        let got = verdicts(&format!(
            "{BASE}{pins}\n(assert (not {swapped}))\n(check-sat)\n"
        ));
        assert_eq!(got, expected(false), "a ≠ b asserted with {pins}");
    }
}

/// A suffix write masks the only differing cell: with `i = j`, `x ≠ y` and
/// the suffix writing at `k = i`, the two arrays are equal (`sat` for the
/// asserted equality, `unsat` for its negation); with `k ≠ i` the cell
/// survives and the asserted equality is refuted.  A prefix of identical
/// writes changes nothing.
#[test]
fn a_suffix_write_at_the_swapped_cell_masks_the_difference() {
    for base in ["a", "(store a 7 z)"] {
        let left = format!("(store (store (store {base} i x) j y) k z)");
        let right = format!("(store (store (store {base} j y) i x) k z)");
        for (pins, equal) in [
            // the suffix writes at the swapped cell: masked
            (
                "(assert (= i j)) (assert (not (= x y))) (assert (= k i))",
                true,
            ),
            // the suffix writes elsewhere: the cell survives
            (
                "(assert (= i j)) (assert (not (= x y))) (assert (not (= k i)))",
                false,
            ),
        ] {
            let expected = |asserted_equal: bool| {
                vec![
                    if asserted_equal == equal {
                        "sat"
                    } else {
                        "unsat"
                    }
                    .to_string(),
                ]
            };
            let got = verdicts(&format!(
                "{BASE}{pins}\n(assert (= {left} {right}))\n(check-sat)\n"
            ));
            assert_eq!(got, expected(true), "base {base}, {pins}: the equality");
            let got = verdicts(&format!(
                "{BASE}{pins}\n(assert (not (= {left} {right})))\n(check-sat)\n"
            ));
            assert_eq!(got, expected(false), "base {base}, {pins}: the disequality");
        }
    }
}

/// The benchmark family's shape: every intermediate array is a named
/// constant tied to its store by an asserted equality, so the chains are
/// reachable only through the aliases.  With the aliases asserted the
/// swap is recognised through them; with one alias left undecided the
/// chains do not resolve and the ordinary path decides (two writes over
/// two unrelated bases: equal or different as the assertions demand).
#[test]
fn aliased_chains_are_recognised_through_their_asserted_aliases() {
    let script = |aliases: &str, asserted: &str| {
        format!(
            "{BASE}             (declare-fun b1 () (Array Int Int))\n(declare-fun b2 () (Array Int Int))\n\
             (declare-fun c1 () (Array Int Int))\n(declare-fun c2 () (Array Int Int))\n\
             {aliases}             (assert (= c1 (store b1 j y)))\n(assert (= c2 (store b2 i x)))\n\
             (assert (= i j))\n(assert (not (= x y)))\n\
             (assert {asserted})\n(check-sat)\n"
        )
    };
    let both = "(assert (= b1 (store a i x)))\n(assert (= b2 (store a j y)))\n";
    // Through the aliases: c1 = store(store(a, i, x), j, y) and
    // c2 = store(store(a, j, y), i, x) – a swap whose cells collide with
    // two values: they differ, so the equality is refuted.
    assert_eq!(verdicts(&script(both, "(= c1 c2)")), vec!["unsat"]);
    assert_eq!(verdicts(&script(both, "(not (= c1 c2))")), vec!["sat"]);
    // One alias undecided: `b2` is a free array, so the chains do not
    // resolve and no swap is recognised; the ordinary path decides, and the
    // verdict is the same here because the colliding cell carries two values
    // whichever base `c2` writes over.
    let one = "(assert (= b1 (store a i x)))\n";
    assert_eq!(verdicts(&script(one, "(= c1 c2)")), vec!["unsat"]);
    assert_eq!(verdicts(&script(one, "(not (= c1 c2))")), vec!["sat"]);
}

/// Shapes the recognition declines: a swap whose later value differs
/// between the chains, and a rotation of three commuting writes are not
/// adjacent swaps; the ordinary extensionality path decides them, and the
/// verdicts are the arrays'.
#[test]
fn non_swapped_shapes_take_the_ordinary_path() {
    for (name, left, right, pins, equal) in [
        // Same cells, one value differs: the arrays differ at `i` whatever
        // `j` is.
        (
            "differing value",
            "(store (store a i x) j y)",
            "(store (store a j y) i z)",
            "(assert (not (= x z))) (assert (not (= i j)))",
            false,
        ),
        // Three writes rotated over distinct cells: the same map, so the
        // arrays are equal.
        (
            "rotation",
            "(store (store (store a i x) j y) k z)",
            "(store (store (store a j y) k z) i x)",
            "(assert (not (= i j))) (assert (not (= j k))) (assert (not (= i k)))",
            true,
        ),
    ] {
        let expected = |asserted_equal: bool| {
            vec![
                if asserted_equal == equal {
                    "sat"
                } else {
                    "unsat"
                }
                .to_string(),
            ]
        };
        let got = verdicts(&format!(
            "{BASE}{pins}\n(assert (= {left} {right}))\n(check-sat)\n"
        ));
        assert_eq!(got, expected(true), "{name}: the equality");
        let got = verdicts(&format!(
            "{BASE}{pins}\n(assert (not (= {left} {right})))\n(check-sat)\n"
        ));
        assert_eq!(got, expected(false), "{name}: the disequality");
    }
}
