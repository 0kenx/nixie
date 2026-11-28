//! `tests`: tests for `ground_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::smtlib::{Command, parse_script};

/// Parse a whole SMT-LIB2 script, returning the manager and asserted terms.
fn parse_asserts(src: &str) -> (TermManager, Vec<TermId>) {
    let mut m = TermManager::new();
    let cmds = parse_script(src, &mut m).expect("script parses");
    let mut asserts = Vec::new();
    for cmd in cmds {
        match cmd {
            Command::Assert(t) | Command::AssertNamed(t, _) => asserts.push(t),
            _ => {}
        }
    }
    (m, asserts)
}

fn solve(src: &str) -> GroundStringOutcome {
    let (m, asserts) = parse_asserts(src);
    solve_ground_string(&m, &asserts)
}

#[test]
fn concat_with_pinned_operands() {
    let out = solve(
        r#"(declare-const x String)
               (declare-const y String)
               (assert (= (str.++ x y) "hello"))
               (assert (= x "hel"))
               (assert (= y "lo"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn concat_split_by_lengths() {
    let out = solve(
        r#"(declare-const s String)
               (declare-const t String)
               (assert (= (str.len s) 5))
               (assert (= (str.len t) 3))
               (assert (= (str.++ s t) "worldfoo"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn contains_prefix_length() {
    let out = solve(
        r#"(declare-const s String)
               (assert (str.contains s "test"))
               (assert (str.prefixof "my" s))
               (assert (>= (str.len s) 6))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn suffix_contains_upper_bound() {
    let out = solve(
        r#"(declare-const text String)
               (assert (str.suffixof ".txt" text))
               (assert (str.contains text "file"))
               (assert (<= (str.len text) 15))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn replace_pinned() {
    let out = solve(
        r#"(declare-const input String)
               (declare-const output String)
               (assert (= output (str.replace input "old" "new")))
               (assert (= input "the old way"))
               (assert (= output "the new way"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn regex_digit_suffix_prefix_length() {
    let out = solve(
        r#"(declare-const phone String)
               (assert (str.in_re phone (re.++ (re.* re.allchar) (re.++ (re.range "0" "9") (re.++ (re.range "0" "9") (re.range "0" "9"))))))
               (assert (= (str.len phone) 10))
               (assert (str.prefixof "call" phone))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn regex_lowercase_range_contains() {
    let out = solve(
        r#"(declare-const word String)
               (assert (str.in_re word (re.++ (re.range "a" "z") (re.++ (re.range "a" "z") (re.++ (re.range "a" "z") (re.* (re.range "a" "z")))))))
               (assert (>= (str.len word) 3))
               (assert (<= (str.len word) 8))
               (assert (str.contains word "test"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

#[test]
fn unsat_length_conflict_is_unknown_here() {
    // This procedure never reports Unsat; a length conflict just fails to
    // build a verified model.
    let out = solve(
        r#"(declare-const x String)
               (assert (= (str.len x) 10))
               (assert (= x "short"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Unknown);
}

#[test]
fn empty_pattern_replace_semantics() {
    // str.replace (first) with empty pattern prepends the replacement.
    let out = solve(
        r#"(declare-const r String)
               (assert (= r (str.replace "abc" "" "X")))
               (assert (= r "Xabc"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
    // The wrong reading (unchanged) must NOT verify.
    let bad = solve(
        r#"(declare-const r String)
               (assert (= r (str.replace "abc" "" "X")))
               (assert (= r "abc"))"#,
    );
    assert_eq!(bad, GroundStringOutcome::Unknown);
    // str.replace_all with empty pattern leaves the string unchanged.
    let all = solve(
        r#"(declare-const r String)
               (assert (= r (str.replace_all "abc" "" "X")))
               (assert (= r "abc"))"#,
    );
    assert_eq!(all, GroundStringOutcome::Sat);
}

#[test]
fn contradiction_does_not_verify() {
    // (= s "abc") ∧ (str.contains s "xyz") is unsatisfiable – the ground
    // solver must not fabricate a Sat witness for it.
    let out = solve(
        r#"(declare-const s String)
               (assert (= s "abc"))
               (assert (str.contains s "xyz"))"#,
    );
    assert_eq!(out, GroundStringOutcome::Unknown);
}

#[test]
fn negated_membership_builds_witness() {
    // Not a "cat" but length 3 over {a..z}: some 3-letter word that is not
    // exactly "cat" is a valid witness.
    let out = solve(
        r#"(declare-const w String)
               (assert (not (str.in_re w (str.to_re "cat"))))
               (assert (str.in_re w (re.++ (re.range "a" "z") (re.++ (re.range "a" "z") (re.range "a" "z")))))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);
}

/// Issue #23: a disequality is the one constraint the construction phase
/// does not gather, so an otherwise unconstrained variable defaults to `""`
/// – exactly the value such a formula forbids.  The repair search must
/// re-pick it instead of conceding `Unknown`.
#[test]
fn disequality_repairs_the_default_empty_witness() {
    // "b" != s0 ++ "b" holds for every s0 except "".
    let out = solve(
        r#"(declare-const s0 String)
               (assert (distinct "b" (str.++ s0 "b")))"#,
    );
    assert_eq!(out, GroundStringOutcome::Sat);

    // Two independently free variables.
    let two = solve(
        r#"(declare-const a String)
               (declare-const b String)
               (assert (distinct (str.++ a "x") (str.++ b "x")))"#,
    );
    assert_eq!(two, GroundStringOutcome::Sat);

    // The repair search verifies every candidate against the whole formula,
    // so an unsatisfiable disequality is still not certified.
    let unsat = solve(
        r#"(declare-const s String)
               (assert (= s "abc"))
               (assert (distinct s "abc"))"#,
    );
    assert_eq!(unsat, GroundStringOutcome::Unknown);

    // Nor may repair paper over a contradiction that involves a free
    // variable: no value of s makes `s ++ "b"` both equal and unequal.
    let contradiction = solve(
        r#"(declare-const s String)
               (assert (= (str.++ s "b") "ab"))
               (assert (distinct (str.++ s "b") "ab"))"#,
    );
    assert_eq!(contradiction, GroundStringOutcome::Unknown);
}

/// The repaired witness really is a model: `(get-value ...)`-style
/// inspection of the returned assignment must show a non-default value.
#[test]
fn repaired_witness_is_returned_to_the_caller() {
    let (m, asserts) = parse_asserts(
        r#"(declare-const s0 String)
               (assert (distinct "b" (str.++ s0 "b")))"#,
    );
    let model = solve_ground_string_model(&m, &asserts).expect("a witness is certified");
    let (_, value) = model.first().expect("the witness assigns s0");
    assert!(!value.is_empty(), "witness must not be the empty string");
}

// ========  ========
// Ground evaluation (`eval_ground_bool`) – the refutation direction.
// ========  ========

/// Evaluate the single assertion of `src` as a closed formula.
fn ground(src: &str) -> Option<bool> {
    let (m, asserts) = parse_asserts(src);
    let term = *asserts.first().expect("one assertion");
    eval_ground_bool(&m, term)
}

/// `str.substr`: SMT-LIB gives the empty string for a start index below `0`
/// or at/past the end, and for a length `≤ 0`; otherwise `min(n, |s| - m)`
/// characters from `m`.
#[test]
fn ground_eval_substr_matches_smtlib() {
    assert_eq!(
        ground(r#"(assert (= (str.substr "abcde" 1 3) "bcd"))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abcde" 3 99) "de"))"#),
        Some(true)
    );
    // Issue #23's shape: start == |s|.
    assert_eq!(
        ground(r#"(assert (= (str.substr "aba" 3 1) ""))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "aba" 7 1) ""))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" (- 1) 2) ""))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" 1 (- 2)) ""))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" 1 0) ""))"#),
        Some(true)
    );
    assert_eq!(ground(r#"(assert (= (str.substr "" 0 1) ""))"#), Some(true));
    // …and the negation of each true fact is decided `false`, not unknown.
    assert_eq!(
        ground(r#"(assert (not (= (str.substr "aba" 3 1) "")))"#),
        Some(false)
    );
}

/// A length near `i64::MAX` must not overflow the `i + l` clamp, and an
/// index too large for `i64` is simply out of range.
#[test]
fn ground_eval_substr_extreme_indices() {
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" 1 9223372036854775807) "bc"))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" 92233720368547758070 1) ""))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.substr "abc" (- 92233720368547758070) 1) ""))"#),
        Some(true)
    );
    assert_eq!(saturating_index(&BigInt::from(7)), 7);
    assert!(saturating_index(&(BigInt::from(i64::MAX) * 4)) == i64::MAX);
    assert!(saturating_index(&(BigInt::from(i64::MIN) * 4)) == i64::MIN);
}

/// `str.at s i` is `str.substr s i 1`, so an out-of-range index is `""`.
#[test]
fn ground_eval_at_matches_smtlib() {
    assert_eq!(ground(r#"(assert (= (str.at "abc" 1) "b"))"#), Some(true));
    assert_eq!(ground(r#"(assert (= (str.at "abc" 3) ""))"#), Some(true));
    assert_eq!(
        ground(r#"(assert (= (str.at "abc" (- 1)) ""))"#),
        Some(true)
    );
}

/// `str.indexof s t m`: smallest occurrence at or after `m`, `-1` when
/// `m ∉ [0, |s|]` or `t` does not occur.  The empty needle occurs at every
/// position, so the answer is `m` itself – including `m = |s|`.
#[test]
fn ground_eval_indexof_matches_smtlib() {
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abcabc" "abc" 0) 0))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abcabc" "abc" 1) 3))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abc" "z" 0) (- 1)))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abc" "" 2) 2))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abc" "" 3) 3))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abc" "" 4) (- 1)))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "abc" "a" (- 1)) (- 1)))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.indexof "ab" "abc" 0) (- 1)))"#),
        Some(true)
    );
}

/// `str.to_int` is `-1` for anything that is not a non-empty digit word –
/// including a leading sign – while leading zeros are fine.
/// `str.from_int` is `""` for negatives and has no leading zeros.
#[test]
fn ground_eval_int_conversions_match_smtlib() {
    assert_eq!(ground(r#"(assert (= (str.to_int "42") 42))"#), Some(true));
    assert_eq!(ground(r#"(assert (= (str.to_int "0042") 42))"#), Some(true));
    assert_eq!(ground(r#"(assert (= (str.to_int "") (- 1)))"#), Some(true));
    assert_eq!(
        ground(r#"(assert (= (str.to_int "12a") (- 1)))"#),
        Some(true)
    );
    assert_eq!(
        ground(r#"(assert (= (str.to_int "-7") (- 1)))"#),
        Some(true)
    );
    assert_eq!(ground(r#"(assert (= (str.from_int 42) "42"))"#), Some(true));
    assert_eq!(ground(r#"(assert (= (str.from_int 0) "0"))"#), Some(true));
    assert_eq!(
        ground(r#"(assert (= (str.from_int (- 3)) ""))"#),
        Some(true)
    );
    assert_eq!(ground(r#"(assert (= (int.to.str 7) "7"))"#), Some(true));
}

/// A `distinct` is refuted as soon as *two* operands are known equal, even
/// when a third operand is an unassigned variable.
#[test]
fn ground_eval_distinct_short_circuits_on_a_known_pair() {
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (distinct (str.substr "aba" 3 1) "" s))"#
        ),
        Some(false)
    );
    // With no known-equal pair the presence of a variable is undecidable.
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (distinct "a" "b" s))"#
        ),
        None
    );
}

/// A variable anywhere in the term makes the evaluation undecided – the
/// empty model must never invent a value.
#[test]
fn ground_eval_declines_open_terms() {
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (= (str.len s) 3))"#
        ),
        None
    );
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (str.contains s "a"))"#
        ),
        None
    );
    // Three-valued short-circuiting still decides a conjunction with one
    // definitely-false ground conjunct.
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (and (= s "a") (= (str.len "ab") 3)))"#
        ),
        Some(false)
    );
    // …but not one whose only ground conjunct is true.
    assert_eq!(
        ground(
            r#"(declare-const s String)
                   (assert (and (= s "a") (= (str.len "ab") 2)))"#
        ),
        None
    );
}
