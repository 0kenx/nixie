//! `tests`: tests for `interpolant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::proof::Proof;

#[test]
fn test_partition_creation() {
    let partition = Partition::new(vec![PremiseId(0), PremiseId(1)], vec![PremiseId(2)]);

    assert!(partition.is_a_premise(PremiseId(0)));
    assert!(partition.is_a_premise(PremiseId(1)));
    assert!(partition.is_b_premise(PremiseId(2)));
    assert!(!partition.is_b_premise(PremiseId(0)));
}

#[test]
fn test_color_display() {
    assert_eq!(format!("{}", Color::A), "A");
    assert_eq!(format!("{}", Color::B), "B");
    assert_eq!(format!("{}", Color::AB), "AB");
}

#[test]
fn test_interpolant_creation() {
    let interp = Interpolant::new("(and p q)");
    assert_eq!(interp.formula, "(and p q)");
    // "and" is a keyword and should not be included
    assert!(!interp.symbols.contains("and"));
    assert!(interp.symbols.contains("p"));
    assert!(interp.symbols.contains("q"));
}

#[test]
fn test_interpolant_validity() {
    let interp = Interpolant::new("(and x y)");

    let mut a_symbols = FxHashSet::default();
    a_symbols.insert("x".to_string());
    a_symbols.insert("y".to_string());
    a_symbols.insert("z".to_string());

    let mut b_symbols = FxHashSet::default();
    b_symbols.insert("x".to_string());
    b_symbols.insert("y".to_string());
    b_symbols.insert("w".to_string());

    // x and y are common, so the interpolant is valid
    assert!(interp.is_valid(&a_symbols, &b_symbols));
}

#[test]
fn test_interpolant_invalid() {
    let interp = Interpolant::new("(and x z)");

    let mut a_symbols = FxHashSet::default();
    a_symbols.insert("x".to_string());
    a_symbols.insert("z".to_string());

    let mut b_symbols = FxHashSet::default();
    b_symbols.insert("x".to_string());
    b_symbols.insert("w".to_string());

    // z is not common, so the interpolant is invalid
    assert!(!interp.is_valid(&a_symbols, &b_symbols));
}

#[test]
fn test_extract_symbols() {
    let symbols = extract_symbols("(and x (or y z))");
    // Keywords like "and" and "or" should be excluded
    assert!(!symbols.contains("and"));
    assert!(symbols.contains("x"));
    assert!(!symbols.contains("or"));
    assert!(symbols.contains("y"));
    assert!(symbols.contains("z"));
}

#[test]
fn test_extract_symbols_numbers() {
    let symbols = extract_symbols("(= x 42)");
    assert!(symbols.contains("x"));
    // Numbers should not be included as symbols
    assert!(!symbols.contains("42"));
}

#[test]
fn test_extractor_creation() {
    let partition = Partition::new(vec![PremiseId(0)], vec![PremiseId(1)]);
    let tracker = PremiseTracker::new();
    let extractor = InterpolantExtractor::new(partition, tracker);

    assert_eq!(extractor.colors.len(), 0);
    assert_eq!(extractor.partial_interpolants.len(), 0);
}

#[test]
fn test_non_refutation_is_rejected() {
    let partition = Partition::new(vec![PremiseId(0)], vec![PremiseId(1)]);
    let tracker = PremiseTracker::new();
    let mut extractor = InterpolantExtractor::new(partition, tracker);

    // A lone axiom does not derive the empty clause, so it is not a
    // refutation and must be rejected rather than yield a fabricated
    // interpolant.
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = extractor.extract(&proof);
    assert!(result.is_err());
}

// ========  ========
// Clause / literal parsing
// ========  ========

#[test]
fn test_parse_clause_literals_disjunction() {
    let lits = parse_clause_literals("(or (not p) q)");
    assert_eq!(lits.len(), 2);
    assert_eq!(lits[0].atom, "p");
    assert!(!lits[0].positive);
    assert_eq!(lits[1].atom, "q");
    assert!(lits[1].positive);
}

#[test]
fn test_parse_empty_clause() {
    assert!(parse_clause_literals("false").is_empty());
    assert!(parse_clause_literals("⊥").is_empty());
    assert!(parse_clause_literals("(or)").is_empty());
}

#[test]
fn test_find_pivot_unique() {
    assert_eq!(find_pivot("p", "(not p)"), Some("p".to_string()));
    assert_eq!(find_pivot("p", "(or (not p) q)"), Some("p".to_string()));
}

#[test]
fn test_find_pivot_ambiguous_is_none() {
    // Two complementary pairs -> ambiguous -> refuse.
    assert_eq!(find_pivot("(or p q)", "(or (not p) (not q))"), None);
    // No complementary pair -> none.
    assert_eq!(find_pivot("(or p q)", "(or r s)"), None);
}

// ========  ========
// End-to-end interpolant extraction (exact-formula checks; the full
// A=>I / I&B-UNSAT semantic validation lives in tests/interpolant_mcmillan.rs)
// ========  ========

/// Classic shape: A = p ∧ q, B = ¬p. Interpolant is `p`.
#[test]
fn test_classic_interpolant_is_shared_atom() {
    let mut tracker = PremiseTracker::new();
    let a_p = tracker.add_assertion("p");
    let a_q = tracker.add_assertion("q");
    let b_np = tracker.add_assertion("(not p)");
    let partition = Partition::new(vec![a_p, a_q], vec![b_np]);

    let mut proof = Proof::new();
    let n_p = proof.add_axiom("p");
    let _n_q = proof.add_axiom("q");
    let n_np = proof.add_axiom("(not p)");
    proof.add_inference("resolution", vec![n_p, n_np], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let interp = extractor
        .extract(&proof)
        .expect("classic refutation should interpolate");
    assert_eq!(interp.formula, "p");
    assert!(interp.symbols.contains("p"));
}

/// A-local pivot (`p`) combined with a shared pivot (`q`) yields `q`.
/// A = p ∧ (¬p ∨ q), B = ¬q.
#[test]
fn test_alocal_and_shared_pivot() {
    let mut tracker = PremiseTracker::new();
    let a_p = tracker.add_assertion("p");
    let a_pq = tracker.add_assertion("(or (not p) q)");
    let b_nq = tracker.add_assertion("(not q)");
    let partition = Partition::new(vec![a_p, a_pq], vec![b_nq]);

    let mut proof = Proof::new();
    let n_p = proof.add_axiom("p");
    let n_pq = proof.add_axiom("(or (not p) q)");
    let n_nq = proof.add_axiom("(not q)");
    let n_q = proof.add_inference("resolution", vec![n_p, n_pq], "q");
    proof.add_inference("resolution", vec![n_q, n_nq], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let interp = extractor
        .extract(&proof)
        .expect("refutation should interpolate");
    assert_eq!(interp.formula, "q");
}

/// All input clauses on the A side (A alone is unsat) -> interpolant `false`.
#[test]
fn test_all_a_interpolant_is_false() {
    let mut tracker = PremiseTracker::new();
    let a_p = tracker.add_assertion("p");
    let a_np = tracker.add_assertion("(not p)");
    let partition = Partition::new(vec![a_p, a_np], Vec::new());

    let mut proof = Proof::new();
    let n_p = proof.add_axiom("p");
    let n_np = proof.add_axiom("(not p)");
    proof.add_inference("resolution", vec![n_p, n_np], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let interp = extractor
        .extract(&proof)
        .expect("all-A refutation should interpolate");
    assert_eq!(interp.formula, "false");
    assert!(interp.symbols.is_empty());
}

/// All input clauses on the B side (B alone is unsat) -> interpolant `true`.
#[test]
fn test_all_b_interpolant_is_true() {
    let mut tracker = PremiseTracker::new();
    let b_p = tracker.add_assertion("p");
    let b_np = tracker.add_assertion("(not p)");
    let partition = Partition::new(Vec::new(), vec![b_p, b_np]);

    let mut proof = Proof::new();
    let n_p = proof.add_axiom("p");
    let n_np = proof.add_axiom("(not p)");
    proof.add_inference("resolution", vec![n_p, n_np], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let interp = extractor
        .extract(&proof)
        .expect("all-B refutation should interpolate");
    assert_eq!(interp.formula, "true");
    assert!(interp.symbols.is_empty());
}

/// A non-resolution inference cannot be soundly colored -> honest error.
#[test]
fn test_unsupported_rule_errors() {
    let mut tracker = PremiseTracker::new();
    let a_p = tracker.add_assertion("p");
    let b_np = tracker.add_assertion("(not p)");
    let partition = Partition::new(vec![a_p], vec![b_np]);

    let mut proof = Proof::new();
    let n_p = proof.add_axiom("p");
    let n_np = proof.add_axiom("(not p)");
    // A theory-flavored rule name is not recognized as resolution.
    proof.add_inference("theory-lemma", vec![n_p, n_np], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let err = extractor
        .extract(&proof)
        .expect_err("non-resolution inference should be unsupported");
    assert!(err.contains("unsupported"), "unexpected error: {err}");
}

/// A mixed (AB) axiom cannot be decomposed at a leaf -> honest error.
#[test]
fn test_mixed_axiom_errors() {
    let mut tracker = PremiseTracker::new();
    // A single premise declared to be on *both* sides.
    let shared = tracker.add_assertion("(or p q)");
    let b_np = tracker.add_assertion("(not p)");
    let partition = Partition::new(vec![shared], vec![shared, b_np]);

    let mut proof = Proof::new();
    let n_shared = proof.add_axiom("(or p q)");
    let n_np = proof.add_axiom("(not p)");
    // The AB axiom is an ancestor of the empty-clause root, so building
    // its partial interpolant fails during extraction.
    proof.add_inference("resolution", vec![n_shared, n_np], "false");

    let mut extractor = InterpolantExtractor::new(partition, tracker);
    let err = extractor
        .extract(&proof)
        .expect_err("mixed axiom should be unsupported");
    assert!(
        err.contains("mixes A and B") || err.contains("unsupported"),
        "unexpected error: {err}"
    );
}

/// Build `And(And(... And(Lit) ...))` nested `depth` levels deep, with the
/// plain variant constructor (the normalizing `IForm::and` would flatten
/// the nesting away).
fn deep_iform(depth: usize, leaf: &str) -> IForm {
    let mut node = IForm::Lit(leaf.to_string());
    for _ in 0..depth {
        node = IForm::And(vec![node]);
    }
    node
}

/// An `IForm` is as deep as the refutation it is built from, and `Clone`,
/// `PartialEq` and `Drop` used to be compiler-generated recursive walks.
///
/// Running on a deliberately small (128 KiB) stack: returning at all is the
/// proof. The `Drop`s at the end of the closure are part of the test.
///
/// The stack size and `DEPTH` are scaled together on purpose: what is
/// pinned is the ratio, ~21 bytes per frame, which no real call frame fits
/// into. Never raise one without raising the other.
#[test]
fn test_deep_iform_walks_do_not_overflow() {
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let original = deep_iform(DEPTH, "p");
            let copy = original.clone();
            assert!(copy == original);

            // A difference buried at the very bottom must still be found.
            let other = deep_iform(DEPTH, "q");
            assert!(other != original);

            // Rendering is iterative too, and agrees with the structure.
            let rendered = copy.render();
            assert!(rendered.starts_with("(and (and "));
            assert!(rendered.ends_with(&format!(" p{}", ")".repeat(DEPTH))));
        })
        .expect("thread spawn should succeed");

    handle.join().expect("worker thread should not panic");
}

/// `IForm::and`/`IForm::or` must still flatten, absorb constants and
/// deduplicate after being rewritten to avoid moving out of a type with a
/// manual `Drop`.
#[test]
fn test_iform_and_or_normalization_is_unchanged() {
    let p = || IForm::Lit("p".to_string());
    let q = || IForm::Lit("q".to_string());

    // `true` is absorbed, `false` is annihilating.
    assert!(IForm::and(vec![IForm::True, p()]) == p());
    assert!(IForm::and(vec![p(), IForm::False, q()]) == IForm::False);
    assert!(IForm::and(Vec::new()) == IForm::True);

    assert!(IForm::or(vec![IForm::False, p()]) == p());
    assert!(IForm::or(vec![p(), IForm::True, q()]) == IForm::True);
    assert!(IForm::or(Vec::new()) == IForm::False);

    // Nested conjunctions are flattened, duplicates dropped.
    assert!(IForm::and(vec![IForm::And(vec![p(), q()]), p()]) == IForm::And(vec![p(), q()]));
    assert!(IForm::or(vec![IForm::Or(vec![p(), q()]), q()]) == IForm::Or(vec![p(), q()]));

    // An `Or` inside an `and` is *not* flattened (and vice versa).
    assert!(
        IForm::and(vec![IForm::Or(vec![p(), q()]), p()])
            == IForm::And(vec![IForm::Or(vec![p(), q()]), p()])
    );
}
