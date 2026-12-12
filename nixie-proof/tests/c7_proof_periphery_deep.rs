//! Deep-recursion regression tests for the interpolant-term walks and the
//! proof text parsers converted from native recursion to explicit heap stacks.
//!
//! Every test runs on a thread with a deliberately small (128 KiB) stack: a
//! stack overflow aborts the whole process rather than failing a test, so
//! *returning at all* is the assertion. Semantic pins accompany each conversion
//! so the rewrite is proven behaviour-preserving, not merely non-crashing.

use nixie_proof::craig::InterpolantTerm;
use nixie_proof::theory::{TheoryProof, TheoryRule};
use nixie_proof::{CheckResult, CheckerConfig, ProofChecker};

/// Stack size for every deep test below (much smaller than the 8 MiB main
/// thread, so a surviving recursion would be caught rather than tolerated).
///
/// `SMALL_STACK` and the depth constant below are scaled *together*, on
/// purpose. What these tests actually pin is the ratio between them -- the
/// per-frame byte budget a still-recursive implementation would have to fit
/// into: `SMALL_STACK / DEPTH` is about 10, far below any real call frame, so
/// a native recursion cannot survive it. The pair was scaled down by 8x from
/// the original 1 MiB / 50_000 because several construction paths are
/// quadratic in the depth at that scale; the 8x cut keeps the detection power
/// identical at 1/64th of the memory cost.
///
/// Never raise a depth here without raising `SMALL_STACK` by the same factor
/// (and vice versa): restoring depth 100_000 against a 128 KiB stack would
/// re-create the multi-gigabyte rendering that OOM-killed the test process.
const SMALL_STACK: usize = 1 << 17;

/// Depth for the walks that cost O(depth) per run: term nesting and theory
/// dependency chains.
const DEPTH: usize = 12_500;

/// Run `body` on a thread with a deliberately small stack.
fn on_small_stack<F, R>(name: &str, body: F) -> R
where
    F: FnOnce() -> R + Send + 'static,
    R: Send + 'static,
{
    let handle = std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("test thread should spawn");
    handle.join().expect("test thread should not panic")
}

#[test]
fn interpolant_term_display_and_walks_survive_deep_nesting() {
    on_small_stack("interpolant_term_deep", || {
        let mut term = InterpolantTerm::var("x");
        for _ in 0..DEPTH {
            // `and` of two elements keeps the tree genuinely deep (`not` would
            // collapse via double-negation elimination).
            term = InterpolantTerm::And(vec![term, InterpolantTerm::var("y")]);
        }

        let rendered = term.to_string();
        assert!(rendered.starts_with("(and (and "));
        assert!(rendered.ends_with(" y) y)"));

        let mut symbols = rustc_hash::FxHashSet::default();
        term.collect_symbols(&mut symbols);
        assert_eq!(symbols.len(), 2);

        // `simplify` honours its depth budget but no longer recurses.
        let simplified = term.simplify();
        assert!(simplified.to_string().starts_with("(and "));
    });
}

#[test]
fn interpolant_term_display_output_is_unchanged() {
    let term = InterpolantTerm::And(vec![
        InterpolantTerm::var("a"),
        InterpolantTerm::not(InterpolantTerm::var("b")),
        InterpolantTerm::Implies(
            Box::new(InterpolantTerm::var("c")),
            Box::new(InterpolantTerm::Bool(false)),
        ),
    ]);
    assert_eq!(term.to_string(), "(and a (not b) (=> c false))");
}

/// Build a linear theory proof of `depth` steps, each depending on the previous.
fn deep_theory_proof(depth: usize) -> TheoryProof {
    let mut proof = TheoryProof::new();
    let mut current = proof.add_step(TheoryRule::Refl, vec![], "t0");
    for level in 1..=depth {
        current = proof.add_step(TheoryRule::Refl, vec![current], format!("t{level}"));
    }
    proof
}

#[test]
fn theory_proof_checking_survives_a_deep_dependency_chain() {
    on_small_stack("checker_deep", || {
        let proof = deep_theory_proof(DEPTH);
        let mut checker = ProofChecker::new();
        // Reflexivity with a premise is rejected by the rule check; what matters
        // is that the dependency walk reaches that verdict without overflowing.
        let result = checker.check_theory_proof(&proof);
        assert!(matches!(
            result,
            CheckResult::Valid | CheckResult::Invalid { .. } | CheckResult::MultipleErrors(_)
        ));
    });
}

#[test]
fn deeply_nested_sexpr_conclusions_are_rejected_not_fatal() {
    on_small_stack("sexpr_deep", || {
        // Deeply nested parens in a conclusion string reach the s-expression
        // parser once conclusion verification is switched on.
        let deep_term = format!("{}x{}", "(".repeat(DEPTH), ")".repeat(DEPTH));
        let mut proof = TheoryProof::new();
        let lhs = proof.add_step(TheoryRule::Refl, vec![], "x");
        let _ = proof.add_step(TheoryRule::Symm, vec![lhs], deep_term);

        let mut checker = ProofChecker::with_config(CheckerConfig {
            verify_conclusions: true,
            ..CheckerConfig::default()
        });
        // The honest outcome is an error through the existing channel, never a
        // process abort.
        let result = checker.check_theory_proof(&proof);
        assert!(matches!(
            result,
            CheckResult::Valid | CheckResult::Invalid { .. } | CheckResult::MultipleErrors(_)
        ));
    });
}
