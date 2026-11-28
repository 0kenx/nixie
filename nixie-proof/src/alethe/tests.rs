//! `tests`: tests for `alethe`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_alethe_assume() {
    let mut proof = AletheProof::new();
    let idx = proof.assume("(= x 5)");

    assert_eq!(idx, 1);
    assert_eq!(proof.len(), 1);

    let output = proof.to_string();
    assert!(output.contains("(assume t1 (= x 5))"));
}

#[test]
fn test_alethe_step() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("(or p q)");
    let a2 = proof.assume("(not p)");

    let s1 = proof.step(
        vec!["q".to_string()],
        AletheRule::Resolution,
        vec![a1, a2],
        Vec::new(),
    );

    assert_eq!(s1, 3);
    assert_eq!(proof.len(), 3);

    let output = proof.to_string();
    assert!(output.contains(":rule resolution"));
    assert!(output.contains(":premises (t1 t2)"));
}

#[test]
fn test_alethe_empty_clause() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("p");
    let a2 = proof.assume("(not p)");

    // Empty clause (contradiction)
    proof.step(Vec::new(), AletheRule::Resolution, vec![a1, a2], Vec::new());

    let output = proof.to_string();
    assert!(output.contains("(cl)"));
}

#[test]
fn test_alethe_theory_lemma() {
    let mut proof = AletheProof::new();

    // Theory lemma: x < 5 and x > 10 is unsatisfiable
    proof.step(
        vec!["(not (< x 5))".to_string(), "(not (> x 10))".to_string()],
        AletheRule::LaGeneric,
        Vec::new(),
        Vec::new(),
    );

    let output = proof.to_string();
    assert!(output.contains(":rule la_generic"));
}

#[test]
fn test_alethe_anchor() {
    let mut proof = AletheProof::new();

    let idx = proof.anchor(vec![("x".to_string(), "Int".to_string())]);

    assert_eq!(idx, 1);
    let output = proof.to_string();
    assert!(output.contains("(anchor :step t1 :args ((x Int)))"));
}

#[test]
fn test_alethe_define_fun() {
    let mut proof = AletheProof::new();

    proof.define_fun(
        "f",
        vec![("x".to_string(), "Int".to_string())],
        "Int",
        "(+ x 1)",
    );

    let output = proof.to_string();
    assert!(output.contains("(define-fun f ((x Int)) Int (+ x 1))"));
}

#[test]
fn test_alethe_rule_display() {
    assert_eq!(format!("{}", AletheRule::Resolution), "resolution");
    assert_eq!(format!("{}", AletheRule::LaGeneric), "la_generic");
    assert_eq!(format!("{}", AletheRule::EqTrans), "eq_trans");
}

#[test]
fn test_alethe_clear() {
    let mut proof = AletheProof::new();
    proof.assume("p");
    proof.assume("q");

    assert_eq!(proof.len(), 2);
    proof.clear();
    assert!(proof.is_empty());

    // Next index should reset
    let idx = proof.assume("r");
    assert_eq!(idx, 1);
}
