//! `tests`: tests for `lfsc`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lfsc_sort_display() {
    assert_eq!(format!("{}", LfscSort::Bool), "bool");
    assert_eq!(format!("{}", LfscSort::Int), "mpz");
    assert_eq!(format!("{}", LfscSort::BitVec(32)), "(bitvec 32)");

    let arrow = LfscSort::Arrow(Box::new(LfscSort::Int), Box::new(LfscSort::Bool));
    assert_eq!(format!("{}", arrow), "(! _ mpz bool)");
}

#[test]
fn test_lfsc_term_display() {
    assert_eq!(format!("{}", LfscTerm::Var("x".to_string())), "x");
    assert_eq!(format!("{}", LfscTerm::IntLit(42)), "42");
    assert_eq!(format!("{}", LfscTerm::True), "tt");
    assert_eq!(format!("{}", LfscTerm::False), "ff");

    let app = LfscTerm::App(
        "add".to_string(),
        vec![LfscTerm::IntLit(1), LfscTerm::IntLit(2)],
    );
    assert_eq!(format!("{}", app), "(add 1 2)");
}

#[test]
fn test_lfsc_declare_sort() {
    let mut proof = LfscProof::new();
    proof.declare_sort("mySort", 0);
    proof.declare_sort("myParam", 1);

    let output = proof.to_string();
    assert!(output.contains("(declare mySort type)"));
    assert!(output.contains("(declare myParam (! _ type type))"));
}

#[test]
fn test_lfsc_declare_const() {
    let mut proof = LfscProof::new();
    proof.declare_const("x", LfscSort::Int);

    let output = proof.to_string();
    assert!(output.contains("(declare x mpz)"));
}

#[test]
fn test_lfsc_check() {
    let mut proof = LfscProof::new();
    proof.check(LfscTerm::Hold(Box::new(LfscTerm::True)));

    let output = proof.to_string();
    assert!(output.contains("(check (holds tt))"));
}

#[test]
fn test_lfsc_boolean_theory() {
    let decls = signatures::boolean_theory();
    assert!(!decls.is_empty());

    // Check that we have the expected declarations
    let names: Vec<_> = decls
        .iter()
        .filter_map(|d| match d {
            LfscDecl::DeclareSort { name, .. } => Some(name.as_str()),
            LfscDecl::DeclareConst { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();

    assert!(names.contains(&"formula"));
    assert!(names.contains(&"true"));
    assert!(names.contains(&"false"));
    assert!(names.contains(&"not"));
    assert!(names.contains(&"and"));
    assert!(names.contains(&"or"));
}

#[test]
fn test_lfsc_proof_clear() {
    let mut proof = LfscProof::new();
    proof.declare_sort("test", 0);
    assert!(!proof.is_empty());

    proof.clear();
    assert!(proof.is_empty());
}

#[test]
fn test_lfsc_lambda() {
    let lambda = LfscTerm::Lambda(
        "x".to_string(),
        Box::new(LfscSort::Int),
        Box::new(LfscTerm::Var("x".to_string())),
    );

    assert_eq!(format!("{}", lambda), "(\\ x mpz x)");
}

#[test]
fn test_lfsc_term_deep_clone_and_drop_small_stack() {
    // `LfscTerm` is public with public variants (unbounded construction)
    // and used to keep the derived recursive `Clone`/`Drop`; either one
    // recursing once per nesting level would overflow the native stack on
    // a term deep enough to build. Both are now iterative (mirroring
    // `InterpolantTerm` in `nixie-proof/src/craig/term.rs`). Run on a
    // deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    //
    // The stack size and `depth` are scaled together on purpose: what is
    // pinned is the ratio, ~21 bytes per frame, which no real call frame
    // fits into. Never raise one without raising the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let depth = 6_250usize;
            let mut term = LfscTerm::Var("x".to_string());
            for _ in 0..depth {
                term = LfscTerm::App("f".to_string(), vec![term]);
            }

            let cloned = term.clone();

            // Walk the spine iteratively to confirm the clone is
            // structurally identical, then let both the original and the
            // clone drop at scope exit -- exercising the iterative `Drop`
            // twice.
            let mut seen = 0usize;
            let mut node = &cloned;
            while let LfscTerm::App(func, args) = node {
                assert_eq!(func, "f");
                assert_eq!(args.len(), 1);
                let Some(first) = args.first() else { break };
                node = first;
                seen += 1;
            }
            assert_eq!(seen, depth);
            assert!(matches!(node, LfscTerm::Var(v) if v == "x"));

            drop(term);
            drop(cloned);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("cloning and dropping a deeply nested LfscTerm must not overflow a 128 KiB stack");
}
