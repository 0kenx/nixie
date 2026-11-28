//! `tests`: tests for `quantifier`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_quant_var_creation() {
    let var = QuantVar::new("x", "Int");
    assert_eq!(var.name, "x");
    assert_eq!(var.sort, "Int");
    assert_eq!(format!("{}", var), "(x Int)");
}

#[test]
fn test_forall_formula() {
    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> x 0)");

    assert!(formula.is_forall());
    assert!(!formula.is_exists());
    assert_eq!(formula.body(), "(> x 0)");
    assert_eq!(formula.vars().len(), 1);

    let display = format!("{}", formula);
    assert!(display.contains("forall"));
    assert!(display.contains("x Int"));
}

#[test]
fn test_exists_formula() {
    let vars = vec![QuantVar::new("y", "Real")];
    let formula = QuantifiedFormula::exists(vars, "(= y 5.0)");

    assert!(!formula.is_forall());
    assert!(formula.is_exists());
    assert_eq!(formula.body(), "(= y 5.0)");

    let display = format!("{}", formula);
    assert!(display.contains("exists"));
}

#[test]
fn test_instantiation_creation() {
    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> x 0)");

    let mut sub = Substitution::default();
    sub.insert("x".to_string(), "5".to_string());

    let inst = Instantiation::new(formula, sub, "(> 5 0)");
    assert_eq!(inst.instantiated, "(> 5 0)");
}

#[test]
fn test_instantiation_apply() {
    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> x 0)");

    let mut sub = Substitution::default();
    sub.insert("x".to_string(), "42".to_string());

    let inst = Instantiation::new(formula, sub, "(> 42 0)");
    let result = inst.apply_substitution();
    assert!(result.contains("42"));
}

#[test]
fn test_quantifier_recorder_forall() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("true");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> x 0)");

    let mut sub = Substitution::default();
    sub.insert("x".to_string(), "5".to_string());

    let node = recorder.record_forall_inst(&mut proof, formula, sub);

    assert_eq!(recorder.len(), 1);
    assert!(!recorder.is_empty());
    // The instantiated conclusion is computed from the substitution, not
    // separately supplied -- confirm it actually reflects it.
    let conclusion = proof
        .get_node(node)
        .expect("just-added node must exist")
        .conclusion();
    assert!(conclusion.contains("(> 5 0)"));
}

#[test]
fn test_quantifier_recorder_exists() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("(> 5 0)");
    let root = proof.root().expect("test operation should succeed");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::exists(vars, "(> x 0)");

    let mut witness = Substitution::default();
    witness.insert("x".to_string(), "5".to_string());

    let _node = recorder
        .record_exists_intro(&mut proof, formula, witness, root)
        .expect("premise (> 5 0) genuinely witnesses (exists x (> x 0)) at x = 5");

    assert_eq!(proof.node_count(), 2);
}

/// The bug this method's "# Errors" doc comment documents: a premise
/// that does not actually establish the witness-instantiated body must
/// be rejected, not silently accepted as if it did.
#[test]
fn test_quantifier_recorder_exists_rejects_mismatched_witness() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    // Premise establishes (> 5 0), but the witness below claims x = 7,
    // i.e. the instantiated body should be (> 7 0) -- a different
    // conclusion the premise does not actually establish.
    proof.add_axiom("(> 5 0)");
    let root = proof.root().expect("test operation should succeed");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::exists(vars, "(> x 0)");

    let mut witness = Substitution::default();
    witness.insert("x".to_string(), "7".to_string());

    let result = recorder.record_exists_intro(&mut proof, formula, witness, root);
    assert!(
        matches!(result, Err(QuantifierProofError::WitnessMismatch { .. })),
        "a premise that does not establish the witness-instantiated body \
             must be rejected: {result:?}"
    );
}

/// Companion: a `premise` that does not exist in `proof` at all must
/// also be rejected, not (for instance) panic or fabricate a match.
#[test]
fn test_quantifier_recorder_exists_rejects_missing_premise() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("(> 5 0)");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::exists(vars, "(> x 0)");
    let mut witness = Substitution::default();
    witness.insert("x".to_string(), "5".to_string());

    // A node ID from nowhere: this proof only ever had one node added,
    // at ID 0.
    let bogus_premise = ProofNodeId(9999);
    let result = recorder.record_exists_intro(&mut proof, formula, witness, bogus_premise);
    assert!(
        matches!(result, Err(QuantifierProofError::MissingPremise(_))),
        "a nonexistent premise must be rejected: {result:?}"
    );
}

#[test]
fn test_quantifier_recorder_skolem() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("true");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::exists(vars, "(> x 0)");

    let _node = recorder
        .record_skolemization(&mut proof, formula, vec!["sk_x".to_string()])
        .expect("one Skolem term for one bound variable must be accepted");

    assert_eq!(proof.node_count(), 2);
}

/// The bug this method's "# Errors" doc comment documents: a Skolem-term
/// count that does not match the existential's bound-variable count
/// must be rejected, not silently embedded via `{:?}` regardless.
#[test]
fn test_quantifier_recorder_skolem_rejects_arity_mismatch() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("true");

    let vars = vec![QuantVar::new("x", "Int"), QuantVar::new("y", "Int")];
    let formula = QuantifiedFormula::exists(vars, "(> (+ x y) 0)");

    // Two bound variables, only one Skolem term supplied.
    let result = recorder.record_skolemization(&mut proof, formula, vec!["sk_x".to_string()]);
    assert!(
        matches!(
            result,
            Err(QuantifierProofError::SkolemArityMismatch { vars: 2, terms: 1 })
        ),
        "a Skolem-term/bound-variable arity mismatch must be rejected: {result:?}"
    );
}

#[test]
fn test_quantifier_recorder_dedup() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("true");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars.clone(), "(> x 0)");

    let mut sub = Substitution::default();
    sub.insert("x".to_string(), "5".to_string());

    let node1 = recorder.record_forall_inst(&mut proof, formula.clone(), sub.clone());
    let formula2 = QuantifiedFormula::forall(vars, "(> x 0)");
    let node2 = recorder.record_forall_inst(&mut proof, formula2, sub);

    assert_eq!(node1, node2);
    assert_eq!(recorder.len(), 1);
}

#[test]
fn test_quantifier_recorder_clear() {
    let mut recorder = QuantifierProofRecorder::new();
    let mut proof = Proof::new();
    proof.add_axiom("true");

    let vars = vec![QuantVar::new("x", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> x 0)");

    let mut sub = Substitution::default();
    sub.insert("x".to_string(), "5".to_string());

    recorder.record_forall_inst(&mut proof, formula, sub);
    assert_eq!(recorder.len(), 1);

    recorder.clear();
    assert_eq!(recorder.len(), 0);
    assert!(recorder.is_empty());
}

#[test]
fn test_ematch_pattern_creation() {
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    assert_eq!(pattern.pattern, "(f x)");
    assert_eq!(pattern.vars.len(), 1);
}

#[test]
fn test_ematch_simple_var_binding() {
    // PF-05 regression: e-matching must actually unify, not always
    // return None.
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    let subst = pattern
        .matches("(f a)")
        .expect("pattern (f x) should match ground term (f a)");
    assert_eq!(subst.get("x").map(String::as_str), Some("a"));
}

#[test]
fn test_ematch_nested_term() {
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    let subst = pattern
        .matches("(f (g a b))")
        .expect("pattern (f x) should match a compound argument");
    assert_eq!(subst.get("x").map(String::as_str), Some("(g a b)"));
}

#[test]
fn test_ematch_functor_mismatch_fails() {
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    assert!(pattern.matches("(g a)").is_none());
}

#[test]
fn test_ematch_arity_mismatch_fails() {
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    assert!(pattern.matches("(f a b)").is_none());
}

#[test]
fn test_ematch_repeated_var_must_be_consistent() {
    // (f x x) only matches ground terms whose two arguments are equal.
    let pattern = EMatchPattern::new("(f x x)", vec!["x".to_string()]);
    assert!(pattern.matches("(f a a)").is_some());
    assert!(pattern.matches("(f a b)").is_none());
}

#[test]
fn test_ematch_multiple_vars_and_constants() {
    let pattern = EMatchPattern::new("(h x c y)", vec!["x".to_string(), "y".to_string()]);
    let subst = pattern
        .matches("(h a c b)")
        .expect("constants must match literally while x, y bind");
    assert_eq!(subst.get("x").map(String::as_str), Some("a"));
    assert_eq!(subst.get("y").map(String::as_str), Some("b"));

    // A mismatched literal constant position must fail.
    assert!(pattern.matches("(h a d b)").is_none());
}

#[test]
fn test_ematch_malformed_input_fails_gracefully() {
    let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
    assert!(pattern.matches("(f a").is_none());
    assert!(pattern.matches("f a)").is_none());
}

/// Build `(f (f ... (f a) ...))` nested `depth` levels deep.
#[cfg(test)]
fn nested_sexpr(depth: usize, leaf: &str) -> String {
    let mut s = String::with_capacity(depth * 4 + leaf.len() + 1);
    for _ in 0..depth {
        s.push_str("(f ");
    }
    s.push_str(leaf);
    for _ in 0..depth {
        s.push(')');
    }
    s
}

/// A deeply nested pattern/term pair must unify without overflowing the
/// native stack: `SExpr::parse_tokens`, `EMatchPattern::unify`,
/// `SExpr::to_string_repr` and `SExpr`'s `Drop` are all iterative.
///
/// Running on a deliberately small (128 KiB) stack: returning at all is the
/// proof. Every one of those four walks used to be recursive, so this
/// covers all of them at once -- the binding for `x` is produced by
/// `to_string_repr`, and both parsed trees are dropped on the way out.
///
/// The stack size and `DEPTH` are scaled together on purpose: what is
/// pinned is the ratio, ~21 bytes per frame, which no real call frame fits
/// into. Never raise one without raising the other.
#[test]
fn test_ematch_deeply_nested_does_not_overflow() {
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let pattern = EMatchPattern::new(nested_sexpr(DEPTH, "x"), vec!["x".to_string()]);
            let term = nested_sexpr(DEPTH, "a");

            let subst = pattern
                .matches(&term)
                .expect("a deeply nested term should match its own shape");
            assert_eq!(subst.get("x").map(String::as_str), Some("a"));

            // A mismatch buried at the bottom must be reported, not lost.
            let mismatch = nested_sexpr(DEPTH, "(g a)");
            let unbound = EMatchPattern::new(nested_sexpr(DEPTH, "b"), Vec::new());
            assert!(unbound.matches(&mismatch).is_none());
        })
        .expect("thread spawn should succeed");

    handle.join().expect("worker thread should not panic");
}

/// A deeply nested *binding* exercises `to_string_repr` on a big subterm:
/// the variable binds to the whole nested tail, which must be rendered
/// iteratively.
///
/// Same 128 KiB / `DEPTH` pairing as above: the ~21 bytes-per-frame ratio is
/// what makes a surviving native recursion impossible.
#[test]
fn test_ematch_deep_binding_is_rendered_iteratively() {
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let pattern = EMatchPattern::new("(f x)", vec!["x".to_string()]);
            let term = format!("(f {})", nested_sexpr(DEPTH, "a"));

            let subst = pattern.matches(&term).expect("pattern should match");
            let bound = subst.get("x").cloned().unwrap_or_default();
            assert_eq!(bound, nested_sexpr(DEPTH, "a"));
        })
        .expect("thread spawn should succeed");

    handle.join().expect("worker thread should not panic");
}

/// Repeated variables must still be checked for consistency after the
/// conversion to a worklist, including when the second occurrence is
/// reached only after other arguments have already bound.
#[test]
fn test_ematch_worklist_preserves_left_to_right_binding() {
    let pattern = EMatchPattern::new("(f x (g x) y)", vec!["x".to_string(), "y".to_string()]);

    let subst = pattern
        .matches("(f a (g a) (h b))")
        .expect("consistent bindings should unify");
    assert_eq!(subst.get("x").map(String::as_str), Some("a"));
    assert_eq!(subst.get("y").map(String::as_str), Some("(h b)"));

    // Inconsistent second occurrence of `x`.
    assert!(pattern.matches("(f a (g c) (h b))").is_none());
}

#[test]
fn test_multiple_vars() {
    let vars = vec![QuantVar::new("x", "Int"), QuantVar::new("y", "Int")];
    let formula = QuantifiedFormula::forall(vars, "(> (+ x y) 0)");

    assert_eq!(formula.vars().len(), 2);

    let display = format!("{}", formula);
    assert!(display.contains("(x Int)"));
    assert!(display.contains("(y Int)"));
}
