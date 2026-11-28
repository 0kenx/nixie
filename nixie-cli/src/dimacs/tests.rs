//! `tests`: tests for `dimacs`, kept in a file of their own so the
//! production module holds no test code (issue #64).  The format readers
//! are tested in `nixie-sat`; these pin the SMT-LIB rendering and the
//! SAT-competition result lines the CLI prints.

use super::*;

#[test]
fn test_to_smtlib2() {
    let cnf = DimacsCnf {
        num_vars: 2,
        num_clauses: 2,
        clauses: vec![vec![1, -2], vec![2]],
    };
    let smtlib2 = cnf_to_smtlib2(&cnf);
    assert!(smtlib2.contains("(set-logic QF_UF)"));
    assert!(smtlib2.contains("(declare-const v1 Bool)"));
    assert!(smtlib2.contains("(declare-const v2 Bool)"));
    assert!(smtlib2.contains("(assert (or v1 (not v2)))"));
    assert!(smtlib2.contains("(assert v2)"));
    assert!(smtlib2.contains("(check-sat)"));
}

#[test]
fn test_empty_clause_renders_as_false() {
    // A bare "0" clause means UNSAT (the empty clause / falsum): it must
    // render as an explicit contradiction, not a vacuous `(or)` or a
    // dropped assertion.
    let cnf = DimacsCnf {
        num_vars: 1,
        num_clauses: 1,
        clauses: vec![vec![]],
    };
    let smtlib2 = cnf_to_smtlib2(&cnf);
    assert!(smtlib2.contains("(assert false)"));
    assert!(!smtlib2.contains("(assert (or))"));
}

#[test]
fn test_model_from_smtlib2() {
    let model = "(
  (define-fun v1 () Bool true)
  (define-fun v2 () Bool false)
  (define-fun v3 () Bool true)
)";
    let assignment = model_from_smtlib2(model, 3);
    assert_eq!(assignment, vec![1, -2, 3]);
}

#[test]
fn test_qdimacs_to_smtlib2() {
    let mut qcnf = QDimacsCnf::new(2);
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Universal,
        variables: vec![1],
    });
    qcnf.quantifiers.push(QuantifierBlock {
        quantifier: Quantifier::Existential,
        variables: vec![2],
    });
    qcnf.clauses.push(vec![1, -2]);

    let smtlib2 = qdimacs_to_smtlib2(&qcnf);
    assert!(smtlib2.contains("(set-logic UF)"));
    assert!(smtlib2.contains("(declare-const v1 Bool)"));
    assert!(smtlib2.contains("(declare-const v2 Bool)"));
    assert!(smtlib2.contains("forall"));
    assert!(smtlib2.contains("exists"));
    assert!(smtlib2.contains("(or v1 (not v2))"));
}
