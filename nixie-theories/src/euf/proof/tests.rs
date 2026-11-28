//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_reflexivity() {
    let a = TermId::new(1);
    let proof = ProofStep::Refl { term: a };

    assert_eq!(proof.terms(), (a, a));
    assert_eq!(proof.size(), 1);
}

#[test]
fn test_proof_symmetry() {
    let a = TermId::new(1);
    let b = TermId::new(2);

    let given = ProofStep::Given {
        left: a,
        right: b,
        reason: 0,
    };

    let symm = ProofStep::Symm {
        proof: Box::new(given),
    };

    assert_eq!(symm.terms(), (b, a));
}

#[test]
fn test_proof_transitivity() {
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    let ab = ProofStep::Given {
        left: a,
        right: b,
        reason: 0,
    };

    let bc = ProofStep::Given {
        left: b,
        right: c,
        reason: 1,
    };

    let trans = ProofStep::Trans {
        left: Box::new(ab),
        right: Box::new(bc),
    };

    assert_eq!(trans.terms(), (a, c));
    assert_eq!(trans.reasons(), vec![0, 1]);
}

#[test]
fn test_proof_forest() {
    let mut forest = ProofForest::new();

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    forest.make(a);
    forest.make(b);
    forest.make(c);

    let proof_ab = ProofStep::Given {
        left: a,
        right: b,
        reason: 0,
    };

    let proof_bc = ProofStep::Given {
        left: b,
        right: c,
        reason: 1,
    };

    forest.union(a, b, proof_ab);
    forest.union(b, c, proof_bc);

    assert_eq!(forest.find(a), forest.find(c));
}

#[test]
fn test_proof_manager() {
    let mut manager = ProofManager::new();

    let a = TermId::new(1);
    let b = TermId::new(2);

    manager.add_term(a);
    manager.add_term(b);

    assert!(!manager.are_equal(a, b));

    let proof = ProofStep::Given {
        left: a,
        right: b,
        reason: 0,
    };

    manager.merge(a, b, proof);

    assert!(manager.are_equal(a, b));
}
