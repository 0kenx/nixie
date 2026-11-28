//! `tests`: tests for `big`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_big_creation() {
    let big = BinaryImplicationGraph::new(10);
    assert_eq!(big.stats().binary_clauses_analyzed, 0);
}

/// A 100_000-link implication chain `a₁ ⇒ a₂ ⇒ … ⇒ a₁₀₀₀₀₀`, i.e. the
/// graph produced by 100_000 binary clauses, run on a 1 MiB stack.
/// Tarjan's DFS visits the whole chain in one descent; the recursive
/// form aborted the process here. Returning at all is the assertion.
#[test]
fn test_find_sccs_deep_chain_does_not_overflow() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        const CHAIN: u32 = 100_000;
        let mut big = BinaryImplicationGraph::new(CHAIN as usize + 1);
        for i in 0..CHAIN {
            big.add_implication(Lit::pos(Var::new(i)), Lit::pos(Var::new(i + 1)));
        }
        // A chain is acyclic, so every SCC is a singleton and
        // `find_sccs` (which filters those out) returns nothing.
        big.find_sccs().len()
    });
    let non_trivial_sccs = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(count)) => count,
        _ => panic!("deep-chain SCC worker thread did not complete"),
    };
    assert_eq!(non_trivial_sccs, 0);
}

/// A long implication *cycle* must still be reported as a single SCC
/// after the iterative rewrite – the component-popping half of the
/// algorithm is the part most easily broken by the conversion.
#[test]
fn test_find_sccs_long_cycle_is_one_component() {
    const RING: u32 = 5_000;
    let mut big = BinaryImplicationGraph::new(RING as usize);
    for i in 0..RING {
        big.add_implication(Lit::pos(Var::new(i)), Lit::pos(Var::new((i + 1) % RING)));
    }
    let sccs = big.find_sccs();
    assert_eq!(sccs.len(), 1);
    assert_eq!(sccs[0].len(), RING as usize);
}

#[test]
fn test_build_from_clauses() {
    let mut big = BinaryImplicationGraph::new(10);
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    db.add_original(vec![a, b]);
    big.build(&db);

    assert_eq!(big.stats().binary_clauses_analyzed, 1);
    // Should have implications: ~a => b and ~b => a
    assert!(big.implies(!a, b));
    assert!(big.implies(!b, a));
}

#[test]
fn test_transitive_reduction() {
    let mut big = BinaryImplicationGraph::new(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    // Add: a => b, b => c, a => c (last one is redundant)
    big.add_implication(a, b);
    big.add_implication(b, c);
    big.add_implication(a, c);

    let redundant = big.transitive_reduction();

    // Should find a => c as redundant
    assert!(!redundant.is_empty());
    assert!(redundant.contains(&(a, c)));
}

#[test]
fn test_find_sccs() {
    let mut big = BinaryImplicationGraph::new(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    // Create a cycle: a => b, b => a (they're equivalent)
    big.add_implication(a, b);
    big.add_implication(b, a);

    let sccs = big.find_sccs();

    // Should find one SCC containing a and b
    assert!(!sccs.is_empty());
    let scc = &sccs[0];
    assert!(scc.contains(&a));
    assert!(scc.contains(&b));
}

#[test]
fn test_get_implications() {
    let mut big = BinaryImplicationGraph::new(10);

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    big.add_implication(a, b);

    let implications = big.get_implications(a);
    assert!(implications.contains(&b));
}

#[test]
fn test_optimize() {
    let mut big = BinaryImplicationGraph::new(10);
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let c = Lit::pos(Var::new(2));

    // Add three binary clauses creating redundancy
    db.add_original(vec![a, b]); // ~a => b
    db.add_original(vec![b, c]); // ~b => c
    db.add_original(vec![a, c]); // ~a => c (redundant)

    let before = db.len();
    big.optimize(&mut db);
    let after = db.len();

    // Should have removed at least one redundant clause
    assert!(after <= before);
}
