//! `tests`: tests for `clause_learning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_clause_learner() {
    let learner = ClauseLearner::default();
    assert_eq!(learner.stats.conflicts_analyzed, 0);
}

#[test]
fn test_implication_graph() {
    let mut graph = ImplicationGraph::new();

    let var = TermId::from(1);
    graph.add_node(var, true, 1, None, true);

    assert_eq!(graph.get_level(var), 1);
    assert!(graph.is_decision(var));
}

#[test]
fn test_learned_database() {
    let mut db = LearnedDatabase::new(0.95);

    let clause = LearnedClause {
        literals: vec![TermId::from(1), TermId::from(2)],
        asserting_lit: TermId::from(1),
        backtrack_level: 0,
        activity: 0.0,
        locked: false,
        lbd: 2,
    };

    db.add_clause(clause);
    assert_eq!(db.clauses.len(), 1);
}

#[test]
fn test_subsumption() {
    let a = vec![TermId::from(1), TermId::from(2)];
    let b = vec![TermId::from(1), TermId::from(2), TermId::from(3)];

    assert!(ClauseLearner::subsumes(&a, &b));
    assert!(!ClauseLearner::subsumes(&b, &a));
}

#[test]
fn test_lbd_computation() {
    let learner = ClauseLearner::default();

    let clause = vec![TermId::from(1), TermId::from(2), TermId::from(3)];
    let lbd = learner.compute_lbd(&clause);

    // LBD depends on decision levels, which are 0 by default
    assert_eq!(lbd, 1);
}

/// Build a chain of implications `lit_i` <- clause `[lit_i, lit_{i+1}]`,
/// so removing `lit_0` requires walking the whole chain. The walk used to
/// be recursive and overflowed on a chain the size of a real trail.
fn build_implication_chain(learner: &mut ClauseLearner, chain: u32) {
    for var in 0..=chain {
        let literals = if var == chain {
            vec![TermId::from(var)]
        } else {
            vec![TermId::from(var), TermId::from(var + 1)]
        };
        let clause_id = learner.learned_db.clauses.len();
        learner.learned_db.add_clause(LearnedClause {
            literals,
            asserting_lit: TermId::from(var),
            backtrack_level: 0,
            activity: 0.0,
            locked: false,
            lbd: 1,
        });
        learner
            .impl_graph
            .add_node(TermId::from(var), true, 0, Some(clause_id), false);
    }
}

#[test]
fn can_remove_literal_survives_a_long_implication_chain_on_a_small_stack() {
    // Stack and chain length scale together (1 MiB/100k -> 128 KiB/12.5k):
    // the ~10 B-per-frame threshold is the pin, so never raise one alone.
    const CHAIN: u32 = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut learner = ClauseLearner::default();
            build_implication_chain(&mut learner, CHAIN);
            learner.can_remove_literal(TermId::from(0), &[])
        })
        .expect("spawning the worker thread should succeed");

    assert!(handle.join().expect("the walk must not overflow"));
}

/// Semantic pin: a decision literal has no reason clause and can never be
/// removed.
#[test]
fn can_remove_literal_keeps_a_decision_literal() {
    let mut learner = ClauseLearner::default();
    learner
        .impl_graph
        .add_node(TermId::from(1), true, 0, None, true);

    assert!(!learner.can_remove_literal(TermId::from(1), &[]));
}

/// Semantic pin: a literal whose reason clause is covered by the clause
/// being strengthened is removable.
#[test]
fn can_remove_literal_accepts_a_covered_reason() {
    let mut learner = ClauseLearner::default();
    learner.learned_db.add_clause(LearnedClause {
        literals: vec![TermId::from(1), TermId::from(2)],
        asserting_lit: TermId::from(1),
        backtrack_level: 0,
        activity: 0.0,
        locked: false,
        lbd: 1,
    });
    learner
        .impl_graph
        .add_node(TermId::from(1), true, 0, Some(0), false);

    assert!(learner.can_remove_literal(TermId::from(1), &[TermId::from(2)]));
}

/// A clause id that is not in the database is an error, not an empty
/// clause: an empty reason reads as "vacuously covered" and would delete
/// the literal.
#[test]
fn unknown_clause_id_is_an_error_not_an_empty_clause() {
    let mut learner = ClauseLearner::default();
    learner
        .impl_graph
        .add_node(TermId::from(1), true, 0, Some(42), false);

    assert!(learner.get_clause_literals(42).is_err());
    assert!(!learner.can_remove_literal(TermId::from(1), &[]));
}
