//! `tests`: tests for `clause_exchange`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_shared_clause_creation() {
    let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let clause = SharedClause::new(lits, 2, 0.5, 0);

    assert_eq!(clause.size(), 2);
    assert_eq!(clause.lbd, 2);
    assert_eq!(clause.source_id, 0);
}

#[test]
fn test_is_shareable() {
    let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let clause = SharedClause::new(lits, 2, 0.5, 0);

    assert!(clause.is_shareable(8, 4));
    assert!(!clause.is_shareable(1, 4)); // Too large
    assert!(!clause.is_shareable(8, 1)); // LBD too high
}

#[test]
fn test_exchange_buffer() {
    let config = ExchangeConfig::default();
    let mut buffer = ClauseExchangeBuffer::new(0, config);

    let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let clause = SharedClause::new(lits, 2, 0.5, 0);

    assert!(buffer.export_clause(&clause));
    assert_eq!(buffer.stats().clauses_exported, 1);
}

#[test]
fn test_size_rejection() {
    let config = ExchangeConfig {
        max_clause_size: 2,
        ..Default::default()
    };
    let mut buffer = ClauseExchangeBuffer::new(0, config);

    let lits = SmallVec::from_vec(vec![
        Lit::pos(Var::new(0)),
        Lit::neg(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);
    let clause = SharedClause::new(lits, 2, 0.5, 0);

    assert!(!buffer.export_clause(&clause));
    assert_eq!(buffer.stats().size_rejected, 1);
}

#[test]
fn test_lbd_rejection() {
    let config = ExchangeConfig {
        max_lbd: 2,
        ..Default::default()
    };
    let mut buffer = ClauseExchangeBuffer::new(0, config);

    let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let clause = SharedClause::new(lits, 5, 0.5, 0);

    assert!(!buffer.export_clause(&clause));
    assert_eq!(buffer.stats().quality_rejected, 1);
}

#[test]
fn test_import_from_other_solver() {
    let config = ExchangeConfig::default();
    let shared = Arc::new(Mutex::new(Vec::new()));

    let mut buffer1 =
        ClauseExchangeBuffer::with_shared_buffer(0, config.clone(), Arc::clone(&shared));
    let mut buffer2 = ClauseExchangeBuffer::with_shared_buffer(1, config, Arc::clone(&shared));

    // Solver 0 exports a clause
    let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let clause = SharedClause::new(lits, 2, 0.5, 0);
    buffer1.export_clause(&clause);

    // Solver 1 imports clauses
    let imported = buffer2.import_clauses();
    assert_eq!(imported.len(), 1);
    assert_eq!(imported[0].source_id, 0);
    assert_eq!(buffer2.stats().clauses_imported, 1);
}

#[test]
fn test_buffer_size_limit() {
    let config = ExchangeConfig {
        max_buffer_size: 3,
        ..Default::default()
    };
    let mut buffer = ClauseExchangeBuffer::new(0, config);

    // Add 4 clauses (should only keep 3)
    for i in 0..4 {
        let lits = SmallVec::from_vec(vec![Lit::pos(Var::new(i))]);
        let clause = SharedClause::new(lits, 2, i as f64, 0);
        buffer.export_clause(&clause);
    }

    assert!(buffer.buffer_size() <= 3);
}
