//! `tests`: tests for `mod_time`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_mod_time_creation() {
    let mt = ModTime::new(5);
    assert_eq!(mt.value(), 5);
}

#[test]
fn test_mod_time_increment() {
    let mut mt = ModTime::new(5);
    mt.increment();
    assert_eq!(mt.value(), 6);
}

#[test]
fn test_mod_time_comparison() {
    let mt1 = ModTime::new(5);
    let mt2 = ModTime::new(10);
    assert!(mt2.is_newer_than(mt1));
    assert!(!mt1.is_newer_than(mt2));
}

#[test]
fn test_mod_time_manager() {
    let mut mgr = ModTimeManager::new_default();
    assert_eq!(mgr.current_time().value(), 0);

    mgr.tick();
    assert_eq!(mgr.current_time().value(), 1);
}

#[test]
fn test_record_term() {
    let mut mgr = ModTimeManager::new_default();
    let term = TermId(1);

    mgr.record_term(term);
    assert_eq!(mgr.stats.terms_tracked, 1);
}

#[test]
fn test_is_term_newer() {
    let mut mgr = ModTimeManager::new_default();
    let term = TermId(1);
    let quant = TermId(2);

    mgr.record_instantiation(quant);
    mgr.tick();
    mgr.record_term(term);

    assert!(mgr.is_term_newer(term, quant));
}
