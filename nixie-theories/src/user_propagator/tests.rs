//! `tests`: tests for `user_propagator`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

struct DummyPropagator {
    fixed_count: usize,
    eq_count: usize,
}

impl DummyPropagator {
    fn new() -> Self {
        Self {
            fixed_count: 0,
            eq_count: 0,
        }
    }
}

impl UserPropagator for DummyPropagator {
    fn on_fixed(&mut self, _term: TermId, _value: TermId, _ctx: &mut PropagatorContext) {
        self.fixed_count = self.fixed_count.saturating_add(1);
    }

    fn on_equality(&mut self, _lhs: TermId, _rhs: TermId, _ctx: &mut PropagatorContext) {
        self.eq_count = self.eq_count.saturating_add(1);
    }

    fn final_check(&mut self, _ctx: &mut PropagatorContext) -> PropagatorResult {
        PropagatorResult::Sat
    }
}

#[test]
fn test_manager_creation() {
    let manager = UserPropagatorManager::new();
    assert_eq!(manager.num_propagators(), 0);
    assert!(!manager.has_consequences());
}

#[test]
fn test_register_propagator() {
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(Box::new(DummyPropagator::new()));
    assert_eq!(manager.num_propagators(), 1);
}

#[test]
fn test_watch_term() {
    let mut manager = UserPropagatorManager::new();
    let term = TermId::new(1);
    manager.watch_term(term);
    assert!(manager.watched_terms.contains(&term));
}

#[test]
fn test_notify_fixed() {
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(Box::new(DummyPropagator::new()));

    let term = TermId::new(1);
    let value = TermId::new(2);

    manager.watch_term(term);
    manager.notify_fixed(term, value);

    assert_eq!(manager.stats().num_fixed_callbacks, 1);
    assert_eq!(manager.get_fixed_value(term), Some(value));
}

#[test]
fn test_notify_equality() {
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(Box::new(DummyPropagator::new()));

    let lhs = TermId::new(1);
    let rhs = TermId::new(2);

    manager.watch_term(lhs);
    manager.notify_equality(lhs, rhs);

    assert_eq!(manager.stats().num_eq_callbacks, 1);
}

#[test]
fn test_final_check() {
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(Box::new(DummyPropagator::new()));

    let result = manager.final_check();
    assert_eq!(result, PropagatorResult::Sat);
    assert_eq!(manager.stats().num_final_checks, 1);
}

#[test]
fn test_push_pop() {
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(Box::new(DummyPropagator::new()));

    let term = TermId::new(1);
    let value = TermId::new(2);

    manager.push();
    manager.watch_term(term);
    manager.notify_fixed(term, value);

    assert_eq!(manager.get_fixed_value(term), Some(value));

    manager.pop(1);
    assert_eq!(manager.get_fixed_value(term), None);
    assert!(!manager.watched_terms.contains(&term));
}

#[test]
fn test_consequence_propagation() {
    let mut manager = UserPropagatorManager::new();

    struct PropagatingPropagator;
    impl UserPropagator for PropagatingPropagator {
        fn on_fixed(&mut self, _term: TermId, _value: TermId, ctx: &mut PropagatorContext) {
            let cons = Consequence::new(TermId::new(100), vec![]);
            ctx.propagate(cons);
        }
    }

    manager.register_propagator(Box::new(PropagatingPropagator));
    let term = TermId::new(1);
    manager.watch_term(term);
    manager.notify_fixed(term, TermId::new(2));

    assert!(manager.has_consequences());
    let consequences = manager.get_consequences();
    assert_eq!(consequences.len(), 1);
}

#[test]
fn restores_overwrites_equalities_watches_and_pending_consequences() {
    let mut manager = UserPropagatorManager::new();
    let a = TermId::new(10);
    let b = TermId::new(11);
    let c = TermId::new(12);
    manager.watch_term(a);
    manager.notify_fixed(a, b);
    manager.notify_equality(a, b);
    manager.queue_consequence(Consequence::new(a, vec![]));
    manager.push();
    manager.notify_fixed(a, c);
    manager.notify_equality(a, c);
    manager.watch_term(c);
    manager.notify_fixed(c, b);
    manager.get_consequences();
    manager.queue_consequence(Consequence::new(c, vec![a]));
    manager.push();
    manager.notify_fixed(a, a);
    manager.pop(1);
    assert_eq!(manager.get_fixed_value(a), Some(c));
    manager.pop(1);
    assert_eq!(manager.get_fixed_value(a), Some(b));
    assert_eq!(manager.get_fixed_value(c), None);
    assert_eq!(manager.equalities.len(), 1);
    assert!(manager.equalities.contains(&(a, b)));
    assert!(!manager.watched_terms.contains(&c));
    let consequences = manager.get_consequences();
    assert_eq!(consequences.len(), 1);
    assert_eq!(consequences[0].term, a);
}
