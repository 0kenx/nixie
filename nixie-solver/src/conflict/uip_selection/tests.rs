//! `tests`: tests for `uip_selection`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_sat::Var;

#[test]
fn test_uip_selector_creation() {
    let selector = UipSelector::default_config();
    assert_eq!(selector.stats().uips_found, 0);
}

#[test]
fn test_add_implication() {
    let mut selector = UipSelector::default_config();

    let lit = Lit::pos(Var::new(0));
    selector.add_implication(lit, 1, None);

    assert_eq!(selector.current_level, 1);
    assert!(selector.graph.contains_key(&lit));
}

#[test]
fn test_decision_node() {
    let node = ImplicationNode::new(Lit::pos(Var::new(0)), 1, None);
    assert!(node.is_decision());

    let node2 = ImplicationNode::new(Lit::pos(Var::new(1)), 1, Some(vec![]));
    assert!(!node2.is_decision());
}

#[test]
fn test_find_last_uip() {
    let mut selector = UipSelector::new(UipConfig {
        strategy: UipStrategy::LastUIP,
        ..Default::default()
    });

    // Add decision at level 1
    let decision = Lit::pos(Var::new(0));
    selector.add_implication(decision, 1, None);

    // Add propagated literals
    let prop1 = Lit::pos(Var::new(1));
    selector.add_implication(prop1, 1, Some(vec![decision]));

    let conflict = vec![prop1];

    let uip = selector.find_uip(&conflict);
    assert!(uip.is_some());
    assert_eq!(selector.stats().last_uips, 1);
}

#[test]
fn test_stats() {
    let mut selector = UipSelector::default_config();

    let lit = Lit::pos(Var::new(0));
    selector.add_implication(lit, 1, None);

    let conflict = vec![lit];
    let _ = selector.find_uip(&conflict);

    assert!(selector.stats().uips_found > 0);
}
