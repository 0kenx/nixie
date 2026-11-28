//! `tests`: tests for `plugin`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_plugin_creation() {
    let plugin = StringQePlugin::default_config();
    assert_eq!(plugin.stats().vars_eliminated, 0);
}

#[test]
fn test_add_constraint() {
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Equality(0, 1));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, 5));

    assert_eq!(plugin.constraints.len(), 2);
}

#[test]
fn test_mentions_var() {
    let plugin = StringQePlugin::default_config();

    let eq = StringConstraint::Equality(0, 1);
    assert!(plugin.mentions_var(&eq, 0));
    assert!(plugin.mentions_var(&eq, 1));
    assert!(!plugin.mentions_var(&eq, 2));
}

#[test]
fn test_collect_relevant() {
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Equality(0, 1));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, 5));
    plugin.add_constraint(StringConstraint::Length(2, LengthOp::Equal, 3));

    let relevant = plugin.collect_relevant_constraints(0);
    assert_eq!(relevant.len(), 2); // Equality and Length for var 0
}

#[test]
fn test_dependencies() {
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Equality(0, 1));

    assert!(plugin.dependencies.contains_key(&0));
    assert!(plugin.dependencies.contains_key(&1));
}

#[test]
fn test_contradictory_length_constraints_yield_false_not_true() {
    // exists x. length(x) = 5 && length(x) = 3 is UNSATISFIABLE.
    // Regression for: plugin used to fabricate `true` for any
    // constrained quantifier, including contradictory ones.
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, 5));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, 3));

    let result = plugin.eliminate(0).expect("length system is decidable");
    assert_eq!(result.kind, TermKind::False);
}

#[test]
fn test_contradictory_length_bounds_yield_false() {
    // exists x. length(x) > 10 && length(x) < 5 is UNSATISFIABLE.
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Greater, 10));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Less, 5));

    let result = plugin.eliminate(0).expect("length system is decidable");
    assert_eq!(result.kind, TermKind::False);
}

#[test]
fn test_satisfiable_length_constraints_yield_true() {
    // exists x. length(x) >= 3 && length(x) <= 7 is satisfiable.
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::GreaterEq, 3));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::LessEq, 7));

    let result = plugin.eliminate(0).expect("length system is decidable");
    assert_eq!(result.kind, TermKind::True);
}

#[test]
fn test_negative_required_length_is_unsatisfiable() {
    // exists x. length(x) = -1 is UNSATISFIABLE (lengths are >= 0).
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, -1));

    let result = plugin.eliminate(0).expect("length system is decidable");
    assert_eq!(result.kind, TermKind::False);
}

#[test]
fn test_mixed_constraints_give_up_honestly_instead_of_fabricating_true() {
    // A word equation combined with a length bound is beyond the
    // pure-length solver and the automaton builder is unimplemented,
    // so eliminate() must honestly give up (`None`), never claim `true`.
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Equality(0, 1));
    plugin.add_constraint(StringConstraint::Length(0, LengthOp::Equal, 5));

    assert!(plugin.eliminate(0).is_none());
    assert_eq!(plugin.stats().vars_eliminated, 0);
}

#[test]
fn test_unconstrained_var_still_eliminates_to_true() {
    // No constraints mention the variable at all: exists x. true.
    let mut plugin = StringQePlugin::default_config();
    plugin.add_constraint(StringConstraint::Length(1, LengthOp::Equal, 5));

    let result = plugin
        .eliminate(0)
        .expect("unconstrained var is trivially true");
    assert_eq!(result.kind, TermKind::True);
}

#[test]
fn test_stats() {
    let mut plugin = StringQePlugin::default_config();
    plugin.stats.vars_eliminated = 10;

    assert_eq!(plugin.stats().vars_eliminated, 10);

    plugin.reset_stats();
    assert_eq!(plugin.stats().vars_eliminated, 0);
}
