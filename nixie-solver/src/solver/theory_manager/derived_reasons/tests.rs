//! `tests`: tests for `derived_reasons`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn term(id: u32) -> TermId {
    TermId::new(id)
}

/// Open `count` scopes.
fn push_scopes(reasons: &mut DerivedReasons, count: usize) {
    for _ in 0..count {
        reasons.push_scope();
    }
}

/// Close `count` scopes.
fn pop_scopes(reasons: &mut DerivedReasons, count: usize) {
    for _ in 0..count {
        reasons.pop_scope();
    }
}

#[test]
fn records_and_expands_a_justification() {
    let mut reasons = DerivedReasons::default();
    push_scopes(&mut reasons, 3);
    reasons.record(term(1), [term(10), term(11)]);
    let literals: Vec<TermId> = reasons
        .literals(term(1))
        .expect("tag was recorded")
        .collect();
    assert_eq!(literals, vec![term(10), term(11)]);
    assert!(reasons.literals(term(2)).is_none());
}

#[test]
fn an_empty_explanation_is_kept_and_is_not_a_miss() {
    let mut reasons = DerivedReasons::default();
    reasons.record(term(1), []);
    let literals: Vec<TermId> = reasons
        .literals(term(1))
        .expect("an empty explanation is still an explanation")
        .collect();
    assert!(literals.is_empty());
}

#[test]
fn popping_drops_deeper_scopes_and_keeps_shallower_ones() {
    let mut reasons = DerivedReasons::default();
    reasons.push_scope();
    reasons.record(term(1), [term(10)]);
    push_scopes(&mut reasons, 4);
    reasons.record(term(1), [term(11)]);
    reasons.record(term(2), [term(12)]);

    pop_scopes(&mut reasons, 2);

    let literals: Vec<TermId> = reasons
        .literals(term(1))
        .expect("the depth-1 recording survives")
        .collect();
    assert_eq!(literals, vec![term(10)]);
    assert!(
        reasons.literals(term(2)).is_none(),
        "a tag recorded only above the surviving depth is dropped"
    );
}

#[test]
fn a_base_scope_explanation_outlives_every_pop() {
    let mut reasons = DerivedReasons::default();
    reasons.record(term(1), [term(10)]);
    push_scopes(&mut reasons, 5);
    pop_scopes(&mut reasons, 5);
    // Popping past the base scope must not underflow or forget.
    pop_scopes(&mut reasons, 3);

    let literals: Vec<TermId> = reasons
        .literals(term(1))
        .expect("a base-scope assertion is never retracted by a pop")
        .collect();
    assert_eq!(literals, vec![term(10)]);
}

#[test]
fn re_recording_keeps_the_shallowest_depth() {
    let mut reasons = DerivedReasons::default();
    push_scopes(&mut reasons, 7);
    reasons.record(term(1), [term(10)]);
    pop_scopes(&mut reasons, 5);
    assert!(
        reasons.literals(term(1)).is_none(),
        "the depth-7 recording goes with its scope"
    );

    push_scopes(&mut reasons, 5);
    reasons.record(term(1), [term(10)]);
    pop_scopes(&mut reasons, 5);
    reasons.record(term(1), [term(10)]);
    push_scopes(&mut reasons, 4);
    pop_scopes(&mut reasons, 4);

    let literals: Vec<TermId> = reasons
        .literals(term(1))
        .expect("the shallower re-recording governs the lifetime")
        .collect();
    assert_eq!(literals, vec![term(10)]);
}

#[test]
fn clear_forgets_everything_and_returns_to_the_base_scope() {
    let mut reasons = DerivedReasons::default();
    push_scopes(&mut reasons, 3);
    reasons.record(term(1), [term(10)]);
    reasons.clear();
    assert!(reasons.literals(term(1)).is_none());

    // The depth went back to the base scope with the entries, so a fresh
    // base-scope recording survives a pop.
    reasons.record(term(2), [term(11)]);
    reasons.pop_scope();
    assert!(reasons.literals(term(2)).is_some());
}
