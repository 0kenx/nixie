//! `tests`: tests for `abstraction`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_abstract_domain_join() {
    let d1 = AbstractDomain::Interval { min: 0, max: 10 };
    let d2 = AbstractDomain::Interval { min: 5, max: 15 };
    let result = d1.join(&d2);
    assert_eq!(result, AbstractDomain::Interval { min: 0, max: 15 });
}

#[test]
fn test_abstract_domain_meet() {
    let d1 = AbstractDomain::Interval { min: 0, max: 10 };
    let d2 = AbstractDomain::Interval { min: 5, max: 15 };
    let result = d1.meet(&d2);
    assert_eq!(result, AbstractDomain::Interval { min: 5, max: 10 });
}

#[test]
fn test_abstract_domain_bottom_top() {
    let bottom = AbstractDomain::Bottom;
    let top = AbstractDomain::Top;

    let interval = AbstractDomain::Interval { min: 0, max: 10 };

    assert_eq!(bottom.join(&interval), interval);
    assert_eq!(top.join(&interval), top);
    assert_eq!(bottom.meet(&interval), bottom);
    assert_eq!(top.meet(&interval), interval);
}

#[test]
fn test_abstract_array_state() {
    let mut state = AbstractArrayState::new(100);

    let idx = AbstractIndex::Concrete(5);
    let val = AbstractDomain::Interval { min: 0, max: 10 };

    state.set(idx.clone(), val.clone());
    assert_eq!(state.get(&idx), val);
}

#[test]
fn test_abstract_array_state_join() {
    let mut state1 = AbstractArrayState::new(100);
    let mut state2 = AbstractArrayState::new(100);

    let idx = AbstractIndex::Concrete(5);
    state1.set(idx.clone(), AbstractDomain::Interval { min: 0, max: 10 });
    state2.set(idx.clone(), AbstractDomain::Interval { min: 5, max: 15 });

    let joined = state1.join(&state2);
    assert_eq!(
        joined.get(&idx),
        AbstractDomain::Interval { min: 0, max: 15 }
    );
}

#[test]
fn test_abstraction_engine() {
    let mut engine = ArrayAbstractionEngine::new();

    let op = ArrayAbstractOp::Store {
        index: AbstractIndex::Concrete(5),
        value: AbstractDomain::Interval { min: 0, max: 10 },
    };

    engine
        .abstract_operation(100, &op)
        .expect("test operation should succeed");

    let state = engine
        .get_state(100)
        .expect("test operation should succeed");
    assert_eq!(
        state.get(&AbstractIndex::Concrete(5)),
        AbstractDomain::Interval { min: 0, max: 10 }
    );
}

#[test]
fn test_add_predicate() {
    let mut engine = ArrayAbstractionEngine::new();
    let pred_id = engine.add_predicate(TermId::new(100), 0.8);

    assert_eq!(pred_id, 0);
    assert_eq!(engine.predicates().len(), 1);
    assert_eq!(engine.predicates()[0].relevance, 0.8);
}

#[test]
fn test_refinement() {
    let mut engine = ArrayAbstractionEngine::new();
    let counterexample = vec![TermId::new(1), TermId::new(2)];

    let new_preds = engine
        .refine(counterexample.clone())
        .expect("test operation should succeed");
    assert_eq!(engine.refinement_history().len(), 1);
    assert!(new_preds.is_empty()); // Simplified implementation returns empty
}

#[test]
fn test_invariant_generator() {
    let mut generator = ArrayInvariantGenerator::new();
    let arrays = vec![1, 2, 3];

    let candidates = generator.generate_candidates(&arrays);
    assert!(!candidates.is_empty());
}

#[test]
fn test_promote_candidates() {
    let mut generator = ArrayInvariantGenerator::new();

    generator.candidates.push(ArrayInvariant {
        invariant_type: InvariantType::Constant,
        arrays: vec![1],
        expr: TermId::new(0),
        confidence: 0.9,
    });

    generator.candidates.push(ArrayInvariant {
        invariant_type: InvariantType::Equality,
        arrays: vec![1, 2],
        expr: TermId::new(1),
        confidence: 0.3,
    });

    generator.promote_candidates(0.5);

    assert_eq!(generator.invariants().len(), 1);
    assert_eq!(generator.candidates.len(), 1);
}

#[test]
fn test_cegar_loop() {
    let cegar = CEGARLoop::new().with_max_iterations(10);
    assert_eq!(cegar.max_iterations, 10);
    assert_eq!(cegar.iteration(), 0);
}

#[test]
fn test_sign_domain() {
    let signs = [
        SignDomain::Positive,
        SignDomain::Negative,
        SignDomain::Zero,
        SignDomain::NonNegative,
        SignDomain::NonPositive,
        SignDomain::Any,
    ];
    assert_eq!(signs.len(), 6);
}

#[test]
fn test_parity_domain() {
    let parities = [ParityDomain::Even, ParityDomain::Odd, ParityDomain::Any];
    assert_eq!(parities.len(), 3);
}

#[test]
fn test_abstract_domain_display() {
    assert_eq!(format!("{}", AbstractDomain::Top), "⊤");
    assert_eq!(format!("{}", AbstractDomain::Bottom), "⊥");
    assert_eq!(
        format!("{}", AbstractDomain::Interval { min: 0, max: 10 }),
        "[0, 10]"
    );
}

#[test]
fn test_condition_types() {
    let types = [
        ConditionType::Requires,
        ConditionType::Ensures,
        ConditionType::Maintains,
    ];
    assert_eq!(types.len(), 3);
}

#[test]
fn test_invariant_types() {
    let types = [
        InvariantType::Universal,
        InvariantType::Existential,
        InvariantType::Sorted,
        InvariantType::Permutation,
        InvariantType::Constant,
        InvariantType::Equality,
    ];
    assert_eq!(types.len(), 6);
}

#[test]
fn test_value_set_widening() {
    let mut set = FxHashSet::default();
    for i in 0..15 {
        set.insert(i);
    }

    let d1 = AbstractDomain::ValueSet(set.clone());
    let d2 = AbstractDomain::ValueSet(FxHashSet::default());

    let joined = d1.join(&d2);
    // Should widen to interval since set is too large
    assert!(matches!(joined, AbstractDomain::Interval { .. }));
}
