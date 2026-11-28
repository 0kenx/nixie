//! `tests`: tests for `quantifier_elim`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_quantified_var() {
    let var = QuantifiedVar::new(1, "x".to_string(), 10, QuantifierType::Forall);
    assert!(var.is_universal());
    assert!(!var.is_existential());
}

#[test]
fn test_qe_context() {
    let mut ctx = QuantifierEliminationContext::new();
    ctx.register_free_var(1);
    ctx.register_free_var(2);

    let fresh = ctx.fresh_var("test");
    assert_eq!(fresh, 0);

    let fresh2 = ctx.fresh_var("test");
    assert_eq!(fresh2, 1);
}

#[test]
fn test_skolemization() {
    let mut ctx = QuantifierEliminationContext::new();
    ctx.register_free_var(5);
    ctx.register_free_var(6);

    let var = QuantifiedVar::new(10, "x".to_string(), 1, QuantifierType::Exists);
    let deps = ctx.find_dependencies(10);
    let skolem = ctx
        .skolemize(&var, deps)
        .expect("test operation should succeed");

    assert_eq!(skolem.original_var, 10);
    assert!(!skolem.dependencies.is_empty());
}

#[test]
fn test_cannot_skolemize_universal() {
    let mut ctx = QuantifierEliminationContext::new();
    let var = QuantifiedVar::new(10, "x".to_string(), 1, QuantifierType::Forall);
    let result = ctx.skolemize(&var, vec![]);
    assert!(result.is_err());
}

#[test]
fn test_fragment_analyzer() {
    let mut analyzer = ArrayFragmentAnalyzer::new();
    let formula = TermId::new(100);

    let fragment = analyzer.classify(formula);
    assert_eq!(fragment, ArrayFragment::BradleyMannaSipma);

    // Test cache
    let fragment2 = analyzer.classify(formula);
    assert_eq!(fragment, fragment2);
}

#[test]
fn test_instantiation_strategy() {
    let mut strategy = QuantifierInstantiationStrategy::new();
    strategy.set_heuristic(InstantiationHeuristic::Conservative);

    strategy.register_trigger(1, TermId::new(10));
    strategy.register_trigger(1, TermId::new(11));
    strategy.register_trigger(1, TermId::new(12));

    let pattern = EMatchingPattern {
        bound_vars: vec![1],
        pattern: TermId::new(100),
        body: TermId::new(200),
    };

    let insts = strategy.find_instantiations(&pattern);
    assert!(!insts.is_empty());
}

#[test]
fn test_index_term_collector() {
    let mut collector = IndexTermCollector::new();

    collector.add_term(TermId::new(1), 10);
    collector.add_term(TermId::new(2), 10);
    collector.add_term(TermId::new(3), 20);

    assert_eq!(collector.num_terms(), 3);

    let terms_10 = collector.get_terms_of_sort(10);
    assert_eq!(terms_10.len(), 2);

    let terms_20 = collector.get_terms_of_sort(20);
    assert_eq!(terms_20.len(), 1);
}

#[test]
fn test_array_eliminator() {
    let mut elim = ArrayQuantifierEliminator::new();
    let formula = TermId::new(1000);

    let result = elim.eliminate_existential_array(100, formula);
    assert!(result.is_ok());
}

#[test]
fn test_elimination_result() {
    let result = EliminationResult {
        eliminated_var: 10,
        result_formula: TermId::new(100),

        auxiliary_vars: vec![20, 21],
        auxiliary_constraints: vec![TermId::new(300)],
    };

    assert_eq!(result.eliminated_var, 10);
    assert_eq!(result.auxiliary_vars.len(), 2);
    assert_eq!(result.auxiliary_constraints.len(), 1);
}

#[test]
fn test_formula_simplifier() {
    let mut simplifier = ArrayFormulaSimplifier::new();
    let formula = TermId::new(1000);

    let simplified = simplifier
        .simplify(formula)
        .expect("test operation should succeed");
    assert_eq!(simplified, formula);

    // Test cache
    let simplified2 = simplifier
        .simplify(formula)
        .expect("test operation should succeed");
    assert_eq!(simplified, simplified2);
}

#[test]
fn test_quantifier_pattern() {
    let pattern = ArrayQuantifierPattern::SelectPattern {
        array_var: 1,
        index_var: 2,
        value_expr: TermId::new(100),
    };

    if let ArrayQuantifierPattern::SelectPattern {
        array_var,
        index_var,
        ..
    } = pattern
    {
        assert_eq!(array_var, 1);
        assert_eq!(index_var, 2);
    } else {
        panic!("Wrong pattern type");
    }
}

#[test]
fn test_model_projection() {
    let _projection = ModelProjection {};
}

#[test]
fn test_multiple_trigger_vars() {
    let mut strategy = QuantifierInstantiationStrategy::new();

    strategy.register_trigger(1, TermId::new(10));
    strategy.register_trigger(1, TermId::new(11));
    strategy.register_trigger(2, TermId::new(20));
    strategy.register_trigger(2, TermId::new(21));

    let pattern = EMatchingPattern {
        bound_vars: vec![1, 2],
        pattern: TermId::new(100),
        body: TermId::new(200),
    };

    let insts = strategy.find_instantiations(&pattern);
    // Should have 2 * 2 = 4 combinations
    assert_eq!(insts.len(), 4);
}

#[test]
fn test_clear_operations() {
    let mut ctx = QuantifierEliminationContext::new();
    ctx.register_free_var(1);
    ctx.fresh_var("test");
    ctx.clear();

    let fresh = ctx.fresh_var("after_clear");
    assert_eq!(fresh, 0); // Counter should be reset
}

// ========  ========
// Real term-level read-over-write elimination.
// ========  ========

fn array_env() -> (TermManager, TermId, TermId, TermId, TermId) {
    let mut m = TermManager::new();
    let int = m.sorts.int_sort;
    let arr = m.sorts.array(int, int);
    let a = m.mk_var("A", arr);
    let b = m.mk_var("B", arr);
    let i = m.mk_var("i", int);
    let v = m.mk_var("v", int);
    (m, a, b, i, v)
}

#[test]
fn test_qe_defining_equality_substitutes() {
    let (mut m, a, b, i, v) = array_env();
    let store_biv = m.mk_store(b, i, v);
    let eq_def = m.mk_eq(a, store_biv);
    let j = m.mk_var("j", m.sorts.int_sort);
    let w = m.mk_var("w", m.sorts.int_sort);
    let sel = m.mk_select(a, j);
    let eq_other = m.mk_eq(sel, w);
    let formula = m.mk_and([eq_def, eq_other]);

    let mut elim = ArrayQuantifierEliminator::new();
    let outcome = elim.eliminate_existential_over_terms(&mut m, a, formula);
    match outcome {
        ArrayQeOutcome::Eliminated {
            formula: result, ..
        } => {
            assert!(
                !contains_term(result, a, &m),
                "eliminated formula must not mention A"
            );
        }
        ArrayQeOutcome::Residual { .. } => panic!("expected elimination via A = store(B,i,v)"),
    }
}

#[test]
fn test_qe_select_equation_reduces_via_store() {
    let (mut m, a, _b, i, v) = array_env();
    // select(A, i) = v, with i and v free of A.
    let sel = m.mk_select(a, i);
    let formula = m.mk_eq(sel, v);

    let mut elim = ArrayQuantifierEliminator::new();
    let outcome = elim.eliminate_existential_over_terms(&mut m, a, formula);
    match outcome {
        ArrayQeOutcome::Eliminated {
            formula: result,
            aux_arrays,
        } => {
            assert!(
                !contains_term(result, a, &m),
                "reduced formula must not mention A"
            );
            assert_eq!(aux_arrays.len(), 1, "one fresh array is introduced");
        }
        ArrayQeOutcome::Residual { .. } => panic!("expected select-equation reduction"),
    }
}

#[test]
fn test_qe_residual_when_no_pattern() {
    let (mut m, a, _b, i, _v) = array_env();
    let j = m.mk_var("j", m.sorts.int_sort);
    // select(A, i) = select(A, j): both sides mention A, no defining eq.
    let sel_i = m.mk_select(a, i);
    let sel_j = m.mk_select(a, j);
    let formula = m.mk_eq(sel_i, sel_j);

    let mut elim = ArrayQuantifierEliminator::new();
    let outcome = elim.eliminate_existential_over_terms(&mut m, a, formula);
    assert!(
        !outcome.is_eliminated(),
        "unsupported pattern must be an honest residual, not a fabricated result"
    );
}

#[test]
fn test_extensionality_conclusion_builds_real_equality() {
    let (mut m, a, b, _i, _v) = array_env();
    let elim = ArrayQuantifierEliminator::new();
    let concl = elim.extensionality_conclusion(&mut m, a, b);
    match m.get(concl).map(|t| t.kind.clone()) {
        Some(TermKind::Eq(l, r)) => {
            assert!((l == a && r == b) || (l == b && r == a));
        }
        other => panic!("extensionality conclusion must be an equality, got {other:?}"),
    }
}
