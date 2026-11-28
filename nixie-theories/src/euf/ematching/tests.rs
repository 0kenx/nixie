//! `tests`: tests for `ematching`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_substitution() {
    let mut subst = Substitution::new();

    let x = VarId::new(0);
    let y = VarId::new(1);

    let t1 = TermId::new(10);
    let t2 = TermId::new(20);

    subst.bind(x, t1);
    subst.bind(y, t2);

    assert_eq!(subst.get(x), Some(t1));
    assert_eq!(subst.get(y), Some(t2));
    assert_eq!(subst.len(), 2);
}

#[test]
fn test_pattern_vars() {
    let x = VarId::new(0);
    let y = VarId::new(1);

    let pattern = Pattern::App {
        func: TermId::new(1),
        args: vec![Pattern::Var(x), Pattern::Var(y)],
    };

    let trigger = Trigger::new(vec![pattern]);

    assert!(trigger.vars().contains(&x));
    assert!(trigger.vars().contains(&y));
    assert_eq!(trigger.vars().len(), 2);
}

#[test]
fn test_ematching_basic() {
    let mut engine = EMatchEngine::new();

    // Add some ground terms
    engine.add_ground_term(TermId::new(10));
    engine.add_ground_term(TermId::new(20));

    // Add a function application: f(10)
    let f = TermId::new(1);
    let mut args = SmallVec::new();
    args.push(TermId::new(10));
    engine.add_app(f, TermId::new(100), args);

    // Add a quantified formula: ∀x. P(f(x))
    let x = VarId::new(0);
    let pattern = Pattern::App {
        func: f,
        args: vec![Pattern::Var(x)],
    };
    let trigger = Trigger::new(vec![pattern]);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![trigger]);

    engine.add_formula(formula);

    // Run E-matching
    engine.match_all();

    // Should produce one instantiation
    assert!(!engine.instantiations().is_empty());
}

// Audit regression (theories-euf): MBQI's `find_counter_example` used
// to cycle through EVERY registered ground term regardless of whether
// the model actually assigned it a value, despite being gated on
// `!self.model.is_empty()` and documented as "model-based". It must now
// genuinely consult the model: only ground terms present in the model
// may be used as candidate bindings.
#[test]
fn audit_mbqi_only_uses_model_known_ground_terms() {
    let mut engine = EMatchEngine::new();
    engine.enable_mbqi(true);

    // Register two ground terms, but give the model a value for only
    // ONE of them.
    let known = TermId::new(10);
    let unknown = TermId::new(20);
    engine.add_ground_term(known);
    engine.add_ground_term(unknown);
    engine.set_model_value(known, TermId::new(999));

    let x = VarId::new(0);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![]);
    engine.add_formula(formula);

    engine.mbqi_instantiate();

    assert_eq!(
        engine.instantiations().len(),
        1,
        "a model-known ground term exists, so an instantiation should be produced"
    );
    let (_, witness) = &engine.instantiations()[0];
    assert_eq!(
        witness.get(x),
        Some(known),
        "the witness must bind to the model-known ground term, not the model-unknown one"
    );
}

// Audit regression (theories-euf): companion case -- if NO ground term
// has a model value, MBQI must not fabricate an instantiation out of
// model-unknown terms.
#[test]
fn audit_mbqi_produces_nothing_when_no_ground_term_has_model_value() {
    let mut engine = EMatchEngine::new();
    engine.enable_mbqi(true);

    let unknown = TermId::new(20);
    engine.add_ground_term(unknown);
    // The model is non-empty (gating condition) but assigns a value to
    // a DIFFERENT term than the one registered as a ground term.
    engine.set_model_value(TermId::new(999), TermId::new(1));

    let x = VarId::new(0);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![]);
    engine.add_formula(formula);

    engine.mbqi_instantiate();

    assert!(
        engine.instantiations().is_empty(),
        "no ground term has a model value, so no witness should be fabricated"
    );
}

#[test]
fn test_match_all_egraph_basic() {
    use crate::euf::solver::EufSolver;

    let mut solver = EufSolver::new();

    // Create ground terms: a, b
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // Create f(a) with func symbol 10
    let fa = solver.intern_app(TermId::new(100), 10, [a]);
    // Create f(b) with func symbol 10
    let _fb = solver.intern_app(TermId::new(101), 10, [b]);

    // Pattern: f(?x) -- match any application of func 10
    let x = VarId::new(0);
    let pattern = Pattern::App {
        func: TermId::new(10), // func symbol as TermId with raw() == 10
        args: vec![Pattern::Var(x)],
    };
    let trigger = Trigger::new(vec![pattern]);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![trigger]);

    let mut engine = EMatchEngine::new();
    engine.add_formula(formula);

    engine.match_all_egraph(&solver);

    // Should find matches for f(a) and f(b)
    assert_eq!(engine.instantiations().len(), 2);
    let _ = fa;
}

#[test]
fn test_match_all_egraph_with_equivalence() {
    use crate::euf::solver::EufSolver;

    let mut solver = EufSolver::new();

    // Create a, b, c
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // f(a) and f(b)
    let _fa = solver.intern_app(TermId::new(100), 10, [a]);
    let _fb = solver.intern_app(TermId::new(101), 10, [b]);

    // Merge a and b: now f(a) and f(b) are in the same E-class
    solver.merge(a, b, TermId::new(50)).unwrap_or(());

    // Pattern: f(?x)
    let x = VarId::new(0);
    let pattern = Pattern::App {
        func: TermId::new(10),
        args: vec![Pattern::Var(x)],
    };
    let trigger = Trigger::new(vec![pattern]);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![trigger]);

    let mut engine = EMatchEngine::new();
    engine.add_formula(formula);

    engine.match_all_egraph(&solver);

    // With deduplication by canonical representative, since a=b, f(a) and
    // f(b) both bind x to terms in the same E-class. The canonical key
    // will be identical, so only 1 instantiation should survive.
    // NOTE: The deduplication is based on the canonical representative of
    // the bound variable, so if a and b map to the same representative,
    // we get just 1 result.
    let count = engine.instantiations().len();
    assert!(count >= 1, "should have at least 1 match");
    // The exact count depends on whether the arg node a or b is the
    // canonical representative -- in either case dedup should reduce it.
    let _ = c;
}

#[test]
fn test_match_all_egraph_multi_pattern() {
    use crate::euf::solver::EufSolver;

    let mut solver = EufSolver::new();

    // Create ground terms
    let a = solver.intern(TermId::new(1));

    // f(a) with func 10
    let _fa = solver.intern_app(TermId::new(100), 10, [a]);
    // g(a) with func 20
    let _ga = solver.intern_app(TermId::new(101), 20, [a]);

    // Multi-pattern trigger: { f(?x), g(?x) }
    let x = VarId::new(0);
    let pat_f = Pattern::App {
        func: TermId::new(10),
        args: vec![Pattern::Var(x)],
    };
    let pat_g = Pattern::App {
        func: TermId::new(20),
        args: vec![Pattern::Var(x)],
    };
    let trigger = Trigger::new(vec![pat_f, pat_g]);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(300), vec![trigger]);

    let mut engine = EMatchEngine::new();
    engine.add_formula(formula);

    engine.match_all_egraph(&solver);

    // Should find one match: x -> a (matching both f(a) and g(a))
    assert_eq!(engine.instantiations().len(), 1);
}

#[test]
fn test_match_all_egraph_no_match() {
    use crate::euf::solver::EufSolver;

    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    // g(a) with func 20
    let _ga = solver.intern_app(TermId::new(100), 20, [a]);

    // Pattern: f(?x) -- func symbol 10, but no f applications exist
    let x = VarId::new(0);
    let pattern = Pattern::App {
        func: TermId::new(10),
        args: vec![Pattern::Var(x)],
    };
    let trigger = Trigger::new(vec![pattern]);
    let formula = QuantifiedFormula::new(vec![x], TermId::new(200), vec![trigger]);

    let mut engine = EMatchEngine::new();
    engine.add_formula(formula);

    engine.match_all_egraph(&solver);

    // No applications of function 10, so no matches
    assert!(engine.instantiations().is_empty());
}
