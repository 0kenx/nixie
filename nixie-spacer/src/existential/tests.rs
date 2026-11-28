//! `tests`: tests for `existential`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth shared by the deep-recursion tests below.
///
/// The two are scaled together on purpose: what these tests actually pin
/// is the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive projection needs far more than
/// that per frame and still overflows, so the regression keeps every bit
/// of its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and`/`mk_or` flatten their arguments, so a chain
/// built with `acc = mk_or([acc, lit])` is quadratic, and 50_000 levels
/// cost tens of GB of live terms. Never raise `DEEP_DEPTH` without
/// raising `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_skolem_context_fresh_names() {
    let mut ctx = SkolemContext::new();

    let name1 = ctx.fresh_skolem_name("x");
    let name2 = ctx.fresh_skolem_name("x");
    let name3 = ctx.fresh_skolem_name("y");

    assert_eq!(name1, "sk_x_0");
    assert_eq!(name2, "sk_x_1");
    assert_eq!(name3, "sk_y_2");
}

#[test]
fn test_existential_info_no_existentials() {
    let info = ExistentialInfo {
        existential_vars: SmallVec::new(),
        universal_vars: vec![("x".to_string(), SortId(0))].into(),
        has_existentials: false,
    };

    assert_eq!(info.num_existentials(), 0);
    assert!(!info.has_existentials);
}

#[test]
fn test_existential_info_with_existentials() {
    let info = ExistentialInfo {
        existential_vars: vec![("y1".to_string(), SortId(1)), ("y2".to_string(), SortId(1))].into(),
        universal_vars: vec![("x".to_string(), SortId(0))].into(),
        has_existentials: true,
    };

    assert_eq!(info.num_existentials(), 2);
    assert!(info.has_existentials);
}

// ========  ========
// Regression tests for the `sweep-backend-misc` triage sweep:
// `ExistentialInfo::analyze` used to leave `existential_vars` always
// empty (an unpopulated `SmallVec::new()`), so it was structurally
// impossible for `ExistentialHandler::preprocess_rule` to ever
// actually Skolemize anything, regardless of `has_existentials`.
// ========  ========

/// Build a rule whose head references one declared universal
/// variable (`univ_x`) and one variable that is *not* declared in
/// `vars` (`exist_y`) -- exactly the shape of a genuine existential.
fn build_existential_rule() -> (
    TermManager,
    crate::chc::ChcSystem,
    crate::chc::RuleId,
    TermId,
    TermId,
) {
    let mut terms = TermManager::new();
    let mut system = crate::chc::ChcSystem::new();
    let pred = system.declare_predicate("ExistInv", [terms.sorts.int_sort, terms.sorts.int_sort]);

    let x = terms.mk_var("univ_x", terms.sorts.int_sort);
    let y = terms.mk_var("exist_y", terms.sorts.int_sort);
    let true_term = terms.mk_true();

    let rule_id = system.add_init_rule(
        [("univ_x".to_string(), terms.sorts.int_sort)],
        true_term,
        pred,
        [x, y],
    );

    (terms, system, rule_id, x, y)
}

#[test]
fn test_analyze_populates_existential_vars_from_head() {
    let (terms, system, rule_id, _x, _y) = build_existential_rule();
    let rule = system.get_rule(rule_id).expect("rule must exist");

    let info = ExistentialInfo::analyze(rule, &terms);

    assert!(
        info.has_existentials,
        "a head argument absent from `vars` must be flagged existential"
    );
    assert_eq!(
        info.num_existentials(),
        1,
        "exactly one head argument (exist_y) is undeclared"
    );
    assert_eq!(info.existential_vars[0].0, "exist_y");

    // The declared universal `univ_x` must NOT be misclassified as
    // existential.
    assert!(
        !info
            .existential_vars
            .iter()
            .any(|(name, _)| name == "univ_x")
    );
}

#[test]
fn test_preprocess_rule_applies_skolem_substitution_to_head() {
    let (mut terms, system, rule_id, x, y) = build_existential_rule();
    let rule = system.get_rule(rule_id).expect("rule must exist").clone();
    let pred = rule
        .head
        .as_predicate()
        .expect("head is a predicate application")
        .pred;

    let mut handler = ExistentialHandler::new();
    let transformed = handler
        .preprocess_rule(&mut terms, pred, &rule)
        .expect("preprocessing should not error");

    let RuleHead::Predicate(app) = &transformed.head else {
        panic!("transformed head must still be a predicate application");
    };

    // The universal argument (x) must be left untouched...
    assert_eq!(
        app.args[0], x,
        "a declared universal variable must not be rewritten"
    );
    // ...but the existential argument (y) must have been replaced by
    // a genuinely different (Skolem) term -- this is the exact
    // substitution the old code's own comment admitted never
    // happened ("we would also need to apply the substitution to
    // the rule body and head constraints/arguments").
    assert_ne!(
        app.args[1], y,
        "the existential argument must be replaced by its Skolem term, \
             not left as the original (unbound, out-of-scope) variable"
    );

    let skolem_term = terms.get(app.args[1]).expect("skolem term must exist");
    let TermKind::Var(spur) = &skolem_term.kind else {
        panic!("skolem term must be a variable");
    };
    let skolem_name = terms.resolve_str(*spur).to_string();
    assert!(
        skolem_name.starts_with("sk_exist_y"),
        "expected a Skolem name derived from exist_y, got {skolem_name:?}"
    );

    // The Skolem variable must be declared in the transformed rule's
    // universal variables so the rule remains well-formed (every
    // variable referenced in head/body is declared).
    assert!(
        transformed
            .vars
            .iter()
            .any(|(name, _)| *name == skolem_name),
        "the Skolem variable must be added to the transformed rule's \
             declared variables"
    );
}

// ========  ========
// Unbounded-recursion / conservativeness regressions.
// ========  ========

/// `contains_existential` must answer "yes" for an existential hidden
/// under an operator the old enumeration did not descend into. Answering
/// "no" there let the projector keep a conjunct still quantified over Y.
#[test]
fn contains_existential_sees_through_every_operator() {
    let mut terms = TermManager::new();
    let int_sort = terms.sorts.int_sort;
    let bool_sort = terms.sorts.bool_sort;
    let y = terms.mk_var("y", int_sort);
    let x = terms.mk_var("x", int_sort);
    let zero = terms.mk_int(0);
    let existentials = [("y".to_string(), int_sort)];

    // `Ite(c, y, 0)`: old code returned `false` (no `Ite` arm).
    let cond = terms.mk_var("c", bool_sort);
    let ite = terms.mk_ite(cond, y, zero);
    assert!(
        ExistentialProjector::contains_existential(ite, &terms, &existentials),
        "existential under Ite must be detected"
    );

    // `Implies(x = 0, y = 0)`.
    let x_eq = terms.mk_eq(x, zero);
    let y_eq = terms.mk_eq(y, zero);
    let implies = terms.mk_implies(x_eq, y_eq);
    assert!(
        ExistentialProjector::contains_existential(implies, &terms, &existentials),
        "existential under Implies must be detected"
    );

    // Negative polarity: a formula over `x` only must answer "no".
    assert!(
        !ExistentialProjector::contains_existential(x_eq, &terms, &existentials),
        "a formula free of existentials must not be reported as containing one"
    );
}

/// Deep `Or` nesting must not overflow the stack during projection.
#[test]
fn syntactic_projection_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut terms = TermManager::new();
            let int_sort = terms.sorts.int_sort;
            let x = terms.mk_var("x", int_sort);
            let zero = terms.mk_int(0);
            let atom = terms.mk_eq(x, zero);
            let mut formula = atom;
            for i in 0..DEEP_DEPTH {
                let lit = terms.mk_var(&format!("v{i}"), terms.sorts.bool_sort);
                formula = terms.mk_or([formula, lit]);
            }
            let existentials = [("y".to_string(), int_sort)];
            let projected = ExistentialProjector::project(&mut terms, formula, &existentials);
            assert!(projected.is_ok(), "deep projection must return");
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep projection must not overflow");
}

/// `mbp` must substitute existential variables wherever they occur, not
/// only under the six operators the old walk rebuilt, and must survive
/// deep nesting.
#[test]
fn mbp_substitutes_under_arithmetic_and_survives_depth() {
    let mut terms = TermManager::new();
    let int_sort = terms.sorts.int_sort;
    let x = terms.mk_var("x", int_sort);
    let y = terms.mk_var("y", int_sort);
    let five = terms.mk_int(5);
    // `x + y >= 0` -- `y` sits under `Add`, which the old walk skipped.
    let sum = terms.mk_add([x, y]);
    let zero = terms.mk_int(0);
    let formula = terms.mk_ge(sum, zero);

    let mut model = HashMap::new();
    model.insert(y, five);
    let projected =
        ExistentialProjector::mbp(&mut terms, formula, &model, &[y]).expect("mbp should succeed");

    let names = std::collections::HashSet::from(["y"]);
    assert!(
        !ExistentialProjector::contains_existential_rec(projected, &terms, &names),
        "`y` must be gone from the projected formula"
    );
}

/// Ground folding must produce the same answers as before and must not
/// recurse natively.
#[test]
fn simplify_ground_folds_constants_and_survives_depth() {
    let mut terms = TermManager::new();
    let one = terms.mk_int(1);
    let two = terms.mk_int(2);
    let lt = terms.mk_lt(one, two);
    let folded = ExistentialProjector::simplify_ground(&mut terms, lt);
    assert_eq!(
        terms.get(folded).map(|t| t.kind.clone()),
        Some(nixie_core::TermKind::True),
        "1 < 2 must fold to true"
    );

    let ge = terms.mk_ge(one, two);
    let folded = ExistentialProjector::simplify_ground(&mut terms, ge);
    assert_eq!(
        terms.get(folded).map(|t| t.kind.clone()),
        Some(nixie_core::TermKind::False),
        "1 >= 2 must fold to false"
    );

    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut terms = TermManager::new();
            let bool_sort = terms.sorts.bool_sort;
            let mut formula = terms.mk_var("b0", bool_sort);
            for i in 1..DEEP_DEPTH {
                let lit = terms.mk_var(&format!("b{i}"), bool_sort);
                formula = terms.mk_and([formula, lit]);
            }
            let folded = ExistentialProjector::simplify_ground(&mut terms, formula);
            assert!(terms.get(folded).is_some(), "deep fold must return a term");
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep simplify_ground must return");
}
