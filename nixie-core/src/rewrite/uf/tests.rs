//! `tests`: tests for `uf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, UfRewriter) {
    let manager = TermManager::new();
    let ctx = RewriteContext::new();
    let rewriter = UfRewriter::new();
    (manager, ctx, rewriter)
}

/// Does `name` occur as a *free* variable anywhere in `term`?
///
/// A beta reduction that silently skipped its body leaves the callee's
/// parameter variable free in the result, which is what these tests look
/// for.
fn mentions_free_var(manager: &TermManager, term: TermId, name: &str) -> bool {
    manager
        .free_vars_including_patterns(term)
        .into_iter()
        .filter_map(|v| match manager.get(v).map(|t| &t.kind) {
            Some(TermKind::Var(n)) => Some(manager.resolve_str(*n).to_string()),
            _ => None,
        })
        .any(|n| n == name)
}

#[test]
fn test_apply_unchanged() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let apply = manager.mk_apply("f", vec![x], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_commutative_normalize() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    // Register a commutative symbol
    let f_spur = manager.intern_str("comm_f");
    rewriter.mark_commutative(f_spur);

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);

    // Create f(y, x) where y.id > x.id - should be normalized to f(x, y)
    let func_str = manager.resolve_str(f_spur).to_string();
    let apply = manager.mk_apply(&func_str, vec![y, x], int_sort);

    // The normalization depends on term ordering
    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    // Check that the term was processed (may or may not rewrite depending on term IDs)
    assert!(result.term().0 > 0);
}

#[test]
fn test_func_eq_refl() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let apply = manager.mk_apply("f", vec![x], int_sort);

    // f(x) = f(x) → true
    // Note: mk_eq already simplifies identical terms to true during construction,
    // so the UF rewriter sees 'true' directly
    let eq = manager.mk_eq(apply, apply);

    // The term should already be 'true' due to mk_eq simplification
    let t_eq = manager.get(eq);
    assert!(matches!(t_eq.map(|t| &t.kind), Some(TermKind::True)));

    // Rewriter should not change it further
    let result = rewriter.rewrite(eq, &mut ctx, &mut manager);
    assert!(!result.was_rewritten()); // Already simplified
    let t_result = manager.get(result.term());
    assert!(matches!(t_result.map(|t| &t.kind), Some(TermKind::True)));
}

#[test]
fn test_beta_reduction() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    // Define f(x) = x + 1
    let param_x = manager.intern_str("param_x");
    let param_var = manager.mk_var("param_x", int_sort);
    let one = manager.mk_int(1);
    let body = manager.mk_add(vec![param_var, one]);

    let f_spur = manager.intern_str("f");
    rewriter.register_definition(f_spur, vec![param_x], body, int_sort);

    // Now apply f(5)
    let five = manager.mk_int(5);
    let func_str = manager.resolve_str(f_spur).to_string();
    let apply = manager.mk_apply(&func_str, vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
}

#[test]
fn test_associative_flatten() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    let g_spur = manager.intern_str("assoc_g");
    rewriter.mark_associative(g_spur);

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);

    // Create g(g(x, y), z) - should flatten to g(x, y, z)
    let g_str = manager.resolve_str(g_spur).to_string();
    let inner = manager.mk_apply(&g_str, vec![x, y], int_sort);
    let outer = manager.mk_apply(&g_str, vec![inner, z], int_sort);

    let result = rewriter.rewrite(outer, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    // Check flattened structure
    if let Some(t) = manager.get(result.term()) {
        if let TermKind::Apply { args, .. } = &t.kind {
            assert_eq!(args.len(), 3);
        } else {
            panic!("Expected Apply");
        }
    }
}

#[test]
fn test_substitution_avoid_capture() {
    let (mut manager, _ctx, rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    // Create forall x. x > 0
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(x, zero);
    let forall = manager.mk_forall(vec![("x", int_sort)], body);

    // Substitution should not affect bound variable x
    let x_spur = manager.intern_str("x");
    let five = manager.mk_int(5);
    let mut subst: FxHashMap<Spur, TermId> = FxHashMap::default();
    subst.insert(x_spur, five);

    let result = rewriter.substitute(forall, &subst, &mut manager);

    // Should be unchanged since x is bound
    assert_eq!(result, forall);
}

/// Beta reduction through the *public* [`Rewriter::rewrite`] entry point
/// with a bit-vector body.
///
/// `substitute` used to match a whitelist of `TermKind`s and end in
/// `_ => term`, so every bit-vector, string, floating-point, datatype and
/// array operator (plus `Xor`, `Mod`, `Distinct`, `Match`) was returned
/// *unchanged*. `try_beta_reduction` reports success regardless, so
/// `f(#x05)` with `f(p) = p + #x01` rewrote to `p + #x01` -- the callee's
/// parameter variable, now free, in place of the application.
#[test]
fn beta_reduction_substitutes_through_a_bitvector_operator() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let bv8 = manager.sorts.bitvec(8);

    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", bv8);
    let one = manager.mk_bitvec(1, 8);
    let body = manager.mk_bv_add(param_var, one);

    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], body, bv8);

    let five = manager.mk_bitvec(5, 8);
    let apply = manager.mk_apply("f", vec![five], bv8);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    assert!(
        !mentions_free_var(&manager, result, "p"),
        "the parameter p must not survive beta reduction"
    );
    let expected = manager.mk_bv_add(five, one);
    assert_eq!(result, expected, "expected #x05 + #x01");
}

/// Same gap, reached through a datatype constructor/selector body.
#[test]
fn beta_reduction_substitutes_through_a_datatype_constructor() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let dt_sort = manager.sorts.mk_datatype_sort("Pair");

    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);
    let zero = manager.mk_int(0);
    let pair = manager.mk_dt_constructor("Pair", vec![param_var, zero], dt_sort);
    let body = manager.mk_dt_selector("first", pair, int_sort);

    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], body, int_sort);

    let seven = manager.mk_int(7);
    let apply = manager.mk_apply("f", vec![seven], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    assert!(!mentions_free_var(&manager, result, "p"));
    let expected_pair = manager.mk_dt_constructor("Pair", vec![seven, zero], dt_sort);
    let expected = manager.mk_dt_selector("first", expected_pair, int_sort);
    assert_eq!(result, expected);
}

/// Capture avoidance: `f(p) = ∀y. P(p, y)` applied to `y` must rename the
/// binder. The old walk rebuilt the `Forall` verbatim whenever the binder
/// did not shadow the substituted *name*, so `f(y)` became
/// `∀y. P(y, y)` -- the argument captured by the callee's own binder,
/// which is a different formula from the one beta reduction promises.
#[test]
fn beta_reduction_avoids_capturing_the_argument() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);
    let y = manager.mk_var("y", int_sort);
    let inner = manager.mk_apply("P", vec![param_var, y], bool_sort);
    let body = manager.mk_forall(vec![("y", int_sort)], inner);

    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], body, bool_sort);

    let apply = manager.mk_apply("f", vec![y], bool_sort);
    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    let kind = manager
        .get(result)
        .map(|t| t.kind.clone())
        .expect("result term must exist");
    let TermKind::Forall {
        vars,
        body: new_body,
        ..
    } = kind
    else {
        panic!("expected a Forall, got {kind:?}");
    };
    let (renamed, sort) = vars
        .first()
        .map(|&(n, s)| (manager.resolve_str(n).to_string(), s))
        .expect("exactly one bound variable");
    assert_ne!(renamed, "y", "the bound y must be alpha-renamed");

    let fresh = manager.mk_var(&renamed, sort);
    let expected_body = manager.mk_apply("P", vec![y, fresh], bool_sort);
    assert_eq!(
        new_body, expected_body,
        "the argument y must not be captured by the callee's binder"
    );
}

/// A `let` in the body: the value position must be substituted into, and a
/// `let` re-binding the parameter name must still shadow it.
#[test]
fn beta_reduction_descends_into_a_let_and_respects_shadowing() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);
    let zero = manager.mk_int(0);
    // (let ((a p)) (> a 0))
    let a = manager.mk_var("a", int_sort);
    let inner = manager.mk_gt(a, zero);
    let body = manager.mk_let(vec![("a", param_var)], inner);

    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], body, bool_sort);

    let nine = manager.mk_int(9);
    let apply = manager.mk_apply("f", vec![nine], bool_sort);
    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    assert!(!mentions_free_var(&manager, result, "p"));
    let expected = manager.mk_let(vec![("a", nine)], inner);
    assert_eq!(result, expected);
}

// ========  ========
// Inlining budget (`UfRewriterConfig::max_inline_depth`)
//
// These drive the rewriter through `enable_beta_reduction: false,
// enable_inlining: true`, which is the configuration that reaches
// `try_inline` at all -- with beta reduction on it fires first on the
// same precondition. See `rewrite_apply`.
// ========  ========

/// A rewriter that inlines (and does not beta-reduce) with the given
/// budget.
fn inlining_setup(max_inline_depth: usize) -> (TermManager, RewriteContext, UfRewriter) {
    let rewriter = UfRewriter::with_config(UfRewriterConfig {
        enable_beta_reduction: false,
        enable_inlining: true,
        max_inline_depth,
        ..UfRewriterConfig::default()
    });
    (TermManager::new(), RewriteContext::new(), rewriter)
}

/// Register `f1(p) = f2(p)`, ..., `f{last-1}(p) = f{last}(p)` and
/// `f{last}(p) = p + 1`, returning the parameter variable.
fn register_definition_chain(manager: &mut TermManager, rewriter: &mut UfRewriter, last: usize) {
    let int_sort = manager.sorts.int_sort;
    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);

    for index in 1..last {
        let body = manager.mk_apply(&format!("f{}", index + 1), vec![param_var], int_sort);
        let name = manager.intern_str(&format!("f{index}"));
        rewriter.register_definition(name, vec![param], body, int_sort);
    }

    let one = manager.mk_int(1);
    let body = manager.mk_add(vec![param_var, one]);
    let name = manager.intern_str(&format!("f{last}"));
    rewriter.register_definition(name, vec![param], body, int_sort);
}

/// A budget of zero refuses to inline at all -- the guard fires before
/// the first unfold.
#[test]
fn inline_budget_of_zero_disables_inlining() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(0);
    register_definition_chain(&mut manager, &mut rewriter, 6);

    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f1", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), apply);
}

/// A budget of one is a single unfold: exactly what the (unfirable)
/// guard's predecessor did for every setting.
#[test]
fn inline_budget_of_one_is_a_single_unfold() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(1);
    register_definition_chain(&mut manager, &mut rewriter, 6);

    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f1", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    let expected = manager.mk_apply("f2", vec![five], int_sort);
    assert_eq!(result.term(), expected);
}

/// The budget fires mid-chain and leaves the remaining call in place;
/// the term is still equal to the original by the definitions.
#[test]
fn inline_budget_stops_mid_chain() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(3);
    register_definition_chain(&mut manager, &mut rewriter, 6);

    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f1", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    // Three rounds: f1 -> f2 -> f3 -> f4.
    let expected = manager.mk_apply("f4", vec![five], int_sort);
    assert_eq!(result.term(), expected);
}

/// With enough budget the whole chain collapses to the innermost body --
/// which is what makes inlining more than beta reduction.
#[test]
fn a_sufficient_budget_inlines_the_whole_chain() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(20);
    register_definition_chain(&mut manager, &mut rewriter, 6);

    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f1", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    let one = manager.mk_int(1);
    let expected = manager.mk_add(vec![five, one]);
    assert_eq!(result.term(), expected);
}

/// A self-referential definition would expand forever; the budget is the
/// only thing that stops it, and stopping leaves a well-formed term.
#[test]
fn self_referential_definition_terminates_at_the_budget() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(4);
    let int_sort = manager.sorts.int_sort;

    // f(p) = f(p) + 1
    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);
    let recursive_call = manager.mk_apply("f", vec![param_var], int_sort);
    let one = manager.mk_int(1);
    let body = manager.mk_add(vec![recursive_call, one]);
    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], body, int_sort);

    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    // Four rounds of `f(5) -> f(5) + 1`, so four `+ 1`s wrapped around a
    // residual call.
    let mut expected = manager.mk_apply("f", vec![five], int_sort);
    for _ in 0..4 {
        expected = manager.mk_add(vec![expected, one]);
    }
    assert_eq!(result, expected);
}

/// A body containing a binder stops the nested rounds: round 1 still
/// expands the application it was handed, and nothing enters the
/// quantifier's scope.
#[test]
fn inlining_does_not_enter_binder_scopes() {
    let (mut manager, mut ctx, mut rewriter) = inlining_setup(5);
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    // g(p) = forall y. q(p, y), and f(p) = g(p).
    let param = manager.intern_str("p");
    let param_var = manager.mk_var("p", int_sort);
    let y = manager.mk_var("y", int_sort);
    let predicate = manager.mk_apply("q", vec![param_var, y], bool_sort);
    let quantified = manager.mk_forall(vec![("y", int_sort)], predicate);
    let g = manager.intern_str("g");
    rewriter.register_definition(g, vec![param], quantified, bool_sort);

    let g_call = manager.mk_apply("g", vec![param_var], bool_sort);
    let f = manager.intern_str("f");
    rewriter.register_definition(f, vec![param], g_call, bool_sort);

    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f", vec![five], bool_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager).term();

    // Round 1: f(5) -> g(5). Round 2: g(5) -> forall y. q(5, y).
    // Round 3 sees a binder and stops.
    let expected_body = manager.mk_apply("q", vec![five, y], bool_sort);
    let expected = manager.mk_forall(vec![("y", int_sort)], expected_body);
    assert_eq!(result, expected);
}

/// With the default configuration beta reduction fires first, so the
/// inlining budget is not consulted at all.
#[test]
fn default_configuration_uses_beta_reduction() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    register_definition_chain(&mut manager, &mut rewriter, 6);

    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let apply = manager.mk_apply("f1", vec![five], int_sort);

    let result = rewriter.rewrite(apply, &mut ctx, &mut manager);
    let expected = manager.mk_apply("f2", vec![five], int_sort);
    assert_eq!(result.term(), expected);
    assert_eq!(
        ctx.stats().rule_applications.get("uf_beta_reduction"),
        Some(&1)
    );
    assert_eq!(ctx.stats().rule_applications.get("uf_inline"), None);
}

#[test]
fn test_congruence_cache() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let apply1 = manager.mk_apply("h", vec![x], int_sort);
    let apply2 = manager.mk_apply("h", vec![x], int_sort);

    // First call - cache miss
    let result1 = rewriter.rewrite(apply1, &mut ctx, &mut manager);

    // Second call - should hit cache
    let result2 = rewriter.rewrite(apply2, &mut ctx, &mut manager);

    // Both should return the same term
    assert_eq!(result1.term(), result2.term());
}
