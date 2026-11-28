//! `tests`: tests for `finite_uninterpreted`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn propose(source: &str) -> (Context, bool) {
    let mut ctx = Context::new();
    ctx.execute_script(source).expect("script");
    ctx.last_result = Some(SolverResult::Sat);
    let result = ctx.publish_finite_uninterpreted();
    (ctx, result)
}

#[test]
fn incompatible_quantifiers_cannot_share_different_interpretations() {
    let (_, valid) = propose(
        "(declare-sort U 0)(declare-fun p (U) Bool)
            (assert (forall ((x U)) (p x)))(assert (exists ((x U)) (not (p x))))",
    );
    assert!(!valid);
}

#[test]
fn finite_function_results_are_closed_and_queries_read_the_same_table() {
    let (mut ctx, valid) = propose(
        "(declare-sort U 0)(declare-const a U)(declare-fun f (U) U)
            (assert (forall ((x U)) (= (f (f x)) x)))
            (assert (forall ((x U)) (not (= (f x) x))))",
    );
    assert!(valid);
    let a = ctx
        .declared_consts
        .iter()
        .find(|d| d.name == "a")
        .expect("a")
        .term;
    let sort = ctx.terms.get(a).expect("sort").sort;
    let fa = ctx.terms.mk_apply("f", vec![a], sort);
    let ffa = ctx.terms.mk_apply("f", vec![fa], sort);
    let involution = ctx.terms.mk_eq(ffa, a);
    let fixed = ctx.terms.mk_eq(fa, a);
    let keys = ["(= (f (f a)) a)", "(= (f a) a)", "a", "(f a)"].map(str::to_owned);
    let out = ctx.format_get_value(&[involution, fixed, a, fa], &keys);
    assert!(out.contains("((= (f (f a)) a) true)"), "{out}");
    assert!(out.contains("((= (f a) a) false)"), "{out}");
    assert!(out.contains("(f a) @uc_U_"), "{out}");
}

#[test]
fn negated_alternation_is_expanded_with_its_original_polarity() {
    let (_, valid) = propose(
        "(declare-sort U 0)(assert (not (forall ((x U)) (exists ((y U)) (distinct x y)))))",
    );
    assert!(valid);
    let (_, invalid) =
        propose("(declare-sort U 0)(assert (not (forall ((x U)) (exists ((y U)) (= x y)))))");
    assert!(!invalid);
}
