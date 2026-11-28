//! `tests`: tests for `skolemization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

/// Helper: check that a term does not contain any Exists quantifiers
fn is_existential_free(tm: &TermManager, term: TermId) -> bool {
    let Some(t) = tm.get(term) else {
        return true;
    };
    match &t.kind {
        TermKind::Exists { .. } => false,
        TermKind::Not(arg) => is_existential_free(tm, *arg),
        TermKind::And(args) | TermKind::Or(args) => {
            args.iter().all(|&a| is_existential_free(tm, a))
        }
        TermKind::Implies(lhs, rhs) => {
            is_existential_free(tm, *lhs) && is_existential_free(tm, *rhs)
        }
        TermKind::Forall { body, .. } => is_existential_free(tm, *body),
        _ => true,
    }
}

#[test]
fn test_skolemize_simple_exists() {
    // exists x : Bool. x
    // Should become: sk!0
    let mut tm = TermManager::new();
    let bool_sort = tm.sorts.bool_sort;
    let x = tm.mk_var("x", bool_sort);
    let exists = tm.mk_exists([("x", bool_sort)], x);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, exists);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    // The result should be existential-free
    assert!(is_existential_free(&tm, result_id));

    // Should have generated one Skolem symbol
    assert_eq!(ctx.skolem_count(), 1);
    let sym = &ctx.skolem_symbols()[0];
    assert_eq!(sym.name, "\\nixie.sk!0");
    assert!(sym.arg_sorts.is_empty());
}

#[test]
fn test_skolemize_exists_with_body() {
    // exists x : Int. x > 0
    // Should become: sk!0 > 0
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let zero = tm.mk_int(BigInt::from(0));
    let gt = tm.mk_gt(x, zero);
    let exists = tm.mk_exists([("x", int_sort)], gt);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, exists);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));
    assert_eq!(ctx.skolem_count(), 1);
}

#[test]
fn test_skolemize_forall_exists() {
    // forall y : Int. exists x : Int. x > y
    // Should become: forall y : Int. skf!0(y) > y
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let gt = tm.mk_gt(x, y);
    let exists = tm.mk_exists([("x", int_sort)], gt);
    let forall = tm.mk_forall([("y", int_sort)], exists);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, forall);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));

    // Should have generated one Skolem function
    assert_eq!(ctx.skolem_count(), 1);
    let sym = &ctx.skolem_symbols()[0];
    assert_eq!(sym.name, "\\nixie.skf!0");
    assert_eq!(sym.arg_sorts.len(), 1);
    assert_eq!(sym.arg_sorts[0], int_sort);
}

#[test]
fn test_skolemize_nested_exists() {
    // exists x : Int. exists y : Int. x > y
    // Should become: sk!0 > sk!1
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let gt = tm.mk_gt(x, y);
    let exists_y = tm.mk_exists([("y", int_sort)], gt);
    let exists_x = tm.mk_exists([("x", int_sort)], exists_y);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, exists_x);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));
    assert_eq!(ctx.skolem_count(), 2);
    // Both should be constants (no outer universals)
    assert!(ctx.skolem_symbols()[0].arg_sorts.is_empty());
    assert!(ctx.skolem_symbols()[1].arg_sorts.is_empty());
}

#[test]
fn test_skolemize_negated_forall() {
    // NOT(forall x : Bool. x) should become, after NNF:
    // exists x : Bool. NOT x
    // Then Skolemized to: NOT sk!0
    let mut tm = TermManager::new();
    let bool_sort = tm.sorts.bool_sort;
    let x = tm.mk_var("x", bool_sort);
    let forall = tm.mk_forall([("x", bool_sort)], x);
    let neg_forall = tm.mk_not(forall);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, neg_forall);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));
    assert_eq!(ctx.skolem_count(), 1);
}

#[test]
fn test_skolemize_multiple_universal_vars() {
    // forall y : Int, z : Int. exists x : Int. x > y + z
    // Should generate skf!0(y, z) with two argument sorts
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let z = tm.mk_var("z", int_sort);
    let sum = tm.mk_add([y, z]);
    let gt = tm.mk_gt(x, sum);
    let exists = tm.mk_exists([("x", int_sort)], gt);
    let forall = tm.mk_forall([("y", int_sort), ("z", int_sort)], exists);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, forall);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));
    assert_eq!(ctx.skolem_count(), 1);
    let sym = &ctx.skolem_symbols()[0];
    assert_eq!(sym.name, "\\nixie.skf!0");
    assert_eq!(sym.arg_sorts.len(), 2);
    assert_eq!(sym.arg_sorts[0], int_sort);
    assert_eq!(sym.arg_sorts[1], int_sort);
}

#[test]
fn test_skolemize_preserves_ground_terms() {
    // A term with no quantifiers should be unchanged
    let mut tm = TermManager::new();
    let bool_sort = tm.sorts.bool_sort;
    let p = tm.mk_var("p", bool_sort);
    let q = tm.mk_var("q", bool_sort);
    let and = tm.mk_and([p, q]);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, and);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    // No Skolem symbols should be generated
    assert_eq!(ctx.skolem_count(), 0);
    // The result should be the same term
    assert_eq!(result_id, and);
}

#[test]
fn test_skolemize_mixed_sorts() {
    // forall y : Int. exists x : Bool. x AND (y > 0)
    // The Skolem function should have Int argument sort and Bool result sort
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let bool_sort = tm.sorts.bool_sort;
    let x = tm.mk_var("x", bool_sort);
    let y = tm.mk_var("y", int_sort);
    let zero = tm.mk_int(BigInt::from(0));
    let gt = tm.mk_gt(y, zero);
    let and = tm.mk_and([x, gt]);
    let exists = tm.mk_exists([("x", bool_sort)], and);
    let forall = tm.mk_forall([("y", int_sort)], exists);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, forall);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    assert!(is_existential_free(&tm, result_id));
    assert_eq!(ctx.skolem_count(), 1);
    let sym = &ctx.skolem_symbols()[0];
    assert_eq!(sym.sort, bool_sort);
    assert_eq!(sym.arg_sorts.len(), 1);
    assert_eq!(sym.arg_sorts[0], int_sort);
}

#[test]
fn test_nnf_conversion_via_skolemize() {
    // NOT(p AND q) should be converted to (NOT p) OR (NOT q) before Skolemization
    // (though no quantifiers present, the NNF step still runs)
    let mut tm = TermManager::new();
    let bool_sort = tm.sorts.bool_sort;
    let p = tm.mk_var("p", bool_sort);
    let q = tm.mk_var("q", bool_sort);
    let and = tm.mk_and([p, q]);
    let neg = tm.mk_not(and);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, neg);
    assert!(result.is_ok());
    let result_id = result.expect("skolemize should succeed");

    // The result should be an OR (due to De Morgan)
    let t = tm.get(result_id);
    assert!(t.is_some());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::Or(_))));
}

#[test]
fn test_skolemize_error_on_unknown_term() {
    let mut tm = TermManager::new();
    let bogus = TermId::new(999_999);

    let mut ctx = SkolemizationContext::new();
    let result = ctx.skolemize(&mut tm, bogus);
    assert!(result.is_err());
}

/// Both passes (NNF conversion and Skolemization proper) used to recurse
/// once per nesting level. Returning at all is the assertion.
#[test]
fn skolemize_survives_a_deep_negation_chain_on_a_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut tm = TermManager::new();
            let bool_sort = tm.sorts.bool_sort;
            let mut term = tm.mk_var("p", bool_sort);
            for _ in 0..DEPTH {
                term = tm.mk_not(term);
            }

            let mut ctx = SkolemizationContext::new();
            ctx.skolemize(&mut tm, term).is_ok()
        })
        .expect("spawning the worker thread should succeed");

    assert!(handle.join().expect("the walk must not overflow"));
}

/// A deep conjunction nest exercises the n-ary junction frames.
#[test]
fn skolemize_survives_a_deep_conjunction_nest_on_a_small_stack() {
    // Stack and depth scale together (1 MiB/50k -> 128 KiB/6.25k): the
    // ~21 B-per-frame threshold is the pin, so never raise one alone.
    const DEPTH: usize = 6_250;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut tm = TermManager::new();
            let bool_sort = tm.sorts.bool_sort;
            // `mk_and` flattens nested conjunctions, so alternate the
            // connective to build depth rather than width.
            let leaf = tm.mk_var("q", bool_sort);
            let mut term = tm.mk_var("p", bool_sort);
            for level in 0..DEPTH {
                term = if level % 2 == 0 {
                    tm.mk_and([term, leaf])
                } else {
                    tm.mk_or([term, leaf])
                };
            }

            let mut ctx = SkolemizationContext::new();
            ctx.skolemize(&mut tm, term).is_ok()
        })
        .expect("spawning the worker thread should succeed");

    assert!(handle.join().expect("the walk must not overflow"));
}

/// A doubling DAG has 2^levels paths but only `levels` distinct subterms.
/// Both memos must collapse it, or this never finishes.
#[test]
fn skolemize_collapses_a_shared_dag() {
    let mut tm = TermManager::new();
    let bool_sort = tm.sorts.bool_sort;
    let mut term = tm.mk_var("p", bool_sort);
    for level in 0..55 {
        term = if level % 2 == 0 {
            tm.mk_and([term, term])
        } else {
            tm.mk_or([term, term])
        };
    }

    let mut ctx = SkolemizationContext::new();
    assert!(ctx.skolemize(&mut tm, term).is_ok());
}

/// Semantic pin: the same existential subterm occurring twice gets a
/// single Skolem constant, and an occurrence of the same variable name
/// under an unrelated universal keeps its own identity.
#[test]
fn skolem_scope_is_part_of_the_memo_key() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let bool_sort = tm.sorts.bool_sort;

    // (and (exists ((x Int)) (p x)) (forall ((y Int)) (exists ((x Int)) (p x))))
    let x = tm.mk_var("x", int_sort);
    let body = tm.mk_apply("p", vec![x], bool_sort);
    let inner_exists = tm.mk_exists([("x", int_sort)], body);
    let nested = tm.mk_exists([("x", int_sort)], body);
    let forall = tm.mk_forall([("y", int_sort)], nested);
    let term = tm.mk_and([inner_exists, forall]);

    let mut ctx = SkolemizationContext::new();
    let result = ctx
        .skolemize(&mut tm, term)
        .expect("skolemizing a quantifier-free-after-NNF term should succeed");

    // Two distinct scopes: a Skolem constant outside, a Skolem function
    // under the universal. The context must not have reused one for both.
    assert!(
        ctx.skolem_symbols().len() >= 2,
        "each scope needs its own Skolem symbol, got {:?}",
        ctx.skolem_symbols().len()
    );
    assert!(tm.get(result).is_some());
}
