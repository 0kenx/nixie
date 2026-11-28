//! `tests`: tests for `generalize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth shared by the deep-recursion tests below.
///
/// The two are scaled together on purpose: what these tests actually pin
/// is the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive estimator needs far more than
/// that per frame and still overflows, so the regression keeps every bit
/// of its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and` flattens its arguments, so a chain built with
/// `acc = mk_and([acc, atom])` is quadratic, and 50_000 levels cost tens
/// of GB of live terms. Never raise `DEEP_DEPTH` without raising
/// `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_generalizer_creation() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();
    let _gen = Generalizer::new(&mut terms, &system);
}

#[test]
fn test_extract_cube_single() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);

    let cube = Generalizer::extract_cube(&terms, x);
    assert_eq!(cube.len(), 1);
    assert_eq!(cube[0], x);
}

#[test]
fn test_extract_cube_conjunction() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let y = terms.mk_var("y", terms.sorts.int_sort);
    let z = terms.mk_var("z", terms.sorts.int_sort);

    let conj = terms.mk_and(vec![x, y, z]);

    let cube = Generalizer::extract_cube(&terms, conj);
    assert_eq!(cube.len(), 3);
    assert!(cube.contains(&x));
    assert!(cube.contains(&y));
    assert!(cube.contains(&z));
}

#[test]
fn test_generalization_result() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let y = terms.mk_var("y", terms.sorts.int_sort);

    let result = GeneralizationResult::new(vec![x, y]);
    assert_eq!(result.lemma.len(), 2);
    assert!(!result.is_inductive);

    let formula = result.to_formula(&mut terms);
    // Should be a conjunction
    if let Some(term) = terms.get(formula) {
        assert!(matches!(term.kind, TermKind::And(_)));
    }
}

#[test]
fn test_generalization_result_single() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);

    let result = GeneralizationResult::new(vec![x]);
    let formula = result.to_formula(&mut terms);
    assert_eq!(formula, x);
}

#[test]
fn test_generalization_result_empty() {
    let mut terms = TermManager::new();
    let result = GeneralizationResult::new(Vec::<TermId>::new());
    let formula = result.to_formula(&mut terms);
    assert_eq!(formula, terms.mk_true());
}

/// Size and cost must keep their exact previous values, and must be
/// computed without native recursion or DAG re-expansion.
#[test]
fn term_size_and_cost_are_pinned_and_dag_linear() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    // `x + 1`: Add(1) + x(1) + 1(1) = 3 nodes; cost 5 + 1 + 1 = 7.
    let sum = terms.mk_add([x, one]);
    let zero = terms.mk_int(0);
    // `x + 1 >= 0`: 1 + 3 + 1 = 5 nodes; cost 4 + 7 + 1 = 12.
    let atom = terms.mk_ge(sum, zero);

    let system = ChcSystem::new();
    let generalizer = Generalizer::new(&mut terms, &system);
    assert_eq!(
        generalizer.term_size(atom),
        5,
        "term_size must be unchanged"
    );
    assert_eq!(
        generalizer.term_cost(atom),
        12,
        "term_cost must be unchanged"
    );

    // A 60-deep doubling DAG has 2^60 tree paths: without the memo this
    // never finishes.
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let mut shared = terms.mk_add([x, one]);
    for _ in 0..60 {
        shared = terms.mk_add([shared, shared]);
    }
    let system = ChcSystem::new();
    let generalizer = Generalizer::new(&mut terms, &system);
    assert!(generalizer.term_size(shared) > 0);
    assert!(generalizer.term_cost(shared) > 0);
}

/// Neither estimate may overflow the stack on deeply nested input.
#[test]
fn term_size_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut terms = TermManager::new();
            let mut current = terms.mk_var("x", terms.sorts.int_sort);
            for i in 0..DEEP_DEPTH {
                let k = terms.mk_int(i);
                current = terms.mk_add([current, k]);
            }
            let system = ChcSystem::new();
            let generalizer = Generalizer::new(&mut terms, &system);
            assert!(generalizer.term_size(current) > DEEP_DEPTH as usize);
            assert!(generalizer.term_cost(current) > DEEP_DEPTH as usize);
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep term_size must return");
}

/// Variables under operators the old enumeration skipped must be found.
#[test]
fn collect_vars_sees_through_ite() {
    let mut terms = TermManager::new();
    let int_sort = terms.sorts.int_sort;
    let bool_sort = terms.sorts.bool_sort;
    let x = terms.mk_var("x", int_sort);
    let y = terms.mk_var("y", int_sort);
    let cond = terms.mk_var("c", bool_sort);
    let ite = terms.mk_ite(cond, x, y);
    let vars = Generalizer::collect_vars(&terms, ite);
    assert!(vars.contains(&x) && vars.contains(&y) && vars.contains(&cond));
}

/// A deeply nested cube must be extracted without overflowing, and the
/// literal-ordering/dedup rules must be preserved.
#[test]
fn extract_cube_survives_deep_nesting_and_pins_rules() {
    let mut terms = TermManager::new();
    let int_sort = terms.sorts.int_sort;
    let x = terms.mk_var("x", int_sort);
    let zero = terms.mk_int(0);
    let a = terms.mk_ge(x, zero);
    let b = terms.mk_lt(x, zero);
    let truth = terms.mk_true();
    // `a /\ true /\ b /\ a` -> [a, b] (true skipped, duplicate dropped).
    let cube_term = terms.mk_and([a, truth, b, a]);
    assert_eq!(Generalizer::extract_cube(&terms, cube_term), vec![a, b]);

    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut terms = TermManager::new();
            let int_sort = terms.sorts.int_sort;
            let zero = terms.mk_int(0);
            let first = terms.mk_var("v0", int_sort);
            let mut formula = terms.mk_ge(first, zero);
            for i in 1..DEEP_DEPTH {
                let v = terms.mk_var(&format!("v{i}"), int_sort);
                let atom = terms.mk_ge(v, zero);
                formula = terms.mk_and([formula, atom]);
            }
            assert!(Generalizer::extract_cube(&terms, formula).len() >= DEEP_DEPTH as usize);
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep cube extraction must return");
}
