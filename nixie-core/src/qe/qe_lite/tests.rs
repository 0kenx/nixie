//! `tests`: tests for `qe_lite`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_qe_lite_config() {
    let config = QeLiteConfig::default();
    assert_eq!(config.max_formula_size, 1000);
    assert!(config.equality_substitution);
    assert!(config.bound_elimination);
}

#[test]
fn test_qe_lite_result() {
    let t = TermId::from(1u32);
    let elim = QeLiteResult::Eliminated(t);
    assert!(elim.is_eliminated());
    assert_eq!(elim.result_term(), Some(t));

    let unchanged = QeLiteResult::Unchanged;
    assert!(!unchanged.is_eliminated());
    assert_eq!(unchanged.result_term(), None);
}

#[test]
fn test_qe_lite_creation() {
    let solver = QeLiteSolver::new();
    assert_eq!(solver.stats().attempts, 0);
}

#[test]
fn test_qe_lite_stats() {
    let stats = QeLiteStats::default();
    assert_eq!(stats.attempts, 0);
    assert_eq!(stats.successes, 0);
}

#[test]
fn test_qe_lite_with_config() {
    let config = QeLiteConfig {
        max_formula_size: 500,
        equality_substitution: false,
        bound_elimination: true,
        divisibility_handling: false,
    };
    let solver = QeLiteSolver::with_config(config.clone());
    assert_eq!(solver.config.max_formula_size, 500);
    assert!(!solver.config.equality_substitution);
}

#[test]
fn test_reset_stats() {
    let mut solver = QeLiteSolver::new();
    solver.stats.attempts = 10;
    solver.reset_stats();
    assert_eq!(solver.stats().attempts, 0);
}

fn int_var(tm: &mut TermManager, name: &str) -> TermId {
    let int_sort = tm.sorts.int_sort;
    tm.mk_var(name, int_sort)
}

#[test]
fn exists_unused_variable_is_dropped() {
    // ∃x. (y > 0) ≡ (y > 0).
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let y = int_var(&mut tm, "y");
    let zero = tm.mk_int(0);
    let body = tm.mk_gt(y, zero);
    let quant = tm.mk_exists([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert_eq!(result, QeLiteResult::Eliminated(body));
}

#[test]
fn exists_equality_substitution() {
    // ∃x. (x = y ∧ z > x) ≡ (z > y), with x eliminated by DER.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let z = int_var(&mut tm, "z");
    let eq = tm.mk_eq(x, y);
    let gt = tm.mk_gt(z, x);
    let body = tm.mk_and(vec![eq, gt]);
    let quant = tm.mk_exists([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert!(result.is_eliminated());
    let term = result.result_term().expect("has term");
    let x_spur = tm.intern_str("x");
    assert!(!mentions(term, x_spur, &tm), "x still present");
    // The eliminated body must still constrain z relative to y (z > y).
    let z = int_var(&mut tm, "z");
    let y = int_var(&mut tm, "y");
    let expected = tm.mk_gt(z, y);
    let expected_s = tm.simplify(expected);
    let simplified = tm.simplify(term);
    assert_eq!(simplified, expected_s);
}

#[test]
fn exists_distribution_over_conjunction() {
    // ∃x. (y > 0 ∧ x = z ∧ w < x) – x-free conjunct pulled out, DER on rest.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let z = int_var(&mut tm, "z");
    let w = int_var(&mut tm, "w");
    let zero = tm.mk_int(0);
    let a = tm.mk_gt(y, zero);
    let b = tm.mk_eq(x, z);
    let c = tm.mk_lt(w, x);
    let body = tm.mk_and(vec![a, b, c]);
    let quant = tm.mk_exists([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert!(result.is_eliminated());
    let term = result.result_term().expect("has term");
    let x_spur = tm.intern_str("x");
    assert!(!mentions(term, x_spur, &tm), "x still present");
}

#[test]
fn exists_without_cheap_rule_is_unchanged() {
    // ∃x. (x > 0 ∧ x < y) has no cheap rule → honest Unchanged.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let zero = tm.mk_int(0);
    let a = tm.mk_gt(x, zero);
    let b = tm.mk_lt(x, y);
    let body = tm.mk_and(vec![a, b]);
    let quant = tm.mk_exists([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert_eq!(result, QeLiteResult::Unchanged);
}

#[test]
fn forall_unused_variable_is_dropped() {
    // ∀x. (y > 0) ≡ (y > 0).
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let y = int_var(&mut tm, "y");
    let zero = tm.mk_int(0);
    let body = tm.mk_gt(y, zero);
    let quant = tm.mk_forall([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert_eq!(result, QeLiteResult::Eliminated(body));
}

#[test]
fn forall_equality_substitution() {
    // ∀x. (x = 5 → x > 3) ≡ (5 > 3) ≡ true.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = int_var(&mut tm, "x");
    let five = tm.mk_int(5);
    let three = tm.mk_int(3);
    let eq = tm.mk_eq(x, five);
    let gt = tm.mk_gt(x, three);
    let body = tm.mk_implies(eq, gt);
    let quant = tm.mk_forall([("x", int_sort)], body);

    let mut solver = QeLiteSolver::new();
    let result = solver.eliminate(quant, &mut tm);
    assert!(result.is_eliminated());
    let term = result.result_term().expect("has term");
    let x_spur = tm.intern_str("x");
    assert!(!mentions(term, x_spur, &tm), "x still present");
    let simplified = tm.simplify(term);
    assert!(matches!(
        tm.get(simplified).map(|t| &t.kind),
        Some(TermKind::True)
    ));
}

/// Local occurrence check mirroring the module's internal one.
fn mentions(id: TermId, name: Spur, tm: &TermManager) -> bool {
    let Some(term) = tm.get(id) else {
        return false;
    };
    if let TermKind::Var(s) = term.kind {
        return s == name;
    }
    crate::ast::traversal::get_children(&term.kind)
        .iter()
        .any(|&c| mentions(c, name, tm))
}

#[test]
fn contains_var_shallow_true_and_false() {
    // Direct behaviour-preservation pin for the iterative rewrite: `var`
    // present deep inside one operand (true), absent from an unrelated
    // term built from different variables (false).
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let z = int_var(&mut tm, "z");
    let zero = tm.mk_int(0);

    let inner = tm.mk_add(vec![y, x]);
    let haystack = tm.mk_gt(inner, zero);
    assert!(
        contains_var(haystack, x, &tm),
        "x occurs inside (y + x) > 0"
    );
    assert!(
        contains_var(haystack, y, &tm),
        "y occurs inside (y + x) > 0"
    );
    assert!(
        !contains_var(haystack, z, &tm),
        "z does not occur anywhere in (y + x) > 0"
    );

    let _ = int_sort;
}

#[test]
fn contains_var_deep_chain_on_tiny_stack_finds_and_misses_correctly() {
    // Regression: `contains_var` used to recurse natively once per level
    // of term nesting with no depth guard at all. Built iteratively
    // (never recursively, which would overflow before the assertion
    // runs) and run inside a thread with a deliberately small 1 MiB
    // stack: the call returning at all is part of the assertion, but the
    // boolean answer must also be exactly correct in both directions –
    // `var` present at the very bottom of the chain (true), and a
    // different variable that never occurs anywhere in it (false).
    const DEPTH: usize = 100_000;

    let (found_x, found_absent_y) = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let mut tm = TermManager::new();
            let int_sort = tm.sorts.int_sort;
            let bool_sort = tm.sorts.bool_sort;
            let x = tm.mk_var("x", int_sort);
            let y = tm.mk_var("y", int_sort);
            let zero = tm.mk_int(0);
            // `x > 0`, then wrapped in a chain of `not`s built via
            // `intern` directly (bypassing `mk_not`'s double-negation
            // simplification, which would otherwise collapse the chain
            // instead of building it), guaranteeing the chain actually
            // reaches the requested depth.
            let mut term = tm.mk_gt(x, zero);
            for _ in 0..DEPTH {
                term = tm.intern(TermKind::Not(term), bool_sort);
            }
            (contains_var(term, x, &tm), contains_var(term, y, &tm))
        })
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic");

    assert!(
        found_x,
        "x sits at the bottom of the chain and must be found"
    );
    assert!(
        !found_absent_y,
        "y never occurs anywhere in the chain and must not be reported as found"
    );
}
