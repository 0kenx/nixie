//! `deep_walk_tests`: tests for `cooper`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_mentions_x_shared_dag_is_fast() {
    // Two-strand DAG, 55 levels: 2^55 nodes without a visited set.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let (mut a, mut b) = (x, y);
    for _ in 0..55 {
        let next_a = tm.mk_sub(a, b);
        let next_b = tm.mk_add([b, a]);
        a = next_a;
        b = next_b;
    }
    let x_spur = tm.intern_str("x");
    let z_spur = tm.intern_str("z");

    let elim = CooperEliminator::new();
    assert!(elim.mentions_x(a, x_spur, &tm));
    assert!(!elim.mentions_x(a, z_spur, &tm));
    assert_eq!(
        super::super::lra::find_var_sort(a, x_spur, &tm),
        Some(int_sort)
    );
}

fn int_var(tm: &mut TermManager, name: &str) -> TermId {
    let int_sort = tm.sorts.int_sort;
    tm.mk_var(name, int_sort)
}

/// `levels` alternating `And`/`Or` nestings around an `x` atom. Alternating
/// the connective defeats the n-ary flattening in `mk_and`/`mk_or`, so the
/// boolean skeleton really is `levels` deep.
fn deep_bool_formula(tm: &mut TermManager, levels: usize) -> TermId {
    let x = int_var(tm, "x");
    let y = int_var(tm, "y");
    let zero = tm.mk_int(0);
    let atom_x = tm.mk_lt(zero, x);
    let atom_y = tm.mk_lt(zero, y);
    let mut f = atom_x;
    for _ in 0..levels / 2 {
        f = tm.mk_and([f, atom_y]);
        f = tm.mk_or([f, atom_y]);
    }
    f
}

#[test]
fn test_eliminate_exists_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut tm = TermManager::new();
            let f = deep_bool_formula(&mut tm, 50_000);
            let mut elim = CooperEliminator::new();
            let outcome = elim.eliminate_exists("x".to_string(), f, &mut tm);
            let x_spur = tm.intern_str("x");
            let still_mentions = outcome
                .as_ref()
                .ok()
                .map(|&t| elim.mentions_x(t, x_spur, &tm))
                .unwrap_or(true);
            (outcome.is_ok(), still_mentions)
        })
        .expect("thread spawn should succeed");

    let (ok, still_mentions) = handle
        .join()
        .expect("cooper elimination must not overflow the stack");
    assert!(ok, "deep elimination failed");
    assert!(!still_mentions, "x survived the elimination");
}

#[test]
fn test_nested_xor_elimination_is_not_exponential() {
    // Each `Xor` level needs both polarities of both operands: the
    // recursive expansion doubled the work per level, so 30 levels meant
    // ~2³⁰ calls (and a 2³⁰-node intermediate tree).
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let zero = tm.mk_int(0);
    let mut f = tm.mk_lt(zero, x);
    let atom_y = tm.mk_lt(zero, y);
    for _ in 0..30 {
        f = tm.mk_xor(f, atom_y);
    }

    let start = nixie_time::Instant::now();
    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), f, &mut tm)
        .expect("elimination should succeed");
    let elapsed = start.elapsed();

    let x_spur = tm.intern_str("x");
    assert!(!elim.mentions_x(result, x_spur, &tm), "x still present");
    assert!(
        elapsed < nixie_time::Duration::from_secs(5),
        "nested-Xor elimination took {elapsed:?}: the sharing memo regressed"
    );
}

#[test]
fn test_xor_expansion_semantics() {
    // ∃x. (x > 0) xor (x ≥ 1): equivalent literals over the integers, so
    // the xor is false for every x and the elimination must be false.
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let gt0 = tm.mk_gt(x, zero);
    let ge1 = tm.mk_ge(x, one);
    let phi = tm.mk_xor(gt0, ge1);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert!(
        !super::tests::eval_ground(&tm, result),
        "xor of equivalent literals must eliminate to false"
    );

    // ∃x. (x > 0) xor (x > 5) holds (any x in 1..=5).
    let five = tm.mk_int(5);
    let gt5 = tm.mk_gt(x, five);
    let psi = tm.mk_xor(gt0, gt5);
    let result = elim
        .eliminate_exists("x".to_string(), psi, &mut tm)
        .expect("elimination should succeed");
    assert!(
        super::tests::eval_ground(&tm, result),
        "xor with a strictly weaker literal is satisfiable"
    );
}

#[test]
fn test_ite_expansion_semantics() {
    // ∃x. ite(x > 0, x > 5, x < -10) holds (x = 6 takes the then branch,
    // x = -11 the else branch).
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let zero = tm.mk_int(0);
    let five = tm.mk_int(5);
    let minus_ten = tm.mk_int(-10);
    let c = tm.mk_gt(x, zero);
    let t = tm.mk_gt(x, five);
    let e = tm.mk_lt(x, minus_ten);
    let phi = tm.mk_ite(c, t, e);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert!(
        super::tests::eval_ground(&tm, result),
        "both branches of the ite are satisfiable"
    );

    // ∃x. ite(x > 0, x < 0, x < 0 ∧ x > 0) is unsatisfiable in both
    // branches: `(c ∧ x<0) ∨ (¬c ∧ x<0 ∧ c)`.
    let neg = tm.mk_lt(x, zero);
    let contradiction = tm.mk_and([neg, c]);
    let psi = tm.mk_ite(c, neg, contradiction);
    let result = elim
        .eliminate_exists("x".to_string(), psi, &mut tm)
        .expect("elimination should succeed");
    assert!(
        !super::tests::eval_ground(&tm, result),
        "both branches are unsatisfiable"
    );
}

#[test]
fn test_cooper_walks_deep_nesting_do_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut tm = TermManager::new();
            let int_sort = tm.sorts.int_sort;
            let x = tm.mk_var("x", int_sort);
            let one = tm.mk_int(1);
            let mut term = x;
            for _ in 0..60_000 {
                term = tm.mk_add([term, one]);
            }
            let x_spur = tm.intern_str("x");

            let elim = CooperEliminator::new();
            let mentions = elim.mentions_x(term, x_spur, &tm);
            let linear = elim.to_linear(term, x_spur, &tm);
            (mentions, linear.map(|f| f.x_coeff))
        })
        .expect("thread spawn should succeed");

    let (mentions, x_coeff) = handle.join().expect("deep walks must not overflow");
    assert!(mentions);
    assert_eq!(x_coeff, Some(BigInt::one()));
}
