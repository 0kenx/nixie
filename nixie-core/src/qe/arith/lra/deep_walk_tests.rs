//! `deep_walk_tests`: tests for `lra`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_mentions_var_shared_dag_is_fast() {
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

    assert!(mentions_var(a, x_spur, &tm));
    assert!(!mentions_var(a, z_spur, &tm));
    assert_eq!(find_var_sort(a, x_spur, &tm), Some(int_sort));
    assert_eq!(find_var_sort(a, z_spur, &tm), None);
}

/// A real variable plus the atoms used by the structural tests.
fn deep_setup(tm: &mut TermManager) -> (TermId, TermId, TermId) {
    let real_sort = tm.sorts.real_sort;
    let x = tm.mk_var("x", real_sort);
    let y = tm.mk_var("y", real_sort);
    let zero = tm.mk_real(Rational64::new(0, 1));
    let atom_x = tm.mk_lt(x, zero);
    let atom_y = tm.mk_lt(y, zero);
    (atom_x, atom_y, zero)
}

/// `levels` alternating `And`/`Or` nestings around an `x` atom. Alternating
/// the connective defeats the n-ary flattening in `mk_and`/`mk_or`, so the
/// boolean skeleton really is `levels` deep.
fn deep_bool_formula(tm: &mut TermManager, levels: usize) -> TermId {
    let (atom_x, atom_y, _) = deep_setup(tm);
    let mut f = atom_x;
    for _ in 0..levels / 2 {
        f = tm.mk_and([f, atom_y]);
        f = tm.mk_or([f, atom_y]);
    }
    f
}

#[test]
fn test_collect_x_atoms_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut tm = TermManager::new();
            let f = deep_bool_formula(&mut tm, 50_000);
            let x_spur = tm.intern_str("x");
            let mut atoms = Vec::new();
            let outcome = collect_x_atoms(f, x_spur, &tm, &mut atoms);
            (outcome, atoms.len())
        })
        .expect("thread spawn should succeed");

    let (outcome, n) = handle.join().expect("collect_x_atoms must not overflow");
    assert!(outcome.is_ok(), "collect_x_atoms failed: {outcome:?}");
    assert_eq!(n, 1, "the single shared x atom is collected exactly once");
}

#[test]
fn test_inf_rewrite_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut tm = TermManager::new();
            let f = deep_bool_formula(&mut tm, 50_000);
            let x_spur = tm.intern_str("x");
            let neg = inf_rewrite(f, x_spur, false, &mut tm);
            let pos = inf_rewrite(f, x_spur, true, &mut tm);
            let still_mentions = neg
                .as_ref()
                .ok()
                .map(|&t| mentions_var(t, x_spur, &tm))
                .unwrap_or(true);
            (neg.is_ok(), pos.is_ok(), still_mentions)
        })
        .expect("thread spawn should succeed");

    let (neg_ok, pos_ok, still_mentions) = handle.join().expect("inf_rewrite must not overflow");
    assert!(neg_ok && pos_ok);
    assert!(!still_mentions, "x survived the ±∞ rewrite");
}

#[test]
fn test_eps_rewrite_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut tm = TermManager::new();
            let f = deep_bool_formula(&mut tm, 50_000);
            let s = tm.mk_real(Rational64::new(0, 1));
            let x_spur = tm.intern_str("x");
            let out = eps_rewrite(f, x_spur, s, &mut tm);
            let still_mentions = out
                .as_ref()
                .ok()
                .map(|&t| mentions_var(t, x_spur, &tm))
                .unwrap_or(true);
            (out.is_ok(), still_mentions)
        })
        .expect("thread spawn should succeed");

    let (ok, still_mentions) = handle.join().expect("eps_rewrite must not overflow");
    assert!(ok);
    assert!(!still_mentions, "x survived the ε rewrite");
}

#[test]
fn test_nested_xor_walks_are_linear() {
    // 30 nested `Xor`s: each level is reachable under two parents in the
    // rewrite, so an unmemoised walk would visit 2³⁰ nodes.
    let mut tm = TermManager::new();
    let (atom_x, atom_y, s) = deep_setup(&mut tm);
    let mut f = atom_x;
    for _ in 0..30 {
        f = tm.mk_xor(f, atom_y);
    }
    let x_spur = tm.intern_str("x");

    let start = nixie_time::Instant::now();
    let mut atoms = Vec::new();
    collect_x_atoms(f, x_spur, &tm, &mut atoms).expect("collect must succeed");
    let neg_inf = inf_rewrite(f, x_spur, false, &mut tm).expect("inf rewrite must succeed");
    let eps = eps_rewrite(f, x_spur, s, &mut tm).expect("eps rewrite must succeed");
    let elapsed = start.elapsed();

    assert_eq!(atoms.len(), 1);
    assert!(!mentions_var(neg_inf, x_spur, &tm));
    assert!(!mentions_var(eps, x_spur, &tm));
    assert!(
        elapsed < nixie_time::Duration::from_secs(5),
        "nested-Xor walk took {elapsed:?}: the sharing memo regressed"
    );
}

#[test]
fn test_inf_rewrite_atom_limits_are_exact() {
    let mut tm = TermManager::new();
    let real_sort = tm.sorts.real_sort;
    let x = tm.mk_var("x", real_sort);
    let five = tm.mk_real(Rational64::new(5, 1));
    let lt = tm.mk_lt(x, five);
    let gt = tm.mk_gt(x, five);
    let x_spur = tm.intern_str("x");
    let (t, f) = (tm.mk_true(), tm.mk_false());

    assert_eq!(inf_rewrite(lt, x_spur, false, &mut tm), Ok(t));
    assert_eq!(inf_rewrite(lt, x_spur, true, &mut tm), Ok(f));
    assert_eq!(inf_rewrite(gt, x_spur, false, &mut tm), Ok(f));
    assert_eq!(inf_rewrite(gt, x_spur, true, &mut tm), Ok(t));
}

#[test]
fn test_rewrites_leave_x_free_subformulae_untouched() {
    let mut tm = TermManager::new();
    let real_sort = tm.sorts.real_sort;
    let y = tm.mk_var("y", real_sort);
    let zero = tm.mk_real(Rational64::new(0, 1));
    let atom_y = tm.mk_lt(y, zero);
    let x_spur = tm.intern_str("x");

    assert_eq!(inf_rewrite(atom_y, x_spur, true, &mut tm), Ok(atom_y));
    assert_eq!(eps_rewrite(atom_y, x_spur, zero, &mut tm), Ok(atom_y));
}

#[test]
fn test_eps_rewrite_equality_cannot_hold_on_an_interval() {
    let mut tm = TermManager::new();
    let real_sort = tm.sorts.real_sort;
    let x = tm.mk_var("x", real_sort);
    let three = tm.mk_real(Rational64::new(3, 1));
    let eq = tm.mk_eq(x, three);
    let ne = tm.mk_not(eq);
    let x_spur = tm.intern_str("x");
    let (t, f) = (tm.mk_true(), tm.mk_false());

    assert_eq!(eps_rewrite(eq, x_spur, three, &mut tm), Ok(f));
    // ¬(x = 3) rewrites through `Not` of the same atom.
    assert_eq!(eps_rewrite(ne, x_spur, three, &mut tm), Ok(t));
}

#[test]
fn test_lra_walks_deep_nesting_do_not_overflow() {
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

            let mentions = mentions_var(term, x_spur, &tm);
            let linear = to_linear(term, x_spur, &tm);
            (mentions, linear.map(|f| f.x_coeff))
        })
        .expect("thread spawn should succeed");

    let (mentions, x_coeff) = handle.join().expect("deep walks must not overflow");
    assert!(mentions);
    // `x + 1 + 1 + ...` keeps a unit coefficient on `x`.
    assert_eq!(x_coeff, Some(BigRational::one()));
}
