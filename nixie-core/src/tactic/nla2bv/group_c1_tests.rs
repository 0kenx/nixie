//! `group_c1_tests`: tests for `nla2bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

/// Regression: `collect_int_vars` used to end in `_ => {}`, so a variable
/// occurring only under an unlisted kind (here an uninterpreted
/// application) was never reported. `check_all_bounded` then answered
/// `true` for a goal containing a genuinely unbounded variable, and the
/// tactic bit-blasted it at the default width -- silently wrapping it
/// modulo 2^w.
#[test]
fn unbounded_variable_under_an_application_is_still_seen() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let seven = manager.mk_int(7);

    // 0 <= x <= 7 (bounded), plus P(y) with y unbounded and reachable
    // only through the application.
    let lo = manager.mk_ge(x, zero);
    let hi = manager.mk_le(x, seven);
    let p_y = manager.mk_apply("P", [y], bool_sort);
    let goal = Goal::new(vec![lo, hi, p_y]);

    let mut tactic = Nla2BvTactic::new(&mut manager);
    let result = tactic
        .apply_mut(&goal)
        .expect("test operation should succeed");
    assert!(
        matches!(result, TacticResult::NotApplicable),
        "an unbounded variable reachable only through Apply must block \
             the conversion, got {result:?}"
    );
}

/// Regression: bounds used to be harvested from `Or` branches as if they
/// held unconditionally. `(or (<= x 3) (>= y 100))` asserts neither
/// disjunct, so recording `x <= 3` and encoding `x` in two bits discards
/// every model in which the second disjunct is the one that holds.
#[test]
fn bounds_are_not_harvested_from_disjuncts() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let three = manager.mk_int(3);
    let hundred = manager.mk_int(100);
    let a = manager.mk_le(x, three);
    let b = manager.mk_ge(y, hundred);
    let disj = manager.mk_or([a, b]);

    let mut tactic = Nla2BvTactic::new(&mut manager);
    tactic.extract_bounds(&[disj]);

    let x_name = tactic.manager.intern_str("x");
    assert!(
        tactic
            .var_bounds
            .get(&x_name)
            .is_none_or(|b| !b.is_bounded()),
        "a disjunct must not contribute an unconditional bound"
    );
}

/// `extract_bounds_from_term`, `collect_int_vars` and
/// `get_expression_width` all walk with explicit heap stacks now, and
/// `convert_term` reports an honest `NotApplicable` past its documented
/// depth budget. None of them may abort the process.
#[test]
fn nla2bv_survives_a_deep_goal_on_a_tiny_stack() {
    const DEPTH: usize = 60_000;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let zero = manager.mk_int(0);
            let seven = manager.mk_int(7);
            let lo = manager.mk_ge(x, zero);
            let hi = manager.mk_le(x, seven);

            // A deep conjunction chain over the two real bounds.
            let mut conj = manager.mk_and([lo, hi]);
            for _ in 0..DEPTH {
                let t = manager.mk_true();
                conj = manager.mk_and([conj, t]);
            }

            let mut vars = Vec::new();
            let mut tactic = Nla2BvTactic::new(&mut manager);
            tactic.extract_bounds(&[conj]);
            tactic.collect_int_vars(conj, &mut vars);
            let width = tactic.get_expression_width(conj);
            (vars.len(), width > 0)
        })
        .expect("test thread must spawn");

    let (var_count, width_ok) = handle.join().expect("deep walk must return");
    assert_eq!(var_count, 1, "x must still be reported");
    assert!(width_ok);
}

/// The negative-literal encoding now goes through the canonical
/// `bv_wrap_unsigned` helper instead of a hand-rolled modulus. Pin the
/// two's-complement value so the two can never drift.
#[test]
fn negative_constants_use_the_canonical_bv_wrap() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let neg_five = manager.mk_int(-5);
    let zero = manager.mk_int(0);
    let seven = manager.mk_int(7);
    let lo = manager.mk_ge(x, zero);
    let hi = manager.mk_le(x, seven);
    let eq = manager.mk_eq(x, neg_five);
    let goal = Goal::new(vec![lo, hi, eq]);

    let mut tactic = Nla2BvTactic::new(&mut manager);
    let result = tactic
        .apply_mut(&goal)
        .expect("test operation should succeed");
    let TacticResult::SubGoals(goals) = result else {
        panic!("expected a converted sub-goal, got {result:?}");
    };

    // The encoded literal must be `bv_wrap_unsigned(-5, w)` for whatever
    // width the converter chose.
    let converted = goals[0].assertions[2];
    let TermKind::Eq(_, rhs) = manager
        .get(converted)
        .map(|t| t.kind.clone())
        .expect("converted equality")
    else {
        panic!("expected an equality");
    };
    let Some(TermKind::BitVecConst { value, width }) = manager.get(rhs).map(|t| t.kind.clone())
    else {
        panic!("expected a bitvector literal on the right-hand side");
    };
    assert_eq!(
        value,
        crate::ast::bv_wrap_unsigned(&BigInt::from(-5), width)
    );
}
