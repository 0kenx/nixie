//! `tests`: tests for `walk`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth shared by the deep-recursion tests below.
///
/// The two are scaled together on purpose: what these tests actually pin
/// is the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive walk needs far more than that
/// per frame and still overflows, so the regression keeps every bit of
/// its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and`/`mk_or` flatten their arguments, so a chain
/// built with `acc = mk_or([acc, lit])` is quadratic, and 50_000 levels
/// cost tens of GB of live terms. Never raise `DEEP_DEPTH` without
/// raising `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 6_250;

/// Build `not(not(...(x)))` nested `depth` levels deep.
fn deep_not(manager: &mut TermManager, depth: usize) -> TermId {
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let mut current = x;
    for _ in 0..depth {
        current = manager.mk_not(current);
    }
    current
}

#[test]
fn any_node_finds_var_at_extreme_depth() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut manager = TermManager::new();
            // `mk_not` folds `not(not(p))` back to `p`, so build the
            // chain out of alternating `or` nodes instead.
            let x = manager.mk_var("x", manager.sorts.bool_sort);
            let mut current = x;
            for i in 0..DEEP_DEPTH {
                let lit = manager.mk_var(&format!("p{i}"), manager.sorts.bool_sort);
                current = manager.mk_or([current, lit]);
            }
            assert!(any_node(&manager, current, |id, kind| {
                matches!(kind, Some(TermKind::Var(_))) && id == x
            }));
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep any_node walk must return");
}

#[test]
fn any_node_is_linear_on_shared_dag() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    let mut current = manager.mk_add([x, one]);
    // 60 doublings => 2^60 tree paths, 60 distinct nodes.
    for _ in 0..60 {
        current = manager.mk_add([current, current]);
    }
    // Searching for something absent forces the *whole* DAG to be walked.
    assert!(!any_node(&manager, current, |_, kind| matches!(
        kind,
        Some(TermKind::StringLit(_))
    )));
}

#[test]
fn flatten_conjuncts_preserves_order_and_terminates_deep() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut manager = TermManager::new();
            let a = manager.mk_var("a", manager.sorts.bool_sort);
            let b = manager.mk_var("b", manager.sorts.bool_sort);
            let c = manager.mk_var("c", manager.sorts.bool_sort);
            let inner = manager.mk_and([b, c]);
            let outer = manager.mk_and([a, inner]);
            assert_eq!(flatten_conjuncts(&manager, outer), vec![a, b, c]);

            // Deep left-nested conjunction.
            let mut deep = manager.mk_var("l0", manager.sorts.bool_sort);
            for i in 1..DEEP_DEPTH {
                let lit = manager.mk_var(&format!("l{i}"), manager.sorts.bool_sort);
                deep = manager.mk_and([deep, lit]);
            }
            assert!(!flatten_conjuncts(&manager, deep).is_empty());
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep flatten must return");
}

#[test]
fn for_each_node_visits_deeply_nested_term() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut manager = TermManager::new();
            let x = manager.mk_var("x", manager.sorts.int_sort);
            let mut current = x;
            for i in 0..DEEP_DEPTH {
                let k = manager.mk_int(i);
                current = manager.mk_add([current, k]);
            }
            let mut count = 0usize;
            for_each_node(&manager, current, |_, _| count += 1);
            assert!(count > DEEP_DEPTH as usize);
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep for_each_node walk must return");
}

#[test]
fn deep_not_helper_builds_a_term() {
    let mut manager = TermManager::new();
    let t = deep_not(&mut manager, 3);
    assert!(manager.get(t).is_some());
}

#[test]
fn collect_vars_reports_first_occurrence_order() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let sum = manager.mk_add([x, y]);
    let eq = manager.mk_eq(sum, x);
    assert_eq!(collect_vars(&manager, eq), vec![x, y]);
}
