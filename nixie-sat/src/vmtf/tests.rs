//! `tests`: tests for `vmtf`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn bump_then_pick() {
    let mut q = VMTF::new(4); // tail = 3
    q.bump(Var::new(0), |_| false); // 0 → tail
    let d = q.next_decision(|_| false).expect("decision");
    assert_eq!(d, Var::new(0), "most-recently-bumped picked first");
}

#[test]
fn skip_assigned() {
    let mut q = VMTF::new(3);
    q.bump(Var::new(2), |_| false); // tail = 2
    // var 2 assigned → pick next most-recent unassigned.
    let d = q.next_decision(|v| v == Var::new(2)).expect("decision");
    assert_eq!(d, Var::new(1));
}

#[test]
fn enqueue_oldest_puts_vars_at_head_decided_last() {
    // kissat `adjust_scores_and_phases_of_fresh_variables`: fresh vars
    // land at the head (oldest end).  The tail remains the next
    // decision; the fresh vars are only reached after everything else.
    let mut q = VMTF::new(4); // list 0→1→2→3, tail = 3
    q.bump(Var::new(1), |_| false); // 1 → tail; order 0,2,3,1
    q.enqueue_oldest_and_restamp(&[Var::new(2)]); // 2 → head; order 2,0,3,1
    assert_eq!(
        q.next_decision(|_| false),
        Some(Var::new(1)),
        "tail still first"
    );
    assert_eq!(q.next_decision(|v| v == Var::new(1)), Some(Var::new(3)));
    assert_eq!(
        q.next_decision(|v| v.index() >= 3 || v == Var::new(1)),
        Some(Var::new(0))
    );
    assert_eq!(
        q.next_decision(|v| v != Var::new(2)),
        Some(Var::new(2)),
        "the fresh head var is decided last"
    );
}

#[test]
fn enqueue_oldest_restamps_in_list_order() {
    let mut q = VMTF::new(3);
    q.bump(Var::new(0), |_| false); // order 1,2,0
    q.enqueue_oldest_and_restamp(&[Var::new(1), Var::new(2)]);
    // Links: 2,1(head side… both moved),0 → order 2,1,0? 2 is the very
    // head (last linked), then 1, then 0 at the tail.
    let mut order = Vec::new();
    let mut idx = q.head;
    while idx != NULL {
        order.push(idx);
        idx = q.next[idx as usize];
    }
    assert_eq!(order, vec![2, 1, 0]);
    // btab is strictly increasing along the list (restamp invariant).
    assert!(q.btab[2] < q.btab[1] && q.btab[1] < q.btab[0]);
    assert_eq!(q.search, 0, "search points at the tail");
}
