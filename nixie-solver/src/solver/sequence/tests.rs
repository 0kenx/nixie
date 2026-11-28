//! `tests`: tests for `sequence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn validation_shares_a_sequence_dag_across_roots() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.seq(tm.sorts.int_sort);
    let q = tm.mk_var("q", sort);
    let elements: Vec<_> = (0..128).map(|i| tm.mk_int(i)).collect();
    let concrete = value(&mut tm, sort, &elements).expect("value");
    let roots: Vec<_> = elements
        .iter()
        .map(|&i| {
            let read = tm.mk_sequence(SeqOp::Nth, &[q, i]).expect("nth");
            tm.mk_eq(read, i)
        })
        .collect();
    let mut model = Model::new();
    model.set(q, concrete);
    let truth = tm.mk_true();
    let mut evaluator = Evaluator::new(&model, &mut tm);
    for &root in &roots {
        assert_eq!(evaluator.eval(root), Some(truth));
    }
    // Each constant, unit, read and equality is visited once, together
    // with the shared variable and concat. Per-root evaluation was O(n²).
    assert_eq!(evaluator.expanded, 4 * elements.len() + 2);
    let expanded = evaluator.expanded;
    for &root in &roots {
        assert_eq!(evaluator.eval(root), Some(truth));
    }
    assert_eq!(evaluator.expanded, expanded);
}

#[test]
fn evaluator_caches_do_not_survive_model_changes_or_failed_walks() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.seq(tm.sorts.int_sort);
    let q = tm.mk_var("q", sort);
    let r = tm.mk_var("r", sort);
    let empty = value(&mut tm, sort, &[]).expect("empty");
    let one = tm.mk_int(1);
    let unit = value(&mut tm, sort, &[one]).expect("unit");
    let len = tm.mk_sequence(SeqOp::Len, &[q]).expect("len");
    let zero = tm.mk_int(0);
    let mut model = Model::new();
    model.set(q, r);
    model.set(r, q);
    {
        let mut evaluator = Evaluator::new(&model, &mut tm);
        assert_eq!(evaluator.eval(len), None, "cyclic model is refused");
        assert_eq!(evaluator.eval(one), Some(one), "failed walk is isolated");
    }
    model.set(q, empty);
    assert_eq!(evaluate(&model, len, &mut tm), Some(zero));
    model.set(q, unit);
    // Also ensure a model assignment cannot poison cached native results.
    model.set(len, zero);
    assert_eq!(evaluate(&model, len, &mut tm), Some(one));
}

#[test]
fn interpreter_ignores_fabricated_sequence_operator_assignments() {
    let mut tm = TermManager::new();
    let one = tm.mk_int(1);
    let unit = tm.mk_sequence(SeqOp::Unit, &[one]).expect("unit");
    let len = tm.mk_sequence(SeqOp::Len, &[unit]).expect("length");
    let zero = tm.mk_int(0);
    let mut model = Model::new();
    model.set(len, zero);
    assert_eq!(evaluate(&model, len, &mut tm), Some(one));
    let eq = tm.mk_eq(len, zero);
    assert_eq!(evaluate(&model, eq, &mut tm), Some(tm.mk_false()));
}
#[test]
fn reduction_never_uses_bounds_from_a_disjunction() {
    let mut tm = TermManager::new();
    let s = tm.sorts.seq(tm.sorts.int_sort);
    let q = tm.mk_var("q", s);
    let len = tm.mk_sequence(SeqOp::Len, &[q]).expect("length");
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let a = tm.mk_eq(len, zero);
    let b = tm.mk_eq(len, one);
    let root = tm.mk_or([a, b]);
    let mut reduction = Reduction::new(&[root], &tm);
    assert!(reduction.lengths.is_empty());
    assert!(reduction.lower(root, &mut tm).is_none());
}
