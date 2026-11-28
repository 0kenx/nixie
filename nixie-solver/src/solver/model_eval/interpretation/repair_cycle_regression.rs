//! `repair_cycle_regression`: tests for `interpretation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn cyclic_selector_candidate_declines_without_unbounded_work() {
    let solver = Solver::new();
    let mut tm = TermManager::new();
    let sort = tm.sorts.mk_datatype_sort("T");
    let record = tm.mk_var("record", sort);
    let selector = tm.mk_dt_selector("field", record, tm.sorts.int_sort);
    let mut model = Model::new();
    model.set(selector, selector);
    assert!(
        solver
            .eval_datatype_repair(selector, &model, &tm)
            .value_owned()
            .is_none()
    );
}
