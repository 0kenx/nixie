//! `component_value_tests`: tests for `set_model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn tuple_mint_excludes_newly_pinned_components_even_with_stale_cached_tuple() {
    let mut manager = TermManager::new();
    let k = manager.mk_var("k", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let four = manager.mk_int(4);
    let tuple = manager.mk_tuple(&[k]);
    let old = manager.mk_tuple(&[zero]);
    let mut model = Model::new();
    model.set(tuple, old);
    model.set(k, four);
    let used = tuple_component_values(&[tuple], &model, &manager);
    assert!(used.contains(&zero));
    assert!(used.contains(&four));
}
