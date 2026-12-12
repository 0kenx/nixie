//! `component_value_tests`: unit tests for `set::model`, kept in a file of
//! their own so the production module holds no test code (issue #64).

use super::*;

#[derive(Default)]
struct TestModel {
    assignments: FxHashMap<TermId, TermId>,
    defaulted: FxHashSet<TermId>,
}

impl ModelSink for TestModel {
    fn get(&self, term: TermId) -> Option<TermId> {
        self.assignments.get(&term).copied()
    }
    fn set(&mut self, term: TermId, value: TermId) {
        self.assignments.insert(term, value);
        self.defaulted.remove(&term);
    }
    fn set_default(&mut self, term: TermId, value: TermId) {
        self.assignments.insert(term, value);
        self.defaulted.insert(term);
    }
    fn remove(&mut self, term: TermId) {
        self.assignments.remove(&term);
        self.defaulted.remove(&term);
    }
    fn is_defaulted(&self, term: TermId) -> bool {
        self.defaulted.contains(&term)
    }
    fn assignments(&self) -> &FxHashMap<TermId, TermId> {
        &self.assignments
    }
}

#[test]
fn tuple_mint_excludes_newly_pinned_components_even_with_stale_cached_tuple() {
    let mut manager = TermManager::new();
    let k = manager.mk_var("k", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let four = manager.mk_int(4);
    let tuple = manager.mk_tuple(&[k]);
    let old = manager.mk_tuple(&[zero]);
    let mut model = TestModel::default();
    model.set(tuple, old);
    model.set(k, four);
    let used = tuple_component_values(&[tuple], &model, &manager);
    assert!(used.contains(&zero));
    assert!(used.contains(&four));
}
