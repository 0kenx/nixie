//! `tests`: tests for `check_dt`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::Solver;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermManager};

/// The four fact sets [`Solver::collect_dt_constraints_v2`] fills in.
type DtFacts = (
    FxHashMap<TermId, Vec<String>>,
    FxHashMap<TermId, Vec<String>>,
    FxHashMap<TermId, Vec<String>>,
    Vec<(TermId, TermId)>,
);

/// Run the datatype collector over `assertions`.
fn collect(manager: &TermManager, assertions: Vec<TermId>) -> DtFacts {
    let mut solver = Solver::new();
    solver.assertions = assertions;
    let mut testers = FxHashMap::default();
    let mut negative = FxHashMap::default();
    let mut equalities = FxHashMap::default();
    let mut var_equalities = Vec::new();
    solver.collect_dt_constraints_v2(
        manager,
        &mut testers,
        &mut negative,
        &mut equalities,
        &mut var_equalities,
    );
    (testers, negative, equalities, var_equalities)
}

/// A conjunction hands every conjunct to the collector at positive
/// polarity; a `Not` flips the polarity, so the tester underneath becomes a
/// *negative* fact.
#[test]
fn conjuncts_are_collected_and_negation_flips_the_side() {
    let mut manager = TermManager::new();
    let list = manager.sorts.mk_datatype_sort("List");
    let x = manager.mk_var("x", list);
    let is_cons = manager.mk_dt_tester("cons", x);
    let is_nil = manager.mk_dt_tester("nil", x);
    let not_nil = manager.mk_not(is_nil);
    let assertion = manager.mk_and([is_cons, not_nil]);

    let (testers, negative, _, _) = collect(&manager, vec![assertion]);
    assert_eq!(testers.get(&x), Some(&vec!["cons".to_string()]));
    assert_eq!(negative.get(&x), Some(&vec!["nil".to_string()]));
}
