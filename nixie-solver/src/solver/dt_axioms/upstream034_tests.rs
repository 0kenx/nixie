//! `upstream034_tests`: tests for `dt_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::Context;

const DECLS: &str = "(declare-datatype L ((nil) (cons (hd Int) (tl L))))
        (declare-const l L)";

#[test]
fn datatype_axioms_and_roots_reset_with_the_clause_database() {
    let mut context = Context::new();
    context
        .execute_script(&format!("{DECLS}(assert ((_ is cons) l))(check-sat)"))
        .expect("script");
    assert!(!context.solver().dt.axioms.dt_axiom_instances.is_empty());
    assert!(!context.solver().quant.ground_instance_roots.is_empty());
    // The budget flag must reset even if it is not reached on this tiny goal.
    context.solver_mut().dt.axioms.dt_axioms_incomplete = true;
    context.reset();
    assert!(context.solver().dt.axioms.dt_axiom_instances.is_empty());
    assert!(context.solver().quant.ground_instance_roots.is_empty());
    assert!(!context.solver().dt.axioms.dt_axioms_incomplete);
    let output = context
        .execute_script(&format!("{DECLS}(assert ((_ is cons) l))(check-sat)"))
        .expect("script");
    assert_eq!(output.last().map(String::as_str), Some("sat"));
    assert!(!context.solver().dt.axioms.dt_axiom_instances.is_empty());
}

#[test]
fn datatype_root_and_axiom_journals_rollback_together() {
    let mut context = Context::new();
    context
        .execute_script(&format!("{DECLS}(assert ((_ is cons) l))(check-sat)"))
        .expect("script");
    let roots = context.solver().quant.ground_instance_roots.clone();
    let axioms = context.solver().dt.axioms.dt_axiom_instances.clone();
    let sort = context.terms.sorts.mk_datatype_sort("L");
    let l = context.terms.mk_var("l", sort);
    let tail = context.terms.mk_dt_selector("tl", l, sort);
    let tester = context.terms.mk_dt_tester("cons", tail);
    for _ in 0..2 {
        context.push();
        context.assert(tester);
        assert_eq!(context.check_sat(), super::super::SolverResult::Sat);
        assert!(context.solver().quant.ground_instance_roots.len() > roots.len());
        context.pop();
        assert_eq!(context.solver().quant.ground_instance_roots, roots);
        assert_eq!(context.solver().dt.axioms.dt_axiom_instances, axioms);
    }
}

#[test]
fn datatype_declaration_guard_excludes_forward_references() {
    let mut manager = TermManager::new();
    assert!(!manager.sorts.has_datatypes());
    manager.sorts.mk_datatype_sort("Forward");
    assert!(!manager.sorts.has_datatypes());
}
