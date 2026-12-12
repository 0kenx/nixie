//! `upstream034_array_witness_discovery`: tests for `dt_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermKind;

#[test]
fn datatype_scan_includes_only_the_current_array_lemma_journal() {
    let mut tm = TermManager::new();
    let commands = nixie_core::smtlib::parse_script(
        "(declare-datatype E ((ea) (eb)))
             (declare-const a (Array Int E)) (declare-const b (Array Int E))
             (declare-const k Int) (assert (= (select a k) (select b k)))",
        &mut tm,
    )
    .expect("script");
    let lemma = commands
        .into_iter()
        .find_map(|command| match command {
            nixie_core::smtlib::Command::Assert(term) => Some(term),
            _ => None,
        })
        .expect("lemma");
    let TermKind::Eq(left, right) = tm.get(lemma).expect("equality").kind else {
        panic!("equality");
    };
    let mut solver = Solver::new();
    assert!(solver.datatype_scan(&tm).is_none());
    solver.arrays.axioms.array_axiom_instances.insert(lemma);
    let scan = solver
        .datatype_scan(&tm)
        .expect("generated reads discovered");
    assert!(
        scan.members
            .iter()
            .any(|(_, terms)| terms.contains(&left) && terms.contains(&right))
    );
    solver.arrays.axioms.array_axiom_instances.remove(&lemma);
    assert!(solver.datatype_scan(&tm).is_none());
}
