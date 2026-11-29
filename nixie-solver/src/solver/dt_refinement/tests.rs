use super::*;
use crate::Context;

fn list_manager() -> (TermManager, nixie_core::sort::SortId) {
    let mut context = Context::new();
    context
        .execute_script("(declare-datatype L ((nil) (cons (hd Int) (tl L))))")
        .expect("declaration");
    let sort = context.terms.sorts.mk_datatype_sort("L");
    (context.terms, sort)
}

#[test]
fn constructor_refinement_has_explicit_guards_even_for_unexplained_merges() {
    let (mut m, sort) = list_manager();
    let nil = m.mk_dt_constructor("nil", [], sort);
    let one = m.mk_int(1);
    let cons = m.mk_dt_constructor("cons", [one, nil], sort);
    let mut solver = Solver::new();
    let a = solver.euf.intern(nil);
    let b = solver.euf.intern(cons);
    // Deliberately not a SAT atom or registered explanation. The theorem must
    // still be conditional; this merge cannot justify an unconditional false.
    solver.euf.merge(a, b, one).expect("merge");
    let lemmas = solver
        .constructor_class_lemmas(&mut m)
        .expect("valid constructors");
    assert_eq!(lemmas.len(), 1);
    let TermKind::Not(eq) = m.get(lemmas[0]).expect("lemma").kind else {
        panic!("guard missing")
    };
    assert!(matches!(
        m.get(eq).expect("equality").kind,
        TermKind::Eq(_, _)
    ));
    assert_ne!(lemmas[0], m.false_id);
    assert_eq!(m.mk_eq(nil, cons), m.false_id);
}

#[test]
fn constructor_validation_does_not_treat_bad_arity_as_distinctness() {
    let (mut m, sort) = list_manager();
    let nil = m.mk_dt_constructor("nil", [], sort);
    let invalid = m.mk_dt_constructor("cons", [nil], sort);
    let mut solver = Solver::new();
    let a = solver.euf.intern(nil);
    let b = solver.euf.intern(invalid);
    solver.euf.merge(a, b, m.true_id).expect("merge");
    assert!(solver.constructor_class_lemmas(&mut m).is_none());
}

#[test]
fn datatype_refinement_accepts_fields_decided_by_their_owning_theory() {
    let (mut m, sort) = list_manager();
    let one = m.mk_int(1);
    let x = m.mk_var("x", m.sorts.int_sort);
    let nil = m.mk_dt_constructor("nil", [], sort);
    let left = m.mk_dt_constructor("cons", [one, nil], sort);
    let right = m.mk_dt_constructor("cons", [x, nil], sort);
    let field_eq = m.mk_eq(x, one);
    let mut solver = Solver::new();
    let a = solver.euf.intern(left);
    let b = solver.euf.intern(right);
    solver.euf.merge(a, b, m.true_id).expect("merge");
    assert_eq!(
        solver
            .constructor_class_lemmas(&mut m)
            .expect("lemmas")
            .len(),
        1
    );
    let literal = solver.encode(field_eq, &mut m);
    solver.sat.add_clause([literal]);
    assert_eq!(solver.sat.solve(), nixie_sat::SolverResult::Sat);
    assert!(!solver.euf_merged(x, one));
    assert!(
        solver
            .constructor_class_lemmas(&mut m)
            .expect("satisfied injection")
            .is_empty()
    );
    solver
        .atoms
        .encoded_terms
        .insert(field_eq, (literal, super::super::types::Polarity::Negative));
    assert!(!solver.datatype_conclusion_holds(field_eq, &m));
}

#[test]
fn boolean_theory_nodes_are_typed_terms_readable_by_refinement() {
    let mut context = Context::new();
    let result = context
        .execute_script(
            "(declare-datatype E ((ea)(eb)))
        (declare-fun p (Int) Bool)(assert (p 0))(check-sat)",
        )
        .expect("script");
    assert_eq!(result, ["sat"]);
    let euf = &context.solver().euf;
    assert!(euf.term_to_node(context.terms.true_id).is_some());
    assert!(euf.term_to_node(context.terms.false_id).is_some());
    for node in euf.all_node_indices() {
        let term = euf.node_term(node).expect("node");
        assert!(context.terms.get(term).is_some(), "untyped node {term:?}");
    }
}
