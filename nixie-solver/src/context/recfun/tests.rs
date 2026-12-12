//! `tests`: tests for `recfun`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn recursive_definitions_are_not_candidate_uninterpreted_tables() {
    let mut context = Context::new();
    context
        .execute_script("(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))")
        .expect("definition");
    let definition = context
        .declared_funs
        .iter()
        .find(|decl| decl.name == "f")
        .expect("registered definition");
    assert!(definition.interpreted());
    assert_eq!(context.recfun_model_lines().len(), 1);
}

/// `pop` must retract exactly the definitions made inside the scope, and
/// leave the outer ones (and the name index) intact.
#[test]
fn scope_stack_retracts_exactly_the_inner_definitions() {
    let mut state = RecFunState::default();
    let def = |name: &str| RecDef {
        name: name.to_string(),
        params: Vec::new(),
        formal_vars: Vec::new(),
        body: TermId::new(0),
        ret_sort: SortId::new(0),
    };
    state.defs.push(def("outer"));
    state.name_to_index.insert("outer".to_string(), 0);
    state.push_scope();
    state.defs.push(def("inner"));
    state.name_to_index.insert("inner".to_string(), 1);

    state.pop_scope();
    assert_eq!(state.defs.len(), 1);
    assert!(state.lookup("outer").is_some(), "outer definition survives");
    assert!(state.lookup("inner").is_none(), "inner definition is gone");
}

/// `reset-assertions` keeps top-level definitions and drops scoped ones.
#[test]
fn retract_to_base_keeps_only_top_level_definitions() {
    let mut state = RecFunState::default();
    let def = |name: &str| RecDef {
        name: name.to_string(),
        params: Vec::new(),
        formal_vars: Vec::new(),
        body: TermId::new(0),
        ret_sort: SortId::new(0),
    };
    state.defs.push(def("top"));
    state.name_to_index.insert("top".to_string(), 0);
    state.push_scope();
    state.defs.push(def("scoped"));
    state.name_to_index.insert("scoped".to_string(), 1);
    state.pending_pop = true;

    state.retract_to_base();
    assert_eq!(state.defs.len(), 1);
    assert!(state.lookup("top").is_some());
    assert!(state.lookup("scoped").is_none());
    assert!(
        !state.pending_pop,
        "the scratch scope must be forgotten, not left owing a pop"
    );
    assert!(state.scope_stack.is_empty());
}
