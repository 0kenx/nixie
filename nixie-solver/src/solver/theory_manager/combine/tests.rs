//! `tests`: the row-propagation cache of the parent module (`reason_to_var`),
//! kept in a file of its own (engineering page §2.3).

use super::super::super::types::{ArithConstraintType, ParsedArithConstraint};
use super::super::s8_iterative_tests::Scratch;
use super::*;
use nixie_core::ast::TermManager;

fn parsed(reason: TermId) -> ParsedArithConstraint {
    ParsedArithConstraint {
        terms: SmallVec::new(),
        constant: Rational64::from_integer(0),
        constraint_type: ArithConstraintType::Gt,
        reason_term: reason,
        eq_placeholder: false,
    }
}

/// Two managers on one thread, parsed-atom tables of the same length and
/// different atoms: each cache maps its own reason terms to its own
/// variables. A cache keyed by the table's length on the thread would hand
/// the second manager the first's map – a propagation built for another
/// atom, with an explanation valid for that one.
#[test]
fn test_reason_to_var_is_the_solvers_own_not_the_threads() {
    let mut tm = TermManager::new();
    let zero = tm.mk_int(0);
    let mut a = Scratch::default();
    let mut b = Scratch::default();
    a.var_to_parsed_arith
        .insert(Var::new(1), parsed(TermId::new(11)));
    b.var_to_parsed_arith
        .insert(Var::new(7), parsed(TermId::new(70)));
    assert_eq!(a.var_to_parsed_arith.len(), b.var_to_parsed_arith.len());
    let ma = a.manager(&tm, zero);
    let mb = b.manager(&tm, zero);
    let a_map = ma.reason_to_var();
    assert_eq!(a_map.1.get(&TermId::new(11)), Some(&Var::new(1)));
    assert_eq!(a_map.1.get(&TermId::new(70)), None);
    let b_map = mb.reason_to_var();
    assert_eq!(
        b_map.1.get(&TermId::new(11)),
        None,
        "the first solver's atom is not in the second's cache"
    );
    assert_eq!(b_map.1.get(&TermId::new(70)), Some(&Var::new(7)));
}

/// Pop, then re-assert to the same length: the table's content changed while
/// its length did not, and the retraction's dirty mark makes the cache rebuild,
/// so the row arm reads the new atoms.
#[test]
fn test_reason_to_var_is_rebuilt_after_a_retraction_to_the_same_length() {
    let mut tm = TermManager::new();
    let zero = tm.mk_int(0);
    let mut s = Scratch::default();
    s.var_to_parsed_arith
        .insert(Var::new(1), parsed(TermId::new(11)));
    let built = s.manager(&tm, zero).reason_to_var();
    assert_eq!(built.1.get(&TermId::new(11)), Some(&Var::new(1)));
    drop(built);
    // What `scope.rs` does on `pop` and on `reset`: retract, then mark.
    s.var_to_parsed_arith.remove(&Var::new(1));
    s.aprop_reason_to_var.borrow_mut().0 = usize::MAX;
    s.var_to_parsed_arith
        .insert(Var::new(2), parsed(TermId::new(22)));
    assert_eq!(
        s.var_to_parsed_arith.len(),
        1,
        "the same length as before the pop"
    );
    let map = s.manager(&tm, zero).reason_to_var();
    assert_eq!(
        map.1.get(&TermId::new(11)),
        None,
        "the retracted atom is gone"
    );
    assert_eq!(map.1.get(&TermId::new(22)), Some(&Var::new(2)));
}
