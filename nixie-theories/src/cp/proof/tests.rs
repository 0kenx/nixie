//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn generated_axioms_are_checked_against_typed_declarations() {
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let a = tm.mk_var("a", tm.sorts.bool_sort);
    let b = tm.mk_var("b", tm.sorts.bool_sort);
    let x = match cp.variable(vec![(0.into(), a), (1.into(), b)], &mut tm) {
        Ok(v) => v,
        Err(e) => panic!("{e}"),
    };
    let integer = tm.mk_var("x", tm.sorts.int_sort);
    assert!(cp.bind_integer(x, integer, &mut tm).is_ok());
    // Interleaved declarations and duplicate bindings are legitimate.
    assert!(cp.variable(vec![], &mut tm).is_ok());
    assert!(cp.bind_integer(x, integer, &mut tm).is_ok());
    let original = cp.statement();
    assert!(original.check_encoding(&mut tm).is_ok());
    for mutation in 0..5 {
        let mut bad = original.clone();
        match mutation {
            0 => {
                bad.assertions.push(tm.mk_false());
            }
            1 => {
                bad.assertions.remove(0);
            }
            2 => {
                bad.assertions[0] = tm.mk_and([a, b]);
            }
            3 => {
                bad.assertions[1] = tm.mk_not(bad.assertions[1]);
            }
            4 => {
                bad.bindings[0].1 = tm.mk_true();
            }
            _ => unreachable!(),
        }
        assert!(bad.check_encoding(&mut tm).is_err(), "mutation {mutation}");
    }
    let mut bad = original;
    let mut domain = (*bad.domains[0]).clone();
    domain.negations[0] = a;
    bad.domains[0] = Arc::new(domain);
    assert!(bad.check_encoding(&mut tm).is_err());
}
