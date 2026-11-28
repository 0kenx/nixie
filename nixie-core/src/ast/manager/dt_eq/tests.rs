//! `tests`: tests for `dt_eq`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::sort::{DataTypeConstructor, SortId};
use smallvec::smallvec;

fn list(m: &mut TermManager) -> SortId {
    let sort = m.sorts.mk_datatype_sort("L");
    let nil = DataTypeConstructor {
        name: m.intern_str("nil"),
        selectors: smallvec![],
    };
    let cons = DataTypeConstructor {
        name: m.intern_str("cons"),
        selectors: smallvec![
            (m.intern_str("hd"), m.sorts.int_sort),
            (m.intern_str("tl"), sort)
        ],
    };
    m.declare_datatype("L", vec![nil, cons]);
    sort
}

#[test]
fn constructor_equality_folds_deeply_but_raw_atoms_stay_atoms() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let zero = m.mk_int(0);
    let nil = m.mk_dt_constructor("nil", [], sort);
    let mut left = nil;
    let mut right = m.mk_dt_constructor("cons", [zero, nil], sort);
    for _ in 0..20_000 {
        left = m.mk_dt_constructor("cons", [zero, left], sort);
        right = m.mk_dt_constructor("cons", [zero, right], sort);
    }
    let raw = m.mk_eq_atom(left, right);
    assert!(matches!(
        m.get(raw).map(|n| &n.kind),
        Some(TermKind::Eq(..))
    ));
    assert_eq!(m.mk_eq(left, right), m.false_id);
    assert_eq!(m.mk_eq_atom(right, left), raw);
}

#[test]
fn alternating_constructors_and_ites_use_one_worklist() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let zero = m.mk_int(0);
    let nil = m.mk_dt_constructor("nil", [], sort);
    let (mut left, mut right) = (m.mk_var("x", sort), m.mk_var("y", sort));
    for i in 0..2_000 {
        let cond = m.mk_var(&format!("p{i}"), m.sorts.bool_sort);
        let a = m.mk_dt_constructor("cons", [zero, left], sort);
        let b = m.mk_dt_constructor("cons", [zero, right], sort);
        left = m.mk_ite(cond, a, nil);
        right = m.mk_ite(cond, b, nil);
    }
    let result = m.mk_eq(left, right);
    assert_ne!(result, m.true_id);
    assert_ne!(result, m.false_id);
    assert_eq!(result, m.mk_eq(right, left));
}

#[test]
fn raw_nested_negations_do_not_recurse() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let y = m.mk_var("y", bool_sort);
    let (mut left, mut right) = (x, y);
    for _ in 0..20_000 {
        left = m.intern_term(TermKind::Not(left), bool_sort);
        right = m.intern_term(TermKind::Not(right), bool_sort);
    }
    assert_eq!(m.mk_eq(left, right), m.mk_eq(x, y));
}

#[test]
fn accessor_pass_has_no_round_limit() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let zero = m.mk_int(0);
    let one = m.mk_int(1);
    let nil = m.mk_dt_constructor("nil", [], sort);
    let mut value = m.mk_dt_constructor("cons", [one, nil], sort);
    for _ in 0..1_000 {
        value = m.mk_dt_constructor("cons", [zero, value], sort);
    }
    let tail = m.intern_str("tl");
    let head = m.intern_str("hd");
    for _ in 0..1_000 {
        value = m.intern_term(
            TermKind::DtSelector {
                selector: tail,
                arg: value,
            },
            sort,
        );
    }
    let result = m.intern_term(
        TermKind::DtSelector {
            selector: head,
            arg: value,
        },
        m.sorts.int_sort,
    );
    assert_eq!(m.fold_constructor_accessors(result), one);
}
#[test]
fn accessor_pass_preserves_binders_and_patterns() {
    use crate::ast::term::MatchCase;
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let int = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", int);
    let name = m.intern_str("x");
    let nil = m.mk_dt_constructor("nil", [], sort);
    let cons = m.mk_dt_constructor("cons", [x, nil], sort);
    let hd = m.intern_str("hd");
    let raw = m.intern_term(
        TermKind::DtSelector {
            selector: hd,
            arg: cons,
        },
        int,
    );
    let body = m.mk_eq_atom(raw, x);
    for exists in [false, true] {
        let vars = smallvec![(name, int)];
        let patterns = smallvec![smallvec![raw]];
        let kind = if exists {
            TermKind::Exists {
                vars,
                body,
                patterns,
            }
        } else {
            TermKind::Forall {
                vars,
                body,
                patterns,
            }
        };
        let root = m.intern_term(kind, bool_sort);
        let folded = m.fold_constructor_accessors(root);
        match &m.get(folded).expect("folded binder").kind {
            TermKind::Forall {
                vars,
                body,
                patterns,
            }
            | TermKind::Exists {
                vars,
                body,
                patterns,
            } => {
                assert_eq!(vars.as_slice(), &[(name, int)]);
                assert_eq!(*body, m.true_id);
                assert_eq!(patterns[0].as_slice(), &[raw]);
            }
            other => panic!("lost binder: {other:?}"),
        }
    }
    let one = m.mk_int(1);
    let root = m.intern_term(
        TermKind::Let {
            bindings: smallvec![(name, one)],
            body: raw,
        },
        int,
    );
    let folded = m.fold_constructor_accessors(root);
    assert!(
        matches!(&m.get(folded).expect("folded let").kind, TermKind::Let { body, .. } if *body == x)
    );
    let root = m.intern_term(
        TermKind::Match {
            scrutinee: nil,
            cases: smallvec![MatchCase {
                constructor: None,
                bindings: smallvec![name],
                body: raw,
            }],
        },
        int,
    );
    let folded = m.fold_constructor_accessors(root);
    assert!(
        matches!(&m.get(folded).expect("folded match").kind, TermKind::Match { cases, .. } if cases[0].body == x && cases[0].bindings[0] == name)
    );
}
#[test]
fn shared_constructor_dags_do_not_expand_exponentially() {
    let mut m = TermManager::new();
    let sort = m.sorts.mk_datatype_sort("Tree");
    let branch = DataTypeConstructor {
        name: m.intern_str("branch"),
        selectors: smallvec![(m.intern_str("left"), sort), (m.intern_str("right"), sort)],
    };
    let leaf = DataTypeConstructor {
        name: m.intern_str("leaf"),
        selectors: smallvec![],
    };
    m.declare_datatype("Tree", vec![branch, leaf]);
    let x = m.mk_var("x", sort);
    let y = m.mk_var("y", sort);
    let (mut left, mut right) = (x, y);
    for _ in 0..1_000 {
        left = m.mk_dt_constructor("branch", [left, left], sort);
        right = m.mk_dt_constructor("branch", [right, right], sort);
    }
    assert_eq!(m.mk_eq(left, right), m.mk_eq(x, y));
}
