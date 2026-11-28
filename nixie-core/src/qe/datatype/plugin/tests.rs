//! `tests`: tests for `plugin`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermKind;
use crate::sort::SortKind;

/// Evaluate a *ground* datatype formula built from constructors,
/// equalities, testers, and Boolean connectives.
fn ctor_name(term: TermId, tm: &TermManager) -> Option<String> {
    match &tm.get(term)?.kind {
        TermKind::DtConstructor { constructor, args } if args.is_empty() => {
            Some(tm.resolve_str(*constructor).to_string())
        }
        _ => None,
    }
}

fn eval_dt(term: TermId, tm: &TermManager) -> Option<bool> {
    match &tm.get(term)?.kind {
        TermKind::True => Some(true),
        TermKind::False => Some(false),
        TermKind::And(args) => {
            let args: Vec<TermId> = args.iter().copied().collect();
            let mut acc = true;
            for a in args {
                acc &= eval_dt(a, tm)?;
            }
            Some(acc)
        }
        TermKind::Or(args) => {
            let args: Vec<TermId> = args.iter().copied().collect();
            let mut acc = false;
            for a in args {
                acc |= eval_dt(a, tm)?;
            }
            Some(acc)
        }
        TermKind::Not(a) => Some(!eval_dt(*a, tm)?),
        TermKind::Eq(a, b) => Some(ctor_name(*a, tm)? == ctor_name(*b, tm)?),
        TermKind::DtTester { constructor, arg } => {
            Some(ctor_name(*arg, tm)? == tm.resolve_str(*constructor))
        }
        _ => None,
    }
}

fn color_datatype() -> Datatype {
    Datatype {
        name: "Color".to_string(),
        constructors: vec![
            Constructor {
                id: 0,
                name: "Red".to_string(),
                arg_sorts: vec![],
            },
            Constructor {
                id: 1,
                name: "Green".to_string(),
                arg_sorts: vec![],
            },
            Constructor {
                id: 2,
                name: "Blue".to_string(),
                arg_sorts: vec![],
            },
        ],
    }
}

#[test]
fn test_plugin_creation() {
    let plugin = DatatypeQePlugin::default_config();
    assert_eq!(plugin.stats().quantifiers_eliminated, 0);
}

#[test]
fn test_register_datatype() {
    let mut plugin = DatatypeQePlugin::default_config();
    plugin.register_datatype(color_datatype());
    assert!(plugin.datatypes.contains_key("Color"));
}

#[test]
fn test_fresh_name() {
    let mut plugin = DatatypeQePlugin::default_config();
    let v1 = plugin.fresh_name();
    let v2 = plugin.fresh_name();
    assert_eq!(v1, crate::reserved::reserved_name("dtqe", "0"));
    assert_eq!(v2, crate::reserved::reserved_name("dtqe", "1"));
    assert_eq!(plugin.stats().fresh_vars, 2);
}

#[test]
fn test_enum_eliminate_true_case() {
    // ∃ x:Color. (x = Red)  ≡  true.
    let mut tm = TermManager::new();
    let color = tm.sorts.mk_datatype_sort("Color");
    let x = tm.mk_var("x", color);
    let red = tm.mk_dt_constructor("Red", core::iter::empty(), color);
    let phi = tm.mk_eq(x, red);

    let mut plugin = DatatypeQePlugin::default_config();
    plugin.register_datatype(color_datatype());

    let result = plugin
        .eliminate(x, "Color", phi, &mut tm)
        .expect("elimination should succeed");

    // The quantified variable must be gone.
    assert!(!tm.free_vars(result).contains(&x));
    // Ground result evaluates to the semantic value of ∃x. (x=Red) = true.
    assert_eq!(eval_dt(result, &tm), Some(true));
}

#[test]
fn test_enum_eliminate_false_case() {
    // ∃ x:Color. (x = Red ∧ x = Green)  ≡  false.
    let mut tm = TermManager::new();
    let color = tm.sorts.mk_datatype_sort("Color");
    let x = tm.mk_var("x", color);
    let red = tm.mk_dt_constructor("Red", core::iter::empty(), color);
    let green = tm.mk_dt_constructor("Green", core::iter::empty(), color);
    let eq_red = tm.mk_eq(x, red);
    let eq_green = tm.mk_eq(x, green);
    let phi = tm.mk_and([eq_red, eq_green]);

    let mut plugin = DatatypeQePlugin::default_config();
    plugin.register_datatype(color_datatype());

    let result = plugin
        .eliminate(x, "Color", phi, &mut tm)
        .expect("elimination should succeed");

    assert!(!tm.free_vars(result).contains(&x));
    assert_eq!(eval_dt(result, &tm), Some(false));
}

#[test]
fn test_enum_eliminate_tester() {
    // ∃ x:Color. is_Green(x)  ≡  true.
    let mut tm = TermManager::new();
    let color = tm.sorts.mk_datatype_sort("Color");
    let x = tm.mk_var("x", color);
    let phi = tm.mk_dt_tester("Green", x);

    let mut plugin = DatatypeQePlugin::default_config();
    plugin.register_datatype(color_datatype());

    let result = plugin
        .eliminate(x, "Color", phi, &mut tm)
        .expect("elimination should succeed");

    assert!(!tm.free_vars(result).contains(&x));
    assert_eq!(eval_dt(result, &tm), Some(true));
}

#[test]
fn test_constructor_with_args_eliminates_var() {
    // Pair datatype: mk(a: Int, b: Int). ∃ x:Pair. (x = mk(fst)).
    // Only checks the target variable is eliminated and a residual
    // existential over the fresh args is produced.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let int_kind = SortKind::Int;
    let pair = tm.sorts.mk_datatype_sort("Pair");
    let x = tm.mk_var("x", pair);
    // A concrete pair mk(1,2)
    let one = tm.mk_int(1);
    let two = tm.mk_int(2);
    let concrete = tm.mk_dt_constructor("mk", [one, two], pair);
    let phi = tm.mk_eq(x, concrete);

    let pair_dt = Datatype {
        name: "Pair".to_string(),
        constructors: vec![Constructor {
            id: 0,
            name: "mk".to_string(),
            arg_sorts: vec![
                Sort {
                    id: int_sort,
                    kind: int_kind.clone(),
                },
                Sort {
                    id: int_sort,
                    kind: int_kind,
                },
            ],
        }],
    };

    let mut plugin = DatatypeQePlugin::default_config();
    plugin.register_datatype(pair_dt);

    let result = plugin
        .eliminate(x, "Pair", phi, &mut tm)
        .expect("elimination should succeed");

    // x eliminated.
    assert!(!tm.free_vars(result).contains(&x));
    // Result is a residual existential over the fresh arguments.
    assert!(matches!(
        tm.get(result).map(|t| &t.kind),
        Some(TermKind::Exists { .. })
    ));
}
