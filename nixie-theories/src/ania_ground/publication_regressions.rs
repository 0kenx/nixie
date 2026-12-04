//! `publication_regressions`: tests for `ania_ground`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn search(
    manager: &TermManager,
    domains: &[(TermId, i64, i64)],
    interfaces: &[Interface],
    definitions: &[(TermId, TermId)],
    conditional: &[(TermId, TermId, TermId)],
    atoms: &[Atom],
    arrays: &HashMap<TermId, ArrayInterp>,
) -> (Option<bool>, HashMap<TermId, BigInt>) {
    let problem = GroundProblem {
        arrays: arrays.clone(),
        interfaces: interfaces.to_vec(),
        definitions: definitions.to_vec(),
        bounds: HashMap::new(),
        atoms: atoms.to_vec(),
        bool_atoms: Vec::new(),
        free_ints: HashSet::new(),
        cond_defs: conditional.to_vec(),
    };
    let mut env = HashMap::new();
    let answer = search_rec(0, domains, &problem, manager, &mut env, &mut 0);
    (answer, env)
}

#[test]
fn sibling_assignments_recompute_derived_values() {
    let mut tm = TermManager::new();
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let one = tm.mk_int(1);
    let two = tm.mk_int(2);
    let next = tm.mk_add(vec![x, one]);
    let (answer, env) = search(
        &tm,
        &[(x, 0, 1)],
        &[],
        &[(y, next)],
        &[],
        &[Atom {
            kind: CmpKind::Eq,
            lhs: y,
            rhs: two,
        }],
        &HashMap::new(),
    );
    assert_eq!(answer, Some(true));
    assert_eq!(env.get(&x), Some(&BigInt::from(1)));
    assert_eq!(env.get(&y), Some(&BigInt::from(2)));
}

#[test]
fn unresolved_atoms_and_zero_division_are_not_verdicts() {
    let mut tm = TermManager::new();
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let guard = tm.mk_false();
    let atom = Atom {
        kind: CmpKind::Eq,
        lhs: y,
        rhs: one,
    };
    assert_eq!(
        search(
            &tm,
            &[],
            &[],
            &[],
            &[(guard, y, zero)],
            &[atom],
            &HashMap::new()
        )
        .0,
        None
    );
    let division = tm.mk_div(one, zero);
    let atom = Atom {
        kind: CmpKind::Ge,
        lhs: division,
        rhs: zero,
    };
    assert_eq!(
        search(&tm, &[], &[], &[], &[], &[atom], &HashMap::new()).0,
        None
    );
}

#[test]
fn conflicting_definitions_and_interfaces_are_checked() {
    let mut tm = TermManager::new();
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let yes = tm.mk_true();
    assert_eq!(
        search(
            &tm,
            &[],
            &[],
            &[(y, zero), (y, one)],
            &[],
            &[],
            &HashMap::new()
        )
        .0,
        Some(false)
    );
    assert_eq!(
        search(
            &tm,
            &[],
            &[],
            &[],
            &[(yes, y, zero), (yes, y, one)],
            &[],
            &HashMap::new()
        )
        .0,
        Some(false)
    );
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let array = tm.mk_var("a", sort);
    let arrays = HashMap::from([(
        array,
        ArrayInterp {
            default: Some(1.into()),
            entries: HashMap::new(),
        },
    )]);
    let interface = Interface {
        const_var: y,
        array,
        index: zero,
    };
    assert_eq!(
        search(&tm, &[], &[interface], &[(y, zero)], &[], &[], &arrays).0,
        Some(false)
    );
}

#[test]
fn array_definitions_do_not_overwrite_or_guess_constructor_names() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let array = tm.mk_var("a", sort);
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let a0 = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, vec![zero], sort);
    let a1 = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, vec![one], sort);
    let first = tm.mk_eq(array, a0);
    let second = tm.mk_eq(array, a1);
    let read = tm.mk_select(array, zero);
    let atom = tm.mk_eq(read, one);
    assert!(try_decide_ground_ania(&[first, second, atom], &tm).is_none());
    let fake = tm.mk_apply("user_constant", vec![one], sort);
    assert!(eval_array_def(fake, &tm).is_none());
}

#[test]
fn exact_values_and_large_indices_survive_array_evaluation() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.array(tm.sorts.int_sort, tm.sorts.int_sort);
    let big: BigInt = BigInt::from(1) << 130;
    let value = tm.mk_int(big.clone());
    let array = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, vec![value], sort);
    let read = tm.mk_select(array, value);
    assert_eq!(
        eval_int(read, &tm, &HashMap::new(), &HashMap::new()),
        Some(big.clone())
    );
    assert_eq!(
        eval_array_def(array, &tm).and_then(|a| a.default),
        Some(big)
    );
    let high = tm.mk_int(i64::MAX);
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let above = tm.mk_gt(x, high);
    assert!(parse_bound_cmp(&tm, above).is_none());
    let low = tm.mk_int(i64::MIN);
    let below = tm.mk_lt(x, low);
    assert!(parse_bound_cmp(&tm, below).is_none());
}

#[test]
fn deep_integer_evaluation_uses_the_heap() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut tm = TermManager::new();
            let x = tm.mk_var("x", tm.sorts.int_sort);
            let one = tm.mk_int(1);
            let mut term = x;
            for _ in 0..20_000 {
                term = tm.mk_sub(term, one);
            }
            let env = HashMap::from([(x, BigInt::from(20_000))]);
            assert_eq!(eval_int(term, &tm, &HashMap::new(), &env), Some(0.into()));
        })
        .expect("thread")
        .join()
        .expect("heap evaluation");
}
