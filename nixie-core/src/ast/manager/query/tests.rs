//! Tests for `ast/manager/query` and its submodules.
//!
//! Split out of `ast/manager/query.rs` so that no file in the module
//! approaches the workspace's 2000-line ceiling (mirrors the precedent set
//! by `nixie-theories/src/euf/solver.rs` -> `solver/{congruence,explain,
//! tests}.rs`). Being a child module of `query`, it can still call the
//! `pub(super)` helpers (`prepare_binder_subst`, `find_var_sort`) that
//! `query::substitute` exposes specifically for this file's direct
//! white-box tests.
use super::*;

/// Run `f` to completion on a dedicated thread with a 1 MiB stack --
/// deliberately far smaller than the default (several-MiB) main-thread
/// stack -- and return whatever it returns.
///
/// A stack overflow aborts the whole process rather than failing a single
/// test gracefully, so for the deep-nesting tests below, the call
/// *returning at all* is itself part of what is being asserted: if any of
/// `term_size`/`term_depth`/`substitute`/`simplify` still recursed natively
/// once per level of term nesting, a 100,000-deep term would overflow this
/// stack and the test binary would abort instead of reporting a failure.
fn run_on_1mib_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

#[cfg(test)]
mod lint_regression_tests {
    //! Regression tests for the clippy `collapsible_if` / `type_complexity`
    //! lint fixes to `find_var_sort` and `prepare_binder_subst`. These pin
    //! down that the mechanical rewrites (nested `if let` -> `if let ... &&
    //! ...`, and the `BinderSubstPrep` type alias) preserved behavior
    //! exactly.
    use super::*;

    #[test]
    fn find_var_sort_locates_variable_occurrence() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);
        let term = m.mk_gt(x, zero); // x > 0

        let TermKind::Var(x_name) = m.get(x).expect("x term").kind else {
            panic!("expected Var");
        };

        // Present: must find the sort of the matching-named variable.
        assert_eq!(m.find_var_sort(term, x_name), Some(int_sort));

        // Absent: a name that never occurs in `term` must yield None, not a
        // stray match on an unrelated subterm.
        let y_name = m.intern_str("y");
        assert_eq!(m.find_var_sort(term, y_name), None);

        // Same name, different sort must not be confused with a differently
        // sorted occurrence located elsewhere in the walk.
        let y_bool = m.mk_var("y", bool_sort);
        let combined = m.mk_and([term, y_bool]);
        assert_eq!(m.find_var_sort(combined, y_name), Some(bool_sort));
    }

    #[test]
    fn prepare_binder_subst_none_when_substitution_is_empty_after_shadowing() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let forty_two = m.mk_int(42);
        let body = m.mk_gt(x, forty_two);

        let TermKind::Var(x_name) = m.get(x).expect("x term").kind else {
            panic!("expected Var");
        };

        let mut subst = FxHashMap::default();
        subst.insert(x, forty_two);

        // x is shadowed by the binder, so the effective substitution is
        // empty and prepare_binder_subst must report None.
        let bound = [(x_name, int_sort)];
        assert!(m.prepare_binder_subst(&bound, body, &[], &subst).is_none());
    }

    #[test]
    fn prepare_binder_subst_returns_effective_substitution() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let forty_two = m.mk_int(42);
        let body = m.mk_gt(x, y);

        let mut subst = FxHashMap::default();
        subst.insert(y, forty_two);

        // y is free (not bound), so it must survive into the effective
        // substitution returned via the BinderSubstPrep-typed Some(..).
        let bound: [(Spur, SortId); 0] = [];
        let (effective, new_bound) = m
            .prepare_binder_subst(&bound, body, &[], &subst)
            .expect("y is unshadowed, so a non-empty substitution is expected");
        assert_eq!(effective.get(&y), Some(&forty_two));
        assert!(new_bound.is_empty(), "no capture, so no fresh binders");
    }
}

#[cfg(test)]
mod free_vars_binder_tests {
    //! Regression tests for: "free_vars counts quantifier-bound variables
    //! as free" – `Forall`/`Exists`/`Let` binders must shadow their bound
    //! names from the free-variable result.
    use super::*;

    #[test]
    fn forall_bound_variable_is_not_free() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);
        let body = m.mk_gt(x, zero); // x > 0
        let forall = m.mk_forall([("x", int_sort)], body);

        assert!(
            m.free_vars_including_patterns(forall).is_empty(),
            "the quantifier-bound x must not be reported as free"
        );
    }

    #[test]
    fn exists_bound_variable_is_not_free() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);
        let body = m.mk_gt(x, zero); // x > 0
        let exists = m.mk_exists([("x", int_sort)], body);

        assert!(
            m.free_vars(exists).is_empty(),
            "the quantifier-bound x must not be reported as free"
        );
    }

    #[test]
    fn forall_leaves_a_genuinely_free_sibling_variable_free() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let body = m.mk_gt(x, y); // x > y
        let forall = m.mk_forall([("x", int_sort)], body); // forall x. x > y

        let free = m.free_vars_including_patterns(forall);
        assert_eq!(free, vec![y], "x is bound, but y must remain free");
    }

    #[test]
    fn let_bound_variable_is_not_free_in_body() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let five = m.mk_int(5);
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);
        let body = m.mk_gt(x, zero); // x > 0
        let let_term = m.mk_let([("x", five)], body); // let ((x 5)) (x > 0)

        assert!(
            m.free_vars(let_term).is_empty(),
            "the let-bound x must not be reported as free"
        );
    }

    #[test]
    fn let_binding_value_is_evaluated_in_outer_scope() {
        // `let ((x y)) (x > 0)`: the bound *value* `y` is evaluated in the
        // outer scope (before `x` shadows anything), so it must still be
        // reported free even though the body's `x` is bound.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let zero = m.mk_int(0);
        let body = m.mk_gt(x, zero); // x > 0
        let let_term = m.mk_let([("x", y)], body);

        assert_eq!(m.free_vars(let_term), vec![y]);
    }

    #[test]
    fn shared_subterm_free_outside_a_shadowing_binder_is_still_reported() {
        // Regression test for the `visited` memo: the *same* hash-consed
        // `x` term is referenced both (a) bound, inside a nested
        // `forall x. x > 0`, and (b) unbound, as a sibling conjunct. If
        // the TermId-keyed traversal memo were consulted while under the
        // binder, visiting `x > 0` there would mark the shared `x > 0`
        // subterm (and its `x` leaf) as already-visited, and the second,
        // truly-free occurrence would be wrongly skipped.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);
        let x_gt_0 = m.mk_gt(x, zero); // x > 0, reused below
        let inner = m.mk_forall([("x", int_sort)], x_gt_0); // forall x. x > 0
        let combined = m.mk_and([inner, x_gt_0]); // (forall x. x>0) & (x>0)

        assert_eq!(
            m.free_vars(combined),
            vec![x],
            "the second, unbound occurrence of x must be reported free \
             despite the shared subterm also appearing bound inside the \
             forall"
        );
    }

    #[test]
    fn a_shadowed_occurrence_visited_first_does_not_hide_the_later_free_one() {
        // Regression test for the `seen` membership index of the output
        // vector: `let ((a forall x. x)) x`.  A `Var` node has ONE `TermId`
        // wherever it occurs, and the traversal visits the binding's value
        // before the body, so the BOUND occurrence of `x` (inside the
        // forall) is reached first.  An index that recorded `x` as seen on
        // that occurrence would suppress the body's genuinely free `x`,
        // and the walk would answer "no free variables" for a term that
        // has one – the under-reporting `collect_free_vars`'s MBQI guard
        // must never see.  An occurrence is indexed only once it is known
        // to be free.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let shadowed = m.mk_forall([("x", int_sort)], x); // forall x. x
        let let_term = m.mk_let([("a", shadowed)], x); // let ((a forall x. x)) x

        assert_eq!(
            m.free_vars(let_term),
            vec![x],
            "the bound occurrence of x is visited first and must not hide the \
             free one"
        );
        assert_eq!(
            m.free_vars_including_patterns(let_term),
            vec![x],
            "same walk under the pattern-aware policy"
        );

        // The same shape with the indexed half of the membership test
        // (`FREE_VARS_INDEX_MIN` and beyond): `x` is the first free
        // occurrence, 200 more follow, and `x` is still reported exactly
        // once, first.
        let more: Vec<TermId> = (0..200)
            .map(|i| m.mk_var(&format!("w{i}"), int_sort))
            .collect();
        let mut operands = vec![x];
        operands.extend(more.iter().copied());
        operands.push(x); // a free repeat of the shadowed-first variable
        let big = m.mk_and(operands);
        let let_big = m.mk_let([("a", shadowed)], big);
        let mut expected = vec![x];
        expected.extend(more.iter().copied());
        assert_eq!(m.free_vars(let_big), expected);
        assert_eq!(m.free_vars_including_patterns(let_big), expected);
    }

    #[test]
    fn the_membership_index_takes_over_at_the_crossover_without_changing_the_answer() {
        // Pin the hand-over from the output-vector scan to the hash index
        // at `FREE_VARS_INDEX_MIN`: one below, exactly at, and one past it
        // give the same first-occurrence order, with repeats interleaved so
        // that every membership test is exercised on both sides.
        let mut m = TermManager::new();
        let bool_sort = m.sorts.bool_sort;
        for count in [
            FREE_VARS_INDEX_MIN - 1,
            FREE_VARS_INDEX_MIN,
            FREE_VARS_INDEX_MIN + 1,
        ] {
            let vars: Vec<TermId> = (0..count)
                .map(|i| m.mk_var(&format!("v{i}"), bool_sort))
                .collect();
            let mut operands = Vec::new();
            for (i, &v) in vars.iter().enumerate() {
                if i % 2 == 1 {
                    operands.push(vars[i - 1]);
                }
                operands.push(v);
                if i % 7 == 6 {
                    operands.push(vars[i / 2]);
                }
            }
            let term = m.mk_and(operands);
            assert_eq!(m.free_vars(term), vars, "count = {count}");
        }
    }

    #[test]
    fn many_variables_are_reported_once_each_in_first_occurrence_order() {
        // The output is a set in `Vec` clothing: every distinct variable
        // exactly once, in the order of its FIRST occurrence, which is the
        // order the traversal reaches the operands (array order for an
        // n-ary operator).  Sized so that a membership test linear in the
        // output so far would pay millions of comparisons here – the shape
        // that made one 24,306-variable assertion cost 295 million.
        let mut m = TermManager::new();
        let bool_sort = m.sorts.bool_sort;
        let vars: Vec<TermId> = (0..3_000)
            .map(|i| m.mk_var(&format!("v{i}"), bool_sort))
            .collect();
        // Each variable occurs three times; the repeats are interleaved so
        // that the first occurrences are spread through the operand list.
        let mut operands = Vec::new();
        for i in 0..vars.len() {
            if i % 3 == 2 {
                operands.push(vars[i - 2]); // a repeat of an earlier variable
            }
            operands.push(vars[i]);
            if i % 5 == 4 {
                operands.push(vars[i - 4]);
            }
        }
        let term = m.mk_and(operands.iter().copied());

        assert_eq!(
            m.free_vars(term),
            vars,
            "every variable once, in first-occurrence (= operand) order"
        );
        assert_eq!(m.free_vars_including_patterns(term), vars);
    }

    #[test]
    fn nested_quantifiers_with_distinct_names_collect_only_free_vars() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let z = m.mk_var("z", int_sort);

        let inner_body = m.mk_gt(x, y); // x > y
        let inner = m.mk_exists([("y", int_sort)], inner_body); // exists y. x > y
        let x_gt_z = m.mk_gt(x, z); // x > z
        let conjunction = m.mk_and([inner, x_gt_z]);
        let outer = m.mk_forall([("x", int_sort)], conjunction); // forall x. (exists y. x>y) & (x>z)

        // `x` is bound by the outer forall, `y` is bound by the inner
        // exists; only `z` is free.
        assert_eq!(m.free_vars(outer), vec![z]);
    }

    #[test]
    fn forall_let_and_match_with_shadowing_collect_only_genuinely_free_vars() {
        // `let ((w 5)) (forall ((x Int)) (match s { some(x) => P(x, w),
        //                                            none    => Q(x, z) }))`
        //
        // * `w` is let-bound and stays in scope throughout the forall's
        //   entire body (including both match cases), so it must never be
        //   reported free.
        // * `x` is forall-bound; the `some` case additionally re-binds `x`
        //   (shadowing the forall's own `x` for that case only) -- either
        //   way, every occurrence of `x` is bound, in both cases.
        // * `s` (the match scrutinee) and `z` (free in the `none` case)
        //   are the only genuinely free variables.
        use crate::ast::term::MatchCase;

        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;

        let w = m.mk_var("w", int_sort);
        let five = m.mk_int(5);
        let x = m.mk_var("x", int_sort);
        let z = m.mk_var("z", int_sort);
        let s = m.mk_var("s", int_sort);

        let TermKind::Var(x_name) = m.get(x).expect("x term").kind else {
            panic!("expected Var");
        };

        let p_x_w = m.mk_apply("P", [x, w], bool_sort); // some(x) => P(x, w)
        let q_x_z = m.mk_apply("Q", [x, z], bool_sort); // none => Q(x, z)
        let some_ctor = m.intern_str("some");
        let none_ctor = m.intern_str("none");
        let cases: SmallVec<[MatchCase; 4]> = [
            MatchCase {
                constructor: Some(some_ctor),
                bindings: [x_name].into_iter().collect(),
                body: p_x_w,
            },
            MatchCase {
                constructor: Some(none_ctor),
                bindings: SmallVec::new(),
                body: q_x_z,
            },
        ]
        .into_iter()
        .collect();
        let match_term = m.intern(
            TermKind::Match {
                scrutinee: s,
                cases,
            },
            bool_sort,
        );

        let forall = m.mk_forall([("x", int_sort)], match_term);
        let let_term = m.mk_let([("w", five)], forall);

        let mut free = m.free_vars(let_term);
        free.sort_by_key(|&id| id.0);
        let mut expected = vec![s, z];
        expected.sort_by_key(|&id| id.0);
        assert_eq!(
            free, expected,
            "only the match scrutinee s and the none-case's z are genuinely free"
        );
    }

    #[test]
    fn deep_not_chain_free_vars_reaches_the_leaf_on_tiny_stack() {
        // Regression: `collect_free_vars` used to recurse natively once per
        // level of term nesting with *no* depth guard at all -- worse than
        // `substitute`/`simplify` had before their own conversions. Built
        // iteratively (never recursively, which would overflow before the
        // assertion runs) and run inside a thread with a deliberately small
        // 1 MiB stack: the call returning at all is part of the assertion,
        // but the exact free-variable set must also be correct -- exactly
        // the one leaf variable, reached through 100,000 levels of `Not`
        // via the generic `get_children` fallback path (see
        // `run_free_var_step`'s final `Some(_)` arm).
        const DEPTH: usize = 100_000;

        let (free, x) = run_on_1mib_stack(|| {
            let mut m = TermManager::new();
            let bool_sort = m.sorts.bool_sort;
            let x = m.mk_var("x", bool_sort);
            let mut term = x;
            for _ in 0..DEPTH {
                term = m.intern(TermKind::Not(term), bool_sort);
            }
            (m.free_vars(term), x)
        });

        assert_eq!(free, vec![x], "the only free variable must be the leaf x");
    }
}

#[cfg(test)]
mod size_depth_tests {
    //! Regression tests for the iterative `term_size`/`term_depth`
    //! conversion (see `query::size_depth`).
    use super::*;

    #[test]
    fn mixed_term_size_and_depth_are_hand_computed_values() {
        // A mixed term exercising binders, `Ite`, n-ary `Add` and `Store`,
        // with sizes/depths computed by hand from the documented
        // recurrence (leaves = size 1 / depth 0; every other node = 1 +
        // sum/max over its `get_children`), independently of the
        // implementation under test:
        //
        //   x, y, zero, five                          size=1  depth=0  (each)
        //   gt_x_0   = (x > 0)                         size=3  depth=1
        //   neg_x    = (- x)                            size=2  depth=1
        //   abs_x    = (ite gt_x_0 x neg_x)             size=7  depth=2
        //   add3     = (+ x y five)                     size=4  depth=1
        //   store_t  = (store x y five)                 size=4  depth=1
        //   z_body   = (z > 0)                          size=3  depth=1
        //   forall_t = (forall ((z Int)) z_body)        size=4  depth=2
        //   mixed    = (and abs_x add3 store_t forall_t)
        //            size = 1 + 7 + 4 + 4 + 4 = 20
        //            depth = 1 + max(2, 1, 1, 2) = 3
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;

        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let zero = m.mk_int(0);
        let five = m.mk_int(5);

        let gt_x_0 = m.mk_gt(x, zero);
        let neg_x = m.mk_neg(x);
        let abs_x = m.mk_ite(gt_x_0, x, neg_x);

        let add3 = m.mk_add([x, y, five]);

        // `mk_store`'s result sort is simply inherited from its first
        // argument, so `x` (an `Int`) stands in for an array here: this
        // test is pinning the *structural* size/depth count, not building
        // a well-sorted formula.
        let store_t = m.mk_store(x, y, five);

        let z_body = {
            let z = m.mk_var("z", int_sort);
            m.mk_gt(z, zero)
        };
        let forall_t = m.mk_forall([("z", int_sort)], z_body);

        let mixed = m.mk_and([abs_x, add3, store_t, forall_t]);

        assert_eq!(m.term_size(mixed), 20);
        assert_eq!(m.term_depth(mixed), 3);
    }

    #[test]
    fn deep_add_chain_size_and_depth_on_tiny_stack() {
        const DEPTH: usize = 100_000;
        let (size, depth) = run_on_1mib_stack(|| {
            let mut m = TermManager::new();
            let int_sort = m.sorts.int_sort;
            let one = m.mk_int(1);
            // Iteratively (never recursively) build a chain of depth
            // `DEPTH`: t_0 is a VARIABLE leaf, t_k = (+ t_{k-1} 1).  (The
            // original built `(+ t_{k-1} 0)` from a CONSTANT leaf, but the
            // builder's constant folding now collapses a numeral-chain into
            // one numeral – `(+ t 0)` to `t`, a constant chain into its sum
            // – so both the base and the surviving operand must be chosen to
            // keep the nesting.)  By the recurrence: size(t_k) =
            // size(t_{k-1}) + 2, depth(t_k) = depth(t_{k-1}) + 1, so after
            // DEPTH steps from a leaf (size 1, depth 0): size = 1 + 2*DEPTH,
            // depth = DEPTH.
            let mut t = m.mk_var("x", int_sort);
            for _ in 0..DEPTH {
                t = m.mk_add([t, one]);
            }
            (m.term_size(t), m.term_depth(t))
        });

        assert_eq!(size, 1 + 2 * DEPTH);
        assert_eq!(depth, DEPTH);
    }
}

#[cfg(test)]
mod substitute_tests {
    //! Regression tests for the iterative, capture-avoiding `substitute`
    //! conversion (see `query::substitute`).
    use super::*;
    use crate::ast::term::MatchCase;
    use crate::ast::traversal::contains_term;

    #[test]
    fn capture_avoidance_renames_shadowing_bound_variable() {
        // `(forall ((y Int)) (P x y))[x := y]` must alpha-rename the bound
        // `y` (it would otherwise capture the substituted, free `y`),
        // yielding `(forall ((y!0 Int)) (P y y!0))`.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let p_x_y = m.mk_apply("P", [x, y], bool_sort);
        let forall_y = m.mk_forall([("y", int_sort)], p_x_y);

        let mut subst = FxHashMap::default();
        subst.insert(x, y);
        let result = m.substitute(forall_y, &subst);

        let y_fresh = m.mk_var("y!0", int_sort);
        let p_y_yfresh = m.mk_apply("P", [y, y_fresh], bool_sort);
        let expected = m.mk_forall([("y!0", int_sort)], p_y_yfresh);
        assert_eq!(result, expected);

        // And the un-renamed form must *not* be what we got (that would be
        // the capture bug this pins down).
        let captured_bug = m.mk_forall([("y", int_sort)], p_x_y);
        assert_ne!(result, captured_bug);
    }

    #[test]
    fn capture_avoidance_renames_shadowing_let_binding() {
        // `(let ((z 5)) (x + z))[x := z]` must alpha-rename the let-bound
        // `z` (it would otherwise capture the substituted, free `z`),
        // yielding `(let ((z!0 5)) (z + z!0))`. There is no `mk_let`-level
        // smart simplification that could mask a broken rename here: the
        // binding value `5` is unrelated to the capture, so any wrong
        // (unrenamed) result would be a genuine capture bug, not new-vs-
        // reused-term noise from the builder.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let z = m.mk_var("z", int_sort);
        let five = m.mk_int(5);
        let body = m.mk_add([x, z]); // x + z
        let let_term = m.mk_let([("z", five)], body); // let ((z 5)) (x + z)

        let mut subst = FxHashMap::default();
        subst.insert(x, z);
        let result = m.substitute(let_term, &subst);

        let z_fresh = m.mk_var("z!0", int_sort);
        let expected_body = m.mk_add([z, z_fresh]); // z + z!0
        let expected = m.mk_let([("z!0", five)], expected_body);
        assert_eq!(result, expected);

        let captured_bug = m.mk_let([("z", five)], body);
        assert_ne!(result, captured_bug);
    }

    #[test]
    fn capture_avoidance_renames_shadowing_match_case_binding() {
        // `match s { some(y) => P(x, y), none => Q(x) }` under `x := y`
        // must alpha-rename the `some` case's bound `y` (it would
        // otherwise capture the substituted, free `y`) while leaving the
        // `none` case's substitution unaffected by that rename (it binds
        // nothing, so only `x -> y` applies there):
        // `match s { some(y!0) => P(y, y!0), none => Q(y) }`.
        //
        // There is no `mk_match` smart constructor in this crate, so the
        // `Match` term is built directly via `intern`, mirroring how
        // `TermManager::substitute` itself reconstructs one.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let TermKind::Var(y_name) = m.get(y).expect("y term").kind else {
            panic!("expected Var");
        };
        let scrutinee = m.mk_var("s", int_sort);
        let some_ctor = m.intern_str("some");
        let none_ctor = m.intern_str("none");

        let p_x_y = m.mk_apply("P", [x, y], bool_sort); // some's case body
        let q_x = m.mk_apply("Q", [x], bool_sort); // none's case body
        let cases: SmallVec<[MatchCase; 4]> = [
            MatchCase {
                constructor: Some(some_ctor),
                bindings: [y_name].into_iter().collect(),
                body: p_x_y,
            },
            MatchCase {
                constructor: Some(none_ctor),
                bindings: SmallVec::new(),
                body: q_x,
            },
        ]
        .into_iter()
        .collect();
        let match_term = m.intern(TermKind::Match { scrutinee, cases }, bool_sort);

        let mut subst = FxHashMap::default();
        subst.insert(x, y);
        let result = m.substitute(match_term, &subst);

        let y_fresh = m.mk_var("y!0", int_sort);
        let p_y_yfresh = m.mk_apply("P", [y, y_fresh], bool_sort);
        let q_y = m.mk_apply("Q", [y], bool_sort);
        let expected_cases: SmallVec<[MatchCase; 4]> = [
            MatchCase {
                constructor: Some(some_ctor),
                bindings: [m.intern_str("y!0")].into_iter().collect(),
                body: p_y_yfresh,
            },
            MatchCase {
                constructor: Some(none_ctor),
                bindings: SmallVec::new(),
                body: q_y,
            },
        ]
        .into_iter()
        .collect();
        let expected = m.intern(
            TermKind::Match {
                scrutinee,
                cases: expected_cases,
            },
            bool_sort,
        );
        assert_eq!(result, expected);
        let y_fresh_name = m.intern_str("y!0");
        assert_eq!(y_fresh, m.intern(TermKind::Var(y_fresh_name), int_sort));
    }

    #[test]
    fn capture_avoidance_survives_deep_unrelated_nesting_on_tiny_stack() {
        // The same capture scenario as above, but wrapped in `DEPTH`
        // additional quantifiers that bind names unrelated to `x`/`y` --
        // built iteratively, never recursively. None of those wrapper
        // binders shadow anything relevant to the `x -> y` substitution,
        // so each one still needs its own substitution context opened
        // (nothing shadows `x` away), stressing the context arena at real
        // depth; only the innermost `forall y` actually needs alpha-
        // renaming. `DEPTH` is comfortably beyond the 1000-level cap the
        // recursive implementation used to bail out at.
        const DEPTH: usize = 100_000;

        let matches = run_on_1mib_stack(|| {
            let mut m = TermManager::new();
            let int_sort = m.sorts.int_sort;
            let bool_sort = m.sorts.bool_sort;
            let x = m.mk_var("x", int_sort);
            let y = m.mk_var("y", int_sort);
            let p_x_y = m.mk_apply("P", [x, y], bool_sort);
            let inner_forall = m.mk_forall([("y", int_sort)], p_x_y);

            let dummy_names: Vec<String> = (0..DEPTH).map(|i| format!("w{i}")).collect();

            let mut deep_input = inner_forall;
            for name in &dummy_names {
                deep_input = m.mk_forall([(name.as_str(), int_sort)], deep_input);
            }

            let mut subst = FxHashMap::default();
            subst.insert(x, y);
            let result = m.substitute(deep_input, &subst);

            let y_fresh = m.mk_var("y!0", int_sort);
            let p_y_yfresh = m.mk_apply("P", [y, y_fresh], bool_sort);
            let expected_inner = m.mk_forall([("y!0", int_sort)], p_y_yfresh);
            let mut expected = expected_inner;
            for name in &dummy_names {
                expected = m.mk_forall([(name.as_str(), int_sort)], expected);
            }

            result == expected
        });

        assert!(
            matches,
            "capture-avoidance must hold at the bottom of a deeply nested \
             chain of unrelated binders"
        );
    }

    #[test]
    fn deep_add_chain_substitute_reaches_innermost_leaf_on_tiny_stack() {
        const DEPTH: usize = 100_000;

        let (size, depth, still_has_old_leaf, now_has_new_leaf) = run_on_1mib_stack(|| {
            let mut m = TermManager::new();
            // A VARIABLE leaf and `+ 1` (not a constant leaf with `+ 0`):
            // the builder's constant folding collapses both, and the chain
            // this test exists to walk would never be built (see the
            // sibling size/depth test).
            let int_sort = m.sorts.int_sort;
            let one = m.mk_int(1);
            let leaf = m.mk_var("x", int_sort);
            let mut t = leaf;
            for _ in 0..DEPTH {
                t = m.mk_add([t, one]);
            }

            let y = m.mk_var("y", int_sort);
            let mut subst = FxHashMap::default();
            subst.insert(leaf, y);
            let result = m.substitute(t, &subst);

            (
                m.term_size(result),
                m.term_depth(result),
                contains_term(result, leaf, &m),
                contains_term(result, y, &m),
            )
        });

        // Swapping one leaf for another leaf preserves the overall shape.
        assert_eq!(size, 1 + 2 * DEPTH);
        assert_eq!(depth, DEPTH);
        // The substitution must have actually reached the bottom of the
        // 100,000-deep chain: the old leaf is gone and the new one is
        // present, not silently left unsubstituted past some residual cap.
        assert!(!still_has_old_leaf);
        assert!(now_has_new_leaf);
    }
}

#[cfg(test)]
mod simplify_tests {
    //! Regression tests for the iterative `simplify` conversion (see
    //! `query::simplify`).
    use super::*;

    #[test]
    fn shallow_constant_folding_and_identities() {
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let zero = m.mk_int(0);

        // x + 0 simplifies to x.
        let x_plus_0 = m.mk_add([x, zero]);
        assert_eq!(m.simplify(x_plus_0), x);

        // 2 + 3 simplifies to the constant 5.
        let two = m.mk_int(2);
        let three = m.mk_int(3);
        let sum = m.mk_add([two, three]);
        let five = m.mk_int(5);
        assert_eq!(m.simplify(sum), five);

        // x < x simplifies to False (reflexivity), regardless of nesting.
        let refl = m.mk_lt(x, x);
        assert_eq!(m.simplify(refl), m.false_id);
    }

    #[test]
    fn deep_add_of_zero_chain_folds_to_constant_on_tiny_stack() {
        const DEPTH: usize = 100_000;

        let (result, expected) = run_on_1mib_stack(|| {
            let mut m = TermManager::new();
            let zero = m.mk_int(0);
            // t_0 = 1, t_k = (+ t_{k-1} 0); every level's constant-folding
            // keeps the running value pinned at 1, so simplifying the
            // whole depth-100,000 chain must fold it straight down to the
            // constant 1, regardless of nesting depth.
            let mut t = m.mk_int(1);
            for _ in 0..DEPTH {
                t = m.mk_add([t, zero]);
            }
            let simplified = m.simplify(t);
            let one = m.mk_int(1);
            (simplified, one)
        });

        assert_eq!(result, expected);
    }
}

#[cfg(test)]
mod pattern_free_var_tests {
    //! Regression tests for: free-variable collection used to ignore the
    //! `patterns` (SMT-LIB `:pattern` / trigger) field of
    //! `Forall`/`Exists`, so a variable occurring *only* inside a trigger
    //! was invisible to the capture-avoidance name-clash detector in
    //! `prepare_binder_subst` (and to `nixie-solver`'s MBQI grounding
    //! guard).
    use super::*;

    #[test]
    fn free_vars_including_patterns_reports_trigger_only_variable() {
        // (forall ((x Int)) (! true :pattern ((f x y))))
        //
        // `y` occurs nowhere but the trigger, yet it is a genuine free
        // occurrence of `y` in the term.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let trigger = m.mk_apply("f", [x, y], int_sort);
        let body = m.mk_true();
        let forall = m.mk_forall_with_patterns([("x", int_sort)], body, [vec![trigger]]);

        assert_eq!(
            m.free_vars_including_patterns(forall),
            vec![y],
            "a variable occurring only in a trigger is still a free occurrence"
        );
    }

    #[test]
    fn substitute_fresh_binder_name_avoids_trigger_only_variable() {
        // (forall ((x Int)) (! (> y 0) :pattern ((f x x!0))))[y := x]
        //
        // Substituting the free `y` with `x` forces the bound `x` to be
        // alpha-renamed. The generated fresh name must avoid `x!0`, which
        // occurs free *only in the trigger*: picking `x!0` would capture
        // it.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let x0 = m.mk_var("x!0", int_sort);
        let trigger = m.mk_apply("f", [x, x0], int_sort);
        let zero = m.mk_int(0);
        let body = m.mk_gt(y, zero);
        let forall = m.mk_forall_with_patterns([("x", int_sort)], body, [vec![trigger]]);

        let mut subst = FxHashMap::default();
        subst.insert(y, x);
        let result = m.substitute(forall, &subst);

        let TermKind::Forall {
            vars,
            patterns,
            body: new_body,
        } = m.get(result).expect("result must be a Forall").kind.clone()
        else {
            panic!("expected a Forall");
        };

        let x0_name = m.intern_str("x!0");
        assert_ne!(
            vars.first().map(|&(name, _)| name),
            Some(x0_name),
            "the fresh binder name must not be x!0, which occurs free in the trigger"
        );

        // The trigger's free `x!0` must survive as a free occurrence of the
        // *same* variable, i.e. it must not have been captured by the new
        // binder nor rewritten.
        let renamed = vars
            .first()
            .map(|&(name, _)| m.intern(TermKind::Var(name), int_sort))
            .expect("the rebuilt Forall must still bind one variable");
        let trigger_terms: Vec<TermId> = patterns.iter().flat_map(|p| p.to_vec()).collect();
        assert_eq!(trigger_terms.len(), 1, "the single trigger must survive");
        let TermKind::Apply { args, .. } =
            m.get(trigger_terms[0]).expect("trigger term").kind.clone()
        else {
            panic!("expected the trigger to still be an Apply");
        };
        assert_eq!(
            args.to_vec(),
            vec![renamed, x0],
            "the trigger's bound occurrence must be renamed and its free x!0 left alone"
        );
        assert_eq!(m.free_vars_including_patterns(new_body), vec![x]);
    }

    #[test]
    fn free_vars_deliberately_still_skips_trigger_only_variable() {
        // Pins the *other* half of the deliberate two-variant split: plain
        // `free_vars` must keep agreeing with `get_children` (a quantifier's
        // only child is its body), so widening it is a visible, intentional
        // change rather than something a future edit can do by accident.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let y = m.mk_var("y", int_sort);
        let trigger = m.mk_apply("f", [x, y], int_sort);
        let body = m.mk_true();
        let forall = m.mk_forall_with_patterns([("x", int_sort)], body, [vec![trigger]]);

        assert!(
            m.free_vars(forall).is_empty(),
            "the non-pattern-aware query must not report the trigger-only y"
        );
        assert_eq!(m.free_vars_including_patterns(forall), vec![y]);
    }

    #[test]
    fn free_vars_including_patterns_treats_trigger_bound_variables_as_bound() {
        // A trigger normally mentions the bound variables; those occurrences
        // are bound, not free, so walking patterns must happen *inside* the
        // quantifier's scope.
        let mut m = TermManager::new();
        let int_sort = m.sorts.int_sort;
        let x = m.mk_var("x", int_sort);
        let trigger = m.mk_apply("f", [x], int_sort);
        let body = m.mk_true();
        let forall = m.mk_forall_with_patterns([("x", int_sort)], body, [vec![trigger]]);

        assert!(
            m.free_vars_including_patterns(forall).is_empty(),
            "the trigger's reference to the bound x must be treated as bound"
        );
    }
}

// ======== let-sharing for printing (2026-09-19, the nec-smt printer fix) ========

/// `share_for_printing` must lift the DAG's multiply-referenced compound
/// subtrees into `let` bindings so the printed form is linear in the DAG –
/// a doubling chain (`t_{k+1} = (+ t_k t_k)`) unfolds to 2^n tree nodes,
/// and printing it unshared never finishes (the nec-smt residual's shape:
/// a 662-DAG-node goal whose tree unfolding is ~10^16 nodes).
///
/// The first version of this pass had a post-order bug worth pinning
/// against: sizes were combined over a REVERSED PRE-ORDER (parents before
/// children), undercounting every subtree – the candidate set was then
/// mis-ordered and the bindings' RHS kept un-cut shared subtrees, so a
/// 407-DAG-node binding printed gigabytes.  The true sizes are
/// exponential; the shared print is kilobytes.
#[test]
fn share_for_printing_bounds_a_doubling_chain() {
    use crate::ast::TermKind;
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let zero = m.mk_int(0);
    let big = m.mk_int(65536);
    // t_0 = (ite p 0 65536); t_{k+1} = (+ t_k t_k) – 26 levels: the DAG
    // holds ~80 nodes, the tree unfolding holds ~2^27.
    let mut t = m.mk_ite(p, zero, big);
    for _ in 0..26 {
        t = m.mk_add([t, t]);
    }
    // Sanity: the sharing is real (the DAG is small).
    let mut dag = 0usize;
    let mut stack = vec![t];
    let mut seen = std::collections::HashSet::new();
    while let Some(x) = stack.pop() {
        if seen.insert(x) {
            dag += 1;
            if let Some(d) = m.get(x) {
                if let TermKind::Add(args) = &d.kind {
                    stack.extend(args.iter().copied());
                }
                if let TermKind::Ite(c, a, b) = &d.kind {
                    stack.push(*c);
                    stack.push(*a);
                    stack.push(*b);
                }
            }
        }
    }
    assert!(dag < 200, "the chain's DAG is small, got {dag}");

    let (bindings, body) = m.share_for_printing(t);
    assert!(!bindings.is_empty(), "the shared compounds must bind");
    // The body is the chain's top with its shared children replaced by
    // binding variables: an Add over two Var leaves (the same binding
    // name twice – the sharing made visible).
    match m.get(body).map(|d| d.kind.clone()) {
        Some(TermKind::Add(args)) => {
            let all_named = args
                .iter()
                .all(|&a| matches!(m.get(a).map(|d| &d.kind), Some(TermKind::Var(_))));
            assert!(
                all_named,
                "the body's children are binding variables, got {:?}",
                args
            );
        }
        other => panic!("the body is the chain top over binding names, got {other:?}"),
    }
    // The printed form is bounded: every binding's RHS is small, the
    // total is linear in the DAG.
    let printer = crate::smtlib::Printer::new(&m);
    let mut text = printer.print_term(body);
    for (name, rhs) in bindings.iter().rev() {
        let rhs_text = printer.print_term(*rhs);
        assert!(
            rhs_text.len() < 2_000,
            "each binding's RHS is DAG-linear, got {} bytes for {name}",
            rhs_text.len()
        );
        text = format!("(let (({name} {rhs_text})) {text})");
    }
    assert!(text.len() < 20_000, "the shared print is kilobytes");
    // The names are capture-free: none collides with the goal's own `p`.
    assert!(bindings.iter().all(|(n, _)| n != "p"));
}

// ======== ctx_simplify (2026-09-19, the context-dependent pass) ========

/// Every rule of the context pass, verified in isolation – the shapes the
/// perf-gap route's parameter sweep named (`push_ite`'s equality half +
/// `ite_extra_rules`' connections) under a literal context.
#[test]
fn ctx_simplify_rules_in_isolation() {
    use crate::ast::TermKind;
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let q = m.mk_var("q", m.sorts.bool_sort);
    let i3 = m.mk_int(3);
    let i5 = m.mk_int(5);
    let i7 = m.mk_int(7);

    let is_const = |m: &TermManager, t: TermId, which: TermKind| matches!(m.get(t).map(|d| &d.kind), Some(k) if std::mem::discriminant(k) == std::mem::discriminant(&which));

    // The full cascade: push + fold + context absorb → false.
    let ite = m.mk_ite(p, i3, i7);
    let eq = m.mk_eq(i5, ite);
    let np = m.mk_not(p);
    let goal = m.mk_and([np, eq]);
    let out = m.ctx_simplify(goal);
    assert!(
        is_const(&m, out, TermKind::False),
        "5 ≠ 3 and 5 ≠ 7 under ¬p refutes the conjunction"
    );

    // Context prunes an ite branch under a known literal.
    let np2 = m.mk_not(p);
    let goal2 = m.mk_and([np2, ite]);
    let out2 = m.ctx_simplify(goal2);
    let text2 = crate::smtlib::Printer::new(&m).print_term(out2);
    assert_eq!(text2, "(and (not p) 7)");

    // ite with equal branches folds to the branch.
    let goal3 = m.mk_ite(p, i5, i5);
    assert_eq!(m.ctx_simplify(goal3), i5);

    // The connection: ite(p, false, q) → (and (not p) q).
    let goal4 = m.mk_ite(p, m.false_id, q);
    let out4 = m.ctx_simplify(goal4);
    let text4 = crate::smtlib::Printer::new(&m).print_term(out4);
    assert_eq!(text4, "(and (not p) q)");

    // Complementary literals in a conjunction refute.
    let np5 = m.mk_not(p);
    let goal5 = m.mk_and([p, np5]);
    let out5 = m.ctx_simplify(goal5);
    assert!(is_const(&m, out5, TermKind::False));

    // The complementary direction: under p the ite selects 3, and
    // 5 ≠ 3 refutes – the cascade closes on the THEN side too (the
    // pass decides in BOTH directions, never strengthens).
    let goal6 = m.mk_and([p, eq]);
    let out6 = m.ctx_simplify(goal6);
    assert!(
        is_const(&m, out6, TermKind::False),
        "p forces the ite to 3, and 5 ≠ 3 refutes the conjunction"
    );
    // The honest undecided shape with a free p: `(= 5 (ite p 5 7))`
    // decides per branch (true / false) – the connection collapses it
    // to exactly `p`, not to a constant.
    let eq7 = m.mk_ite(p, i5, i7);
    let eq7 = m.mk_eq(i5, eq7);
    let out7 = m.ctx_simplify(eq7);
    assert_eq!(out7, p, "ite(p, 5=5, 5=7) connects to exactly p");
}

/// The pass is idempotent and fuel-bounded: re-running its result changes
/// nothing, and pathological inputs degrade to the identity (never to a
/// wrong answer).
#[test]
fn ctx_simplify_is_idempotent() {
    let mut m = TermManager::new();
    let mut t = m.mk_int(1);
    for k in 0..64u32 {
        let a = m.mk_int(i64::from(k));
        let b = m.mk_int(i64::from(k + 1));
        let c = m.mk_eq(a, b);
        let v = m.mk_int(i64::from(k));
        t = m.mk_ite(c, v, t);
    }
    let once = m.ctx_simplify(t);
    let twice = m.ctx_simplify(once);
    assert_eq!(once, twice, "the pass is idempotent on its own output");
}

/// A tiny deterministic LCG for the equivalence fuzzer (no external RNG
/// dependency; reproducible from the seed alone).
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Generate one random typed QF_LIA term over the fixed vocabulary
/// `x, y : Int`, `p, q : Bool`, biased toward the rule surfaces: ites with
/// constant branches, equalities and comparisons against constants.
fn gen_fuzz_term(m: &mut TermManager, rng: &mut Lcg, want_bool: bool, depth: u32) -> TermId {
    use num_bigint::BigInt;
    if depth == 0 {
        return if want_bool {
            match rng.below(4) {
                0 => m.mk_var("p", m.sorts.bool_sort),
                1 => m.mk_var("q", m.sorts.bool_sort),
                _ => m.mk_bool(rng.below(2) == 0),
            }
        } else {
            match rng.below(3) {
                0 => m.mk_var("x", m.sorts.int_sort),
                1 => m.mk_var("y", m.sorts.int_sort),
                _ => m.mk_int(BigInt::from(rng.below(8) as i64 - 3)),
            }
        };
    }
    if want_bool {
        match rng.below(11) {
            0 => m.mk_bool(true),
            1 => m.mk_bool(false),
            2 => m.mk_var("p", m.sorts.bool_sort),
            3 => {
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_eq(a, b)
            }
            4 => {
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_le(a, b)
            }
            5 => {
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_lt(a, b)
            }
            9 => {
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_gt(a, b)
            }
            10 => {
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_ge(a, b)
            }
            6 => {
                let a = gen_fuzz_term(m, rng, true, depth - 1);
                let b = gen_fuzz_term(m, rng, true, depth - 1);
                m.mk_and([a, b])
            }
            7 => {
                let a = gen_fuzz_term(m, rng, true, depth - 1);
                let b = gen_fuzz_term(m, rng, true, depth - 1);
                m.mk_or([a, b])
            }
            _ => {
                let a = gen_fuzz_term(m, rng, true, depth - 1);
                m.mk_not(a)
            }
        }
    } else {
        match rng.below(5) {
            0 | 1 => {
                // The ite-with-constant-branches surface (the solve
                // rules' home): constants and nested selects.
                let c = gen_fuzz_term(m, rng, true, depth - 1);
                let a = gen_fuzz_term(m, rng, false, depth - 1);
                let b = gen_fuzz_term(m, rng, false, depth - 1);
                m.mk_ite(c, a, b)
            }
            2 => m.mk_var("x", m.sorts.int_sort),
            3 => m.mk_var("y", m.sorts.int_sort),
            _ => m.mk_int(BigInt::from(rng.below(8) as i64 - 3)),
        }
    }
}

/// The fixed free-variable vocabulary of [`gen_fuzz_term`].
fn fuzz_vars(m: &mut TermManager) -> Vec<(TermId, Vec<TermId>)> {
    let bools = vec![m.mk_bool(true), m.mk_bool(false)];
    let xs: Vec<TermId> = (-1i64..=2)
        .map(|v| m.mk_int(num_bigint::BigInt::from(v)))
        .collect();
    vec![
        (m.mk_var("p", m.sorts.bool_sort), bools.clone()),
        (m.mk_var("q", m.sorts.bool_sort), bools),
        (m.mk_var("x", m.sorts.int_sort), xs.clone()),
        (m.mk_var("y", m.sorts.int_sort), xs),
    ]
}

/// Evaluate a closed QF_LIA Boolean by full substitution + bottom-up fold.
fn eval_closed(m: &mut TermManager, t: TermId) -> Option<bool> {
    let folded = m.simplify(t);
    match m.get(folded).map(|d| &d.kind) {
        Some(crate::ast::term::TermKind::True) => Some(true),
        Some(crate::ast::term::TermKind::False) => Some(false),
        _ => None,
    }
}

/// The solve rules' soundness canary: random QF_LIA terms through the
/// full pipeline (`simplify` + `ctx_simplify`) stay logically equivalent
/// to their inputs, checked by exhaustive enumeration over the small
/// variable domains.  A wrong `false` here is exactly the false-`unsat`
/// class (the `config_read_line/prp-1-31` member shape).
#[test]
fn solve_eq_rules_preserve_equivalence() {
    let mut failures = 0;
    for seed in 1..=30000u64 {
        let mut m = TermManager::new();
        let mut rng = Lcg(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
        let t = gen_fuzz_term(&mut m, &mut rng, true, 5);
        let bottom = m.simplify(t);
        let s = m.ctx_simplify(bottom);
        let vars = fuzz_vars(&mut m);
        // enumerate assignments
        let mut vals: Vec<(TermId, TermId)> = Vec::new();
        let mut ok = true;
        let n = vars.len();
        let mut idx = [0usize; 4];
        loop {
            vals.clear();
            for (i, (v, dom)) in vars.iter().enumerate() {
                let _ = i;
                vals.push((*v, dom[idx[vals.len()]]));
            }
            let map: rustc_hash::FxHashMap<TermId, TermId> = vals.iter().copied().collect();
            let et = m.substitute(t, &map);
            let es = m.substitute(s, &map);
            match (eval_closed(&mut m, et), eval_closed(&mut m, es)) {
                (Some(a), Some(b)) if a != b => {
                    ok = false;
                }
                (None, _) | (_, None) => {}
                _ => {}
            }
            if !ok {
                failures += 1;
                if failures <= 5 {
                    let printer = crate::smtlib::Printer::new(&m);
                    tracing::debug!("seed {seed}: BROKEN term = {}", printer.print_term(t));
                    tracing::debug!("  simplified = {}", printer.print_term(s));
                    let bad: Vec<_> = vals
                        .iter()
                        .map(|(v, c)| (printer.print_term(*v), printer.print_term(*c)))
                        .collect();
                    tracing::debug!("  assignment = {:?}", bad);
                }
                break;
            }
            // odometer increment
            let mut k = n - 1;
            loop {
                idx[k] += 1;
                if idx[k] < vars[k].1.len() {
                    break;
                }
                idx[k] = 0;
                if k == 0 {
                    k = usize::MAX; // done
                    break;
                }
                k -= 1;
            }
            if k == usize::MAX {
                break;
            }
        }
    }
    assert_eq!(failures, 0, "the solve rules broke equivalence");
}

// ======== guard-equality solve rules (`solve_eqs` family) ========
//
// z3 `bool_rewriter`'s ite-eq rule set ported into the simplifier
// harness (see `eq_ite_rules`): every test below pins a rule (or a bug
// this port actually had) in isolation.

/// R2 – the then-branch cannot produce `v`: the equality moves down the
/// chain accumulating `¬c`, and the extracted guard meets the default's
/// equality inside the SAME conjunction: `(= 5 (ite (= x 5) 3 x))` is
/// refuted by pure value reasoning (x=5 selects 3; x≠5 selects x≠5).
#[test]
fn solve_eq_r2_guard_meets_default_and_refutes() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let five = m.mk_int(5);
    let three = m.mk_int(3);
    let c = m.mk_eq(five, x);
    let sel = m.mk_ite(c, three, x);
    let goal = m.mk_eq(sel, five);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    assert_eq!(
        out, m.false_id,
        "the self-referential priority select is unsat and must fold to false"
    );
}

/// R2 chains down a nested select: every guard level is extracted and
/// the default equality refutes the last one.
#[test]
fn solve_eq_r2_descends_nested_selects() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let three = m.mk_int(3);
    let five = m.mk_int(5);
    let seven = m.mk_int(7);
    let nine = m.mk_int(9);
    let c_inner = m.mk_eq(five, x);
    let inner = m.mk_ite(c_inner, nine, x);
    let c_outer = m.mk_eq(three, x);
    let sel = m.mk_ite(c_outer, seven, inner);
    let goal = m.mk_eq(sel, five);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    assert_eq!(
        out, m.false_id,
        "all selections refute: 7, 9, and the default x are all ≠ 5 when their guards hold"
    );
}

/// R3 – the then-branch EQUALS `v`: `(= 5 (ite (= x 5) 5 7))` connects
/// to exactly the guard `(= x 5)` (z3's `(or (= e v) c)` with the
/// constant branch decided).
#[test]
fn solve_eq_r3_connects_to_the_guard() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let five = m.mk_int(5);
    let seven = m.mk_int(7);
    let c = m.mk_eq(five, x);
    let sel = m.mk_ite(c, five, seven);
    let goal = m.mk_eq(sel, five);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    assert_eq!(out, c, "(= 5 (ite (= x 5) 5 7)) is exactly (= x 5)");
}

/// R6's frame carried the wrong else-side in the first port (the t-side
/// was solved twice and the else-branch silently dropped – `(= 0 (ite c
/// x (ite p 4 -3)))` under c=false, p=true must NOT fold to `(= 0 x)`).
/// Pinned as an equivalence at the exposing assignment.
#[test]
fn solve_eq_r6_keeps_the_else_side() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let p = m.mk_var("p", m.sorts.bool_sort);
    let zero = m.mk_int(0);
    let four = m.mk_int(4);
    let minus3 = m.mk_int(-3);
    // c = (<= y x); at y=1, x=0: c is false, so the select takes the
    // else (ite p 4 -3) = 4 at p=true: (= 0 4) is FALSE – the original
    // term is (not ... (= 0 sel)) = true there.  A fold to (= 0 x)
    // gives (not (= 0 0)) = false: the wrong answer.
    let c = m.mk_le(y, x);
    let inner = m.mk_ite(p, four, minus3);
    let sel = m.mk_ite(c, x, inner);
    let eq = m.mk_eq(zero, sel);
    let goal = m.mk_not(eq);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);

    // Evaluate both at (p=true, q=true, x=0, y=1): equal truths.
    let eval = |tm: &mut TermManager, t: TermId| -> bool {
        let map: rustc_hash::FxHashMap<TermId, TermId> =
            [(p, tm.mk_bool(true)), (x, tm.mk_int(0)), (y, tm.mk_int(1))]
                .into_iter()
                .collect();
        let closed = tm.substitute(t, &map);
        let folded = tm.simplify(closed);
        matches!(
            tm.get(folded).map(|d| &d.kind),
            Some(crate::ast::term::TermKind::True)
        )
    };
    assert_eq!(
        eval(&mut m, goal),
        eval(&mut m, out),
        "R6 must keep the else side"
    );
    // And the exposing assignment itself: the original is TRUE there.
    assert!(eval(&mut m, goal));
}

/// R7 – every leaf of the ite is a value distinct from `v`: the
/// equality is false outright.
#[test]
fn solve_eq_r7_all_leaves_distinct_refutes() {
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let q = m.mk_var("q", m.sorts.bool_sort);
    let five = m.mk_int(5);
    let six = m.mk_int(6);
    let seven = m.mk_int(7);
    let eight = m.mk_int(8);
    let inner = m.mk_ite(q, seven, eight);
    let sel = m.mk_ite(p, six, inner);
    let goal = m.mk_eq(sel, five);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    assert_eq!(out, m.false_id, "6, 7, 8 are all ≠ 5");
}

/// The comparison distribution (z3 `arith_rewriter`'s ite rule): a
/// numeral branch decides against the bound and the comparison moves
/// over the guard instead of nesting under it.
#[test]
fn cmp_ite_rule_distributes_over_the_guard() {
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let x = m.mk_var("x", m.sorts.int_sort);
    let four = m.mk_int(4);
    let three = m.mk_int(3);
    let sel = m.mk_ite(p, four, x);
    let goal = m.mk_le(sel, three);
    let bottom = m.simplify(goal);
    // 4 > 3, so the then-path is excluded: (and ¬p (<= x 3)).
    let np = m.mk_not(p);
    let rest = m.mk_le(x, three);
    let expected = m.mk_and([np, rest]);
    let expected = m.simplify(expected);
    assert_eq!(
        bottom, expected,
        "4 ≤ 3 is false: the guard must be negated"
    );
}

/// The pre-existing ctx leak this port exposed (a live false-simplify
/// on main): `ctx_and`'s unwind restored overwritten entries but never
/// REMOVED fresh ones, so the Or arm's second disjunct walked under the
/// first disjunct's interior context – `(or (and p q) p)` became
/// `true` (with p false the goal is false).
#[test]
fn ctx_and_unwind_removes_fresh_entries() {
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let q = m.mk_var("q", m.sorts.bool_sort);
    let and = m.mk_and([p, q]);
    let goal = m.mk_or([and, p]);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    // Not a tautology: with p=false the disjunction is false.  The
    // correct normal form keeps both disjuncts.
    let inner = m.mk_and([p, q]);
    let kept = m.mk_or([inner, p]);
    assert_eq!(
        out, kept,
        "a sibling disjunct must not walk under the and's leaked context"
    );
}

/// The nec-smt member shape end-to-end: a satisfiable goal whose
/// select-chain must NOT be folded to `false` (the wrong-`unsat` class
/// the equivalence fuzzer caught in the first port: z3 answers `sat`
/// on the corpus member this mirrors).
#[test]
fn solve_rules_do_not_refute_satisfiable_selects() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let five = m.mk_int(5);
    // (= 5 (ite (= x 5) 5 x)): x=5 selects 5 – satisfiable, and in
    // fact equivalent to (= x 5).
    let c = m.mk_eq(five, x);
    let sel = m.mk_ite(c, five, x);
    let goal = m.mk_eq(sel, five);
    let bottom = m.simplify(goal);
    let out = m.ctx_simplify(bottom);
    assert_ne!(out, m.false_id, "the goal is satisfiable at x=5");
    assert_eq!(out, c, "it is exactly (= x 5)");
}

/// The share-for-printing TOPOLOGICAL tie-break: saturating tree sizes
/// TIE at `usize::MAX` for every huge compound, and a size-only sort can
/// then place a parent BEFORE its saturated child – the child is not yet
/// named when the parent's RHS is rebuilt, so it inlines (and its whole
/// subtree with it).  On the nec-smt large members that inflated the
/// printed mass to 376 M nodes; the post-order tie-break keeps the
/// candidate order strictly children-first, and the printed text
/// DAG-linear.  Pinned with a chain whose sizes all saturate.
#[test]
fn share_for_printing_tie_break_keeps_children_first() {
    let mut m = TermManager::new();
    let p = m.mk_var("p", m.sorts.bool_sort);
    let zero = m.mk_int(0);
    let one = m.mk_int(1);
    // The doubling chain (the shape of the existing bound test): every
    // level is referenced twice (refs = 2) and every subtree size
    // DOUBLES, so past ~64 levels all sizes saturate and parent and
    // child tie at `usize::MAX` – only the post-order index keeps the
    // candidate order children-first.
    let mut t = m.mk_ite(p, zero, one);
    for _ in 0..70 {
        t = m.mk_add([t, t]);
    }
    let (bindings, _body) = m.share_for_printing(t);
    assert!(
        bindings.len() >= 70,
        "every spine level is a shared compound and must bind (got {})",
        bindings.len()
    );
    // The linearity pin: each binding's RHS may inline at most its own
    // non-shared children (constants), so the longest RHS text stays in
    // the tens of characters – never an inlined subtree.
    let printer = crate::smtlib::Printer::new(&m);
    for (name, rhs) in bindings.iter() {
        let text = printer.print_term(*rhs);
        assert!(
            text.len() < 256,
            "binding {name} inlines a subtree ({} chars) – the tie-break failed",
            text.len()
        );
    }
}

/// The ctx walk's RECURSION budget: the walk's depth is not the input's
/// term depth (the Eq arm's solve expands a shallow chain into a deep
/// and/or form and re-enters on it), so a ≤512-deep input can recurse
/// thousands of levels.  Past the budget the walk returns nodes
/// unchanged – never an overflow.  Pinned on a 1 MiB stack, which the
/// unbudgeted walk would overflow well before the budget itself trips
/// on the main stack.
#[test]
fn ctx_simplify_recursion_budget_returns_instead_of_overflowing() {
    let build_and_walk = || {
        let mut m = TermManager::new();
        let x = m.mk_var("x", m.sorts.int_sort);
        let five = m.mk_int(5);
        // 400 nested selects – under the 512 entry gate, but the solve
        // of the outer equality expands into a 400-deep and/or chain
        // that the walk re-enters level by level.
        let mut sel = x;
        for k in 0..400 {
            let ki = m.mk_int(k);
            let guard = m.mk_eq(ki, x);
            sel = m.mk_ite(guard, ki, sel);
        }
        let goal = m.mk_eq(sel, five);
        let bottom = m.simplify(goal);
        // Must RETURN (any result) – the regression is the overflow.
        let _out = m.ctx_simplify(bottom);
    };
    let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        crate::ast::manager::query::tests::run_on_1mib_stack(build_and_walk)
    }))
    .is_ok();
    // An overflow aborts the process (not a panic) – this assertion
    // only ever runs if the walk returned; its value is that the test
    // EXISTS on the small stack where the regression reproduced.
    assert!(ok);
}

#[test]
fn substitute_reaches_the_children_of_an_ff_operator() {
    // (ff.add x (ff.const 3)) under [x := ff.const 5]: the children of an
    // FF operator are substituted like every other operator's – the sum
    // folds to (ff.const 8), and never stays a sum still naming `x`.
    let mut m = TermManager::new();
    let sort = m
        .sorts
        .finite_field(num_bigint::BigUint::from(7u32))
        .expect("7 is prime");
    let crate::sort::SortKind::FiniteField(field) = m.sorts.get(sort).expect("field sort").kind
    else {
        unreachable!("finite_field interns a FiniteField sort");
    };
    let x = m.mk_var("x", sort);
    let three = m
        .mk_ff_const(field, num_bigint::BigInt::from(3))
        .expect("well-sorted");
    let five = m
        .mk_ff_const(field, num_bigint::BigInt::from(5))
        .expect("well-sorted");
    let sum = m.mk_ff_add([x, three]).expect("one field");
    let product = m.mk_ff_mul([x, three]).expect("one field");
    let neg = m.mk_ff_neg(x).expect("field-sorted");

    let mut subst = FxHashMap::default();
    subst.insert(x, five);
    for (term, name) in [(sum, "ff.add"), (product, "ff.mul"), (neg, "ff.neg")] {
        let result = m.substitute(term, &subst);
        assert!(
            !m.free_vars(result).contains(&x),
            "{name}: x survives the substitution: {:?}",
            m.get(result).map(|t| &t.kind)
        );
    }
    let eight = m
        .mk_ff_const(field, num_bigint::BigInt::from(8))
        .expect("well-sorted");
    assert_eq!(
        m.substitute(sum, &subst),
        eight,
        "ff.add of constants folds"
    );
}
