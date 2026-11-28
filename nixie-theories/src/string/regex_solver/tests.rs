//! `tests`: tests for `regex_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The stack the small-stack regressions below run on: a scaled-down model
/// of an embedder's worker thread.
///
/// This constant and [`DEEP_NESTING`] are scaled **together**, and only
/// their ratio -- about 21 bytes of stack per nesting level -- decides what
/// those tests detect. A recursive walk needs tens of bytes per frame at
/// the very least, so it still overflows; an iterative one uses O(1) native
/// stack, so it still returns. Never raise one without the other.
const WORKER_STACK: usize = 1 << 17;

/// Nesting depth paired with [`WORKER_STACK`].
const DEEP_NESTING: usize = 12_500;

/// Build `Optional(Optional(... Char(c) ...))` nested `depth` levels deep.
fn nested_optionals(depth: usize, c: char) -> Regex {
    let mut regex = Regex::Char(c);
    for _ in 0..depth {
        regex = Regex::Optional(Box::new(regex));
    }
    regex
}

#[test]
fn test_length_bounds_deeply_nested_small_stack() {
    // `regex_length_bounds` returns `Option`, whose `None` means "no bound
    // known" -- a depth cap would silently loosen a length constraint
    // instead of reporting a problem, so it uses an explicit stack. Run on
    // a deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    // Dropping the regex afterwards exercises the iterative `Drop`.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let solver = RegexSolver::new(RegexSolverConfig::default());
            let regex = nested_optionals(DEEP_NESTING, 'a');
            assert_eq!(solver.regex_length_bounds(&regex), Some((0, Some(1))));

            let concat = Regex::Concat(vec![regex, Regex::Char('b')]);
            assert_eq!(solver.regex_length_bounds(&concat), Some((1, Some(2))));
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deeply nested regex must not overflow a 128 KiB stack");
}

#[test]
fn test_length_bounds_empty_language_and_union() {
    // Semantic pins for the rewritten fold: `Empty` has no bounds and
    // poisons a concatenation, while a union skips its unbounded branches.
    let solver = RegexSolver::new(RegexSolverConfig::default());
    assert_eq!(solver.regex_length_bounds(&Regex::Empty), None);
    assert_eq!(
        solver.regex_length_bounds(&Regex::Concat(vec![Regex::Char('a'), Regex::Empty])),
        None
    );
    assert_eq!(
        solver.regex_length_bounds(&Regex::Union(vec![Regex::Empty, Regex::Empty])),
        None
    );
    assert_eq!(
        solver.regex_length_bounds(&Regex::Union(vec![
            Regex::Char('a'),
            Regex::Concat(vec![Regex::Char('a'), Regex::Char('b')]),
        ])),
        Some((1, Some(2)))
    );
}

#[test]
fn test_membership_reports_exhausted_budget_as_error() {
    // The backtracking membership procedure keeps an honest search budget:
    // when it runs out it returns `Err`, never a `false` that the caller
    // could not tell apart from a genuine "not a member".
    let mut solver = RegexSolver::new(RegexSolverConfig::default());
    let deep = nested_optionals(MAX_REGEX_SEARCH_DEPTH + 10, 'a');
    let result = solver.test_membership("a", &deep);
    match result {
        Err(message) => assert!(message.contains("maximum search depth")),
        Ok(value) => panic!("expected a budget error, got Ok({})", value),
    }
}

#[test]
fn test_membership_within_budget_is_still_exact() {
    // Just under the budget the answer must be the real one.
    let mut solver = RegexSolver::new(RegexSolverConfig::default());
    let shallow = nested_optionals(8, 'a');
    assert_eq!(solver.test_membership("a", &shallow), Ok(true));
    assert_eq!(solver.test_membership("b", &shallow), Ok(false));
}

#[test]
fn test_deeply_nested_regex_drop_small_stack() {
    // Compiler-generated drop glue recurses once per level; the explicit
    // `Drop` dismantles the tree with a worklist instead.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let regex = Regex::Union(vec![
                nested_optionals(DEEP_NESTING, 'a'),
                Regex::Star(Box::new(nested_optionals(DEEP_NESTING, 'b'))),
            ]);
            drop(regex);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("dropping a deeply nested regex must not overflow a 128 KiB stack");
}

#[test]
fn test_deep_clone_eq_and_drop_small_stack() {
    // The derived recursive `Clone`/`PartialEq` were the last remaining
    // native-stack walks over this type once `Drop` was made iterative;
    // both would overflow on a regex deep enough to build. Run on a
    // deliberately small (128 KiB) stack: a stack overflow aborts the
    // process, so "the thread returned at all" is part of the assertion.
    let handle = std::thread::Builder::new()
        .stack_size(WORKER_STACK)
        .spawn(|| {
            let regex = nested_optionals(DEEP_NESTING, 'a');
            let cloned = regex.clone();

            assert_eq!(regex, cloned);

            drop(regex);
            drop(cloned);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle.join().expect(
        "cloning, comparing and dropping a deeply nested regex must not overflow a 128 KiB stack",
    );
}

#[test]
fn test_solver_creation() {
    let config = RegexSolverConfig::default();
    let solver = RegexSolver::new(config);
    assert_eq!(solver.stats.constraints_solved, 0);
}

#[test]
fn test_epsilon_membership() {
    let config = RegexSolverConfig::default();
    let mut solver = RegexSolver::new(config);

    let result = solver
        .test_membership("", &Regex::Epsilon)
        .expect("regex compilation failed");
    assert!(result);

    let result2 = solver
        .test_membership("a", &Regex::Epsilon)
        .expect("regex compilation failed");
    assert!(!result2);
}

#[test]
fn test_char_membership() {
    let config = RegexSolverConfig::default();
    let mut solver = RegexSolver::new(config);

    let regex = Regex::Char('a');
    assert!(
        solver
            .test_membership("a", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("b", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("aa", &regex)
            .expect("regex compilation failed")
    );
}

#[test]
fn test_union_membership() {
    let config = RegexSolverConfig::default();
    let mut solver = RegexSolver::new(config);

    let regex = Regex::Union(vec![Regex::Char('a'), Regex::Char('b')]);

    assert!(
        solver
            .test_membership("a", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        solver
            .test_membership("b", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("c", &regex)
            .expect("regex compilation failed")
    );
}

#[test]
fn test_concat_membership() {
    let config = RegexSolverConfig::default();
    let mut solver = RegexSolver::new(config);

    let regex = Regex::Concat(vec![Regex::Char('a'), Regex::Char('b')]);

    assert!(
        solver
            .test_membership("ab", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("a", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("ba", &regex)
            .expect("regex compilation failed")
    );
}

#[test]
fn test_star_membership() {
    let config = RegexSolverConfig::default();
    let mut solver = RegexSolver::new(config);

    let regex = Regex::Star(Box::new(Regex::Char('a')));

    assert!(
        solver
            .test_membership("", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        solver
            .test_membership("a", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        solver
            .test_membership("aa", &regex)
            .expect("regex compilation failed")
    );
    assert!(
        !solver
            .test_membership("ab", &regex)
            .expect("regex compilation failed")
    );
}

#[test]
fn test_length_bounds_epsilon() {
    let solver = RegexSolver::new(RegexSolverConfig::default());

    let bounds = solver.regex_length_bounds(&Regex::Epsilon);
    assert_eq!(bounds, Some((0, Some(0))));
}

#[test]
fn test_length_bounds_char() {
    let solver = RegexSolver::new(RegexSolverConfig::default());

    let bounds = solver.regex_length_bounds(&Regex::Char('a'));
    assert_eq!(bounds, Some((1, Some(1))));
}

#[test]
fn test_length_bounds_concat() {
    let solver = RegexSolver::new(RegexSolverConfig::default());

    let regex = Regex::Concat(vec![Regex::Char('a'), Regex::Char('b'), Regex::Char('c')]);
    let bounds = solver.regex_length_bounds(&regex);
    assert_eq!(bounds, Some((3, Some(3))));
}

#[test]
fn test_length_bounds_star() {
    let solver = RegexSolver::new(RegexSolverConfig::default());

    let regex = Regex::Star(Box::new(Regex::Char('a')));
    let bounds = solver.regex_length_bounds(&regex);
    assert_eq!(bounds, Some((0, None)));
}

#[test]
fn test_add_constraint() {
    let mut solver = RegexSolver::new(RegexSolverConfig::default());

    solver.add_constraint(StringConstraint::InRegex {
        var: 0,
        regex: Regex::Char('a'),
    });

    assert_eq!(solver.constraints.get(&0).map(|v| v.len()), Some(1));
}

#[test]
fn test_reset() {
    let mut solver = RegexSolver::new(RegexSolverConfig::default());

    solver.add_constraint(StringConstraint::InRegex {
        var: 0,
        regex: Regex::Char('a'),
    });

    solver.reset();

    assert!(solver.constraints.is_empty());
    assert!(solver.length_bounds.is_empty());
}
