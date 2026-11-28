//! `tests`: tests for `basic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// Regression tests for: "Recursive term printers lack an explicit
// depth cap" – `write_term` must degrade gracefully (truncate) past
// `MAX_PRINT_DEPTH` instead of recursing without bound. Superseded the
// original (default-thread-only) version of this test with one that
// additionally constrains the stack, per this session's general
// regression-test requirement (see `run_on_1mib_stack` below).

/// Run `f` to completion on a dedicated thread with a 1 MiB stack --
/// deliberately far smaller than the default (several-MiB) main-thread
/// stack -- and return whatever it returns. Mirrors
/// `ast/manager/query/tests.rs`'s `run_on_1mib_stack`: a stack overflow
/// aborts the whole process rather than failing a single test
/// gracefully, so for the deep-nesting test below, the call *returning
/// at all* is itself part of what is being asserted.
fn run_on_1mib_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .expect("spawning the constrained-stack test thread should succeed")
        .join()
        .expect("the constrained-stack thread must not panic")
}

#[test]
fn write_term_truncates_on_a_constrained_stack_without_overflowing() {
    // Regression pin for the measurement in `MAX_PRINT_DEPTH`'s doc
    // comment: on a 1 MiB stack, unguarded `write_term`-shaped native
    // recursion crashes somewhere around depth 4,000 (measured: 3,999
    // survives / 4,000 crashes in this workspace's `dev` profile;
    // 4,414 / 4,415 in `release`). This builds a chain twice that deep
    // and confirms `MAX_PRINT_DEPTH = 2000` still truncates cleanly,
    // without overflowing, even on a stack far smaller than a default
    // thread's -- not just on whatever generous stack the default test
    // thread happens to have (see the removed, now-superseded
    // `write_term_truncates_past_max_print_depth_instead_of_overflowing_stack`
    // above, which only ever ran on the default thread).
    const DEPTH: usize = 8_000;

    let printed = run_on_1mib_stack(|| {
        let mut manager = TermManager::new();
        let bool_sort = manager.sorts.bool_sort;
        let mut term = manager.mk_true();
        for _ in 0..DEPTH {
            term = manager.intern(TermKind::Not(term), bool_sort);
        }
        let printer = Printer::new(&manager);
        printer.print_term(term)
    });

    assert!(
        printed.contains("..."),
        "expected a truncation marker once MAX_PRINT_DEPTH is exceeded, got a string of len {}",
        printed.len()
    );
}

#[test]
fn write_term_prints_normal_depth_terms_without_truncation() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let y = manager.mk_var("y", manager.sorts.bool_sort);
    let and = manager.mk_and([x, y]);

    let printer = Printer::new(&manager);
    let printed = printer.print_term(and);
    assert_eq!(printed, "(and x y)");
    assert!(!printed.contains("..."));
}

#[test]
fn write_term_depth_counter_resets_between_independent_calls() {
    // The depth counter must not leak across independent top-level
    // `write_term` calls on the same `Printer` – verified by printing
    // a normal term successfully more than once in a row.
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let not_x = manager.mk_not(x);

    let printer = Printer::new(&manager);
    assert_eq!(printer.print_term(not_x), "(not x)");
    assert_eq!(printer.print_term(not_x), "(not x)");
}

/// The SMT-LIB Unicode Strings operators that gained a term kind print
/// back under their standard names, so a printed term re-parses.
#[test]
fn string_theory_operators_print_under_their_smtlib_names() {
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", string_sort);
    let y = manager.mk_var("y", string_sort);
    let n = manager.mk_var("n", int_sort);
    let re = manager.mk_str_to_re(x);

    let cases = [
        (manager.mk_str_lt(x, y), "(str.< x y)"),
        (manager.mk_str_le(x, y), "(str.<= x y)"),
        (manager.mk_str_to_code(x), "(str.to_code x)"),
        (manager.mk_str_from_code(n), "(str.from_code n)"),
        (
            manager.mk_str_replace_re(x, re, y),
            "(str.replace_re x (str.to_re x) y)",
        ),
        (
            manager.mk_str_replace_re_all(x, re, y),
            "(str.replace_re_all x (str.to_re x) y)",
        ),
    ];

    let printer = Printer::new(&manager);
    for (term, expected) in cases {
        assert_eq!(printer.print_term(term), expected);
    }
}

/// `TermManager` and `SortManager` own *separate* string interners, so a
/// `Spur` minted by one is meaningless to the other: resolving a datatype
/// or parametric sort name (both interned by `SortManager`) through the
/// term manager's interner yields whatever unrelated string happens to sit
/// at that index – or panics with an out-of-range index when the term
/// interner is shorter. This pins the sort names to the sort manager's
/// interner, with the two interners deliberately driven out of sync first
/// so a crossed resolution cannot accidentally agree.
#[test]
fn datatype_and_parametric_sort_names_resolve_through_the_sort_interner() {
    let mut manager = TermManager::new();

    // Drive the *term* interner's keys out of alignment with the sort
    // interner's: whatever key the sort names get, the term interner holds
    // a different string there.
    for decoy in ["term_side_zero", "term_side_one", "term_side_two"] {
        let _ = manager.intern_str(decoy);
    }

    let colour = manager.sorts.mk_datatype_sort("Colour");
    manager.sorts.declare_parametric_sort("List", 1);
    let int_sort = manager.sorts.int_sort;
    let list_int = manager
        .sorts
        .instantiate_parametric_sort("List", &[int_sort])
        .expect("List/1 was just declared, so instantiating it must succeed");
    let elem = manager.sorts.mk_sort_parameter("Elem");

    let printer = Printer::new(&manager);
    assert_eq!(printer.print_sort(colour), "Colour");
    assert_eq!(printer.print_sort(list_int), "(List Int)");
    assert_eq!(printer.print_sort(elem), "Elem");
}

/// The narrower half of the same bug: with *nothing* interned term-side,
/// crossing the interners indexed past the end of the term manager's
/// string table and panicked rather than merely printing the wrong name.
#[test]
fn sort_names_print_when_the_term_interner_is_empty() {
    let mut manager = TermManager::new();
    let tree = manager.sorts.mk_datatype_sort("Tree");
    let printer = Printer::new(&manager);
    assert_eq!(printer.print_sort(tree), "Tree");
}

/// An *uninterpreted* sort's name, by contrast, really is term-interned
/// (`Parser::parse_sort` and `TermManager::reglan_sort` both mint it with
/// `TermManager::intern_str`), so it must keep resolving there. Pinned so
/// the fix above is not over-applied to this arm.
#[test]
fn uninterpreted_sort_names_resolve_through_the_term_interner() {
    let mut manager = TermManager::new();
    // Decoys on the sort side this time, to unalign the interners the
    // other way round.
    for decoy in ["sort_side_zero", "sort_side_one"] {
        let _ = manager.sorts.intern_str(decoy);
    }
    let spur = manager.intern_str("MyUninterpretedSort");
    let sort = manager.sorts.intern(SortKind::Uninterpreted(spur));

    let printer = Printer::new(&manager);
    assert_eq!(printer.print_sort(sort), "MyUninterpretedSort");
}
