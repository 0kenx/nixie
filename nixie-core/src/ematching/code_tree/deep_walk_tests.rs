//! `deep_walk_tests`: tests for `code_tree`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;
use crate::ematching::pattern::{PatternCompiler, PatternConfig};

#[test]
fn test_shallow_pattern_still_compiles_and_matches() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let pattern_term = manager.mk_apply("f", [x], int_sort);
    let a = manager.mk_var("a", int_sort);
    let target = manager.mk_apply("f", [a], int_sort);

    let x_name = manager.intern_str("x");
    let mut compiler = PatternCompiler::new(PatternConfig::default());
    let pattern = compiler
        .compile(pattern_term, &[(x_name, int_sort)], &manager)
        .expect("pattern compiles");

    let mut builder = CodeTreeBuilder::new();
    let tree = builder
        .compile(&pattern, &manager)
        .expect("code tree compiles");
    let bindings = tree
        .execute(target, &manager)
        .expect("execution should succeed")
        .expect("pattern must match");
    assert_eq!(bindings, vec![a]);
}

#[test]
fn test_deep_pattern_is_rejected_honestly() {
    // Beyond the compile-depth limit the compiler reports an error; it
    // never emits a truncated instruction stream that would match the
    // wrong terms.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let mut term = x;
            for _ in 0..(MAX_PATTERN_COMPILE_DEPTH + 10) {
                term = manager.mk_apply("f", [term], int_sort);
            }

            let x_name = manager.intern_str("x");
            let mut compiler = PatternCompiler::new(PatternConfig {
                max_depth: usize::MAX,
                ..PatternConfig::default()
            });
            let pattern = compiler
                .compile(term, &[(x_name, int_sort)], &manager)
                .expect("pattern compiles");

            let mut builder = CodeTreeBuilder::new();
            builder.compile(&pattern, &manager).is_err()
        })
        .expect("thread spawn should succeed");

    assert!(handle.join().expect("compilation must not overflow"));
}
