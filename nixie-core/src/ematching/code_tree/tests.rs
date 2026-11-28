//! `tests`: tests for `code_tree`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;
use crate::ematching::pattern::{PatternCompiler, PatternConfig};

fn setup() -> TermManager {
    TermManager::new()
}

#[test]
fn test_code_tree_builder_creation() {
    let builder = CodeTreeBuilder::new();
    assert_eq!(builder.instructions.len(), 0);
    assert_eq!(builder.num_vars, 0);
}

#[test]
fn test_term_kind_discriminant() {
    let manager = setup();
    let t_true = manager.mk_true();
    let t_false = manager.mk_false();

    let term_true = manager.get(t_true).expect("key should exist in map");
    let term_false = manager.get(t_false).expect("key should exist in map");

    assert_eq!(
        TermKindDiscriminant::from_term(term_true),
        TermKindDiscriminant::True
    );
    assert_eq!(
        TermKindDiscriminant::from_term(term_false),
        TermKindDiscriminant::False
    );
}

#[test]
fn test_compile_simple_pattern() {
    let mut manager = setup();
    let mut pattern_compiler = PatternCompiler::new(PatternConfig::default());
    let mut builder = CodeTreeBuilder::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    let pattern = pattern_compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");
    let code_tree = builder
        .compile(&pattern, &manager)
        .expect("test operation should succeed");

    assert!(!code_tree.instructions.is_empty());
    assert_eq!(code_tree.num_vars, 1);
}

#[test]
fn test_instruction_kinds() {
    let bind = Instruction {
        kind: InstructionKind::Bind {
            var_idx: 0,
            sort: SortId(0),
        },
        next: Some(1),
        alt: None,
    };

    assert!(matches!(bind.kind, InstructionKind::Bind { .. }));
    assert_eq!(bind.next, Some(1));
}

// ======== TODO-939: Choice backtracking regression tests ========
//
// Before the fix, `execute_from` inspected only the *single* instruction
// at a Choice's first branch and returned `Ok(None)` for anything other
// than an immediate `Yield`/`Halt`, so a legitimate first-branch match
// that required more than one instruction was silently dropped.

fn instr(kind: InstructionKind, next: Option<usize>) -> Instruction {
    Instruction {
        kind,
        next,
        alt: None,
    }
}

#[test]
fn test_choice_explores_multi_instruction_first_branch() {
    // Term is an equality; the first branch requires (Compare Eq -> Yield),
    // i.e. more than a single immediate Yield. The old stub dropped it.
    let mut manager = setup();
    let s = manager.sorts.int_sort;
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let eq = manager.mk_eq(a, b);

    let instructions = vec![
        instr(
            InstructionKind::Choice {
                first: 1,
                second: 3,
            },
            None,
        ),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Eq,
            },
            Some(2),
        ),
        instr(InstructionKind::Yield { pattern_id: 0 }, None),
        instr(InstructionKind::Halt, None),
    ];
    let tree = CodeTree {
        root: 0,
        instructions,
        num_vars: 0,
    };

    let result = tree.execute(eq, &manager).expect("execute must not error");
    assert!(
        result.is_some(),
        "Choice first branch (Compare Eq -> Yield) must be explored and match"
    );
}

#[test]
fn test_choice_falls_through_to_second_branch() {
    // First branch requires Lt (fails on an Eq term); the second branch
    // requires Eq (succeeds). Real backtracking must reach the second.
    let mut manager = setup();
    let s = manager.sorts.int_sort;
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let eq = manager.mk_eq(a, b);

    let instructions = vec![
        instr(
            InstructionKind::Choice {
                first: 1,
                second: 3,
            },
            None,
        ),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Lt,
            },
            Some(2),
        ),
        instr(InstructionKind::Yield { pattern_id: 0 }, None),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Eq,
            },
            Some(4),
        ),
        instr(InstructionKind::Yield { pattern_id: 1 }, None),
    ];
    let tree = CodeTree {
        root: 0,
        instructions,
        num_vars: 0,
    };

    let result = tree.execute(eq, &manager).expect("execute must not error");
    assert!(
        result.is_some(),
        "second Choice branch must match after the first fails"
    );
}

#[test]
fn test_choice_both_branches_fail() {
    // Neither branch matches an Eq term.
    let mut manager = setup();
    let s = manager.sorts.int_sort;
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let eq = manager.mk_eq(a, b);

    let instructions = vec![
        instr(
            InstructionKind::Choice {
                first: 1,
                second: 3,
            },
            None,
        ),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Lt,
            },
            Some(2),
        ),
        instr(InstructionKind::Yield { pattern_id: 0 }, None),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Gt,
            },
            Some(4),
        ),
        instr(InstructionKind::Yield { pattern_id: 1 }, None),
    ];
    let tree = CodeTree {
        root: 0,
        instructions,
        num_vars: 0,
    };

    let result = tree.execute(eq, &manager).expect("execute must not error");
    assert!(result.is_none(), "no branch matches, expected no match");
}

#[test]
fn test_choice_bindings_are_isolated_between_branches() {
    // The first branch descends to the lhs and binds var 0 to `a`, then
    // fails (Compare Lt on the parent Eq). The second branch descends to
    // the rhs and binds var 0 to `b`. If register state were shared, the
    // second branch's Bind would see var 0 already bound to `a` and fail
    // on the inconsistent binding; with proper per-choice isolation it
    // binds `b` and yields `[b]`.
    let mut manager = setup();
    let s = manager.sorts.int_sort;
    let a = manager.mk_var("a", s);
    let b = manager.mk_var("b", s);
    let eq = manager.mk_eq(a, b);

    let instructions = vec![
        instr(
            InstructionKind::Choice {
                first: 1,
                second: 5,
            },
            None,
        ),
        // First branch: lhs -> bind v0=a -> ascend -> Compare Lt (fails).
        instr(InstructionKind::DescendChild { child_idx: 0 }, Some(2)),
        instr(
            InstructionKind::Bind {
                var_idx: 0,
                sort: s,
            },
            Some(3),
        ),
        instr(InstructionKind::Ascend, Some(4)),
        instr(
            InstructionKind::Compare {
                expected: TermKindDiscriminant::Lt,
            },
            None,
        ),
        // Second branch: rhs -> bind v0=b -> ascend -> yield.
        instr(InstructionKind::DescendChild { child_idx: 1 }, Some(6)),
        instr(
            InstructionKind::Bind {
                var_idx: 0,
                sort: s,
            },
            Some(7),
        ),
        instr(InstructionKind::Ascend, Some(8)),
        instr(InstructionKind::Yield { pattern_id: 0 }, None),
    ];
    let tree = CodeTree {
        root: 0,
        instructions,
        num_vars: 1,
    };

    let result = tree
        .execute(eq, &manager)
        .expect("execute must not error")
        .expect("second branch must produce a match");
    assert_eq!(
        result,
        vec![b],
        "second branch must bind var 0 to b, unaffected by the first branch"
    );
}
