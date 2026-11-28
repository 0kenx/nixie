//! `tests`: tests for `quantifier_code_tree`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::interner::{Key, Rodeo};

fn setup_term_manager() -> (TermManager, Rodeo) {
    (
        TermManager::new(),
        Rodeo::with_hasher(nixie_core::interner::FxBuildHasherDbg::default()),
    )
}

#[test]
fn test_compile_term_deep_pattern_small_stack() {
    // `compile_term` used to recurse once per nesting level of a
    // caller-supplied pattern, and it returns nothing -- there is no
    // channel on which a depth cap could report that the tail of a pattern
    // was never compiled, and a half-compiled pattern matches terms it must
    // not. Run on a deliberately small (128 KiB) stack: a stack overflow
    // aborts the process, so "the thread returned at all" is part of the
    // assertion. The stack size and `depth` are scaled together and only
    // their ratio (~21 bytes per level) matters -- never raise one without
    // the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let depth = 6_250;
            let mut tm = TermManager::new();
            let int_sort = tm.sorts.int_sort;

            let x = tm.mk_var("x", int_sort);
            let mut term = x;
            for _ in 0..depth {
                term = tm.mk_apply("f", [term], int_sort);
            }

            let mut var_mapping = FxHashMap::default();
            let name = match &tm.get(x).expect("the variable term must exist").kind {
                TermKind::Var(name) => *name,
                other => panic!("expected a variable term, got {:?}", other),
            };
            var_mapping.insert(name, 0u32);

            let tree = CodeTree::new();
            let mut bound_vars = FxHashMap::default();
            let mut variables = FxHashMap::default();
            let mut instructions = Vec::new();
            tree.compile_term(
                term,
                &var_mapping,
                &mut bound_vars,
                &mut variables,
                &mut instructions,
                &tm,
            );

            // Per level: CheckSymbol, MoveToChild, MoveToParent; plus the
            // single Bind for the innermost variable.
            assert_eq!(instructions.len(), depth * 3 + 1);
            assert!(matches!(
                instructions.first(),
                Some(CodeTreeInstr::CheckSymbol { arity: 1, .. })
            ));
            assert!(matches!(
                instructions.last(),
                Some(CodeTreeInstr::MoveToParent)
            ));
            assert_eq!(variables.len(), 1);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deeply nested pattern must not overflow a 128 KiB stack");
}

#[test]
fn test_compile_term_emits_recursive_instruction_order() {
    // Semantic pin for the iterative rewrite: nested arguments still emit
    // MoveToChild(i), <argument code>, MoveToParent, in argument order.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;

    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let g_y = tm.mk_apply("g", [y], int_sort);
    let pattern = tm.mk_apply("f", [x, g_y], int_sort);

    let mut var_mapping = FxHashMap::default();
    for (term, id) in [(x, 0u32), (y, 1u32)] {
        match &tm.get(term).expect("the variable term must exist").kind {
            TermKind::Var(name) => {
                var_mapping.insert(*name, id);
            }
            other => panic!("expected a variable term, got {:?}", other),
        }
    }

    let tree = CodeTree::new();
    let mut bound_vars = FxHashMap::default();
    let mut variables = FxHashMap::default();
    let mut instructions = Vec::new();
    tree.compile_term(
        pattern,
        &var_mapping,
        &mut bound_vars,
        &mut variables,
        &mut instructions,
        &tm,
    );

    let shape: Vec<&str> = instructions
        .iter()
        .map(|instr| match instr {
            CodeTreeInstr::CheckSymbol { .. } => "sym",
            CodeTreeInstr::MoveToChild { .. } => "down",
            CodeTreeInstr::MoveToParent => "up",
            CodeTreeInstr::Bind { .. } => "bind",
            CodeTreeInstr::CheckEq { .. } => "eq",
            CodeTreeInstr::CheckVar { .. } => "var",
            CodeTreeInstr::CheckConstant { .. } => "const",
            CodeTreeInstr::Yield { .. } => "yield",
            CodeTreeInstr::Halt => "halt",
        })
        .collect();

    assert_eq!(
        shape,
        vec![
            "sym", "down", "bind", "up", "down", "sym", "down", "bind", "up", "up"
        ]
    );
}

#[test]
fn test_code_tree_creation() {
    let tree = CodeTree::new();
    assert_eq!(tree.stats().patterns_compiled, 0);
    assert_eq!(tree.stats().ground_terms_indexed, 0);
}

#[test]
fn test_code_tree_stats() {
    let mut tree = CodeTree::new();
    assert_eq!(tree.stats().matches_found, 0);

    tree.stats.matches_found = 10;
    assert_eq!(tree.stats().matches_found, 10);

    tree.reset_stats();
    assert_eq!(tree.stats().matches_found, 0);
}

#[test]
fn test_clear_ground_terms() {
    let mut tree = CodeTree::new();
    let (_tm, _) = setup_term_manager();

    // This is a simplified test - in real usage, we'd create actual terms
    tree.all_ground_terms.insert(TermId::new(1));
    tree.stats.ground_terms_indexed = 1;

    tree.clear_ground_terms();
    assert!(tree.all_ground_terms.is_empty());
    assert_eq!(tree.stats.ground_terms_indexed, 0);
}

#[test]
fn test_match_context_creation() {
    let ctx = MatchContext::new(TermId::new(1));
    assert_eq!(ctx.current_term, TermId::new(1));
    assert_eq!(ctx.pc, 0);
    assert!(ctx.substitution.is_empty());
    assert_eq!(ctx.term_stack.len(), 1);
}

#[test]
fn test_code_tree_instruction_check_symbol() {
    let instr = CodeTreeInstr::CheckSymbol {
        symbol: Spur::try_from_usize(0).expect("test operation should succeed"),
        arity: 2,
        failure_pc: 10,
    };

    match instr {
        CodeTreeInstr::CheckSymbol {
            symbol: _,
            arity,
            failure_pc,
        } => {
            assert_eq!(arity, 2);
            assert_eq!(failure_pc, 10);
        }
        _ => panic!("Wrong instruction type"),
    }
}

#[test]
fn test_code_tree_instruction_bind() {
    let instr = CodeTreeInstr::Bind { var: 42 };

    match instr {
        CodeTreeInstr::Bind { var } => {
            assert_eq!(var, 42);
        }
        _ => panic!("Wrong instruction type"),
    }
}

#[test]
fn test_compiled_pattern() {
    let pattern = CompiledPattern {
        pattern: vec![TermId::new(1)],
        instructions: vec![
            CodeTreeInstr::Bind { var: 0 },
            CodeTreeInstr::Yield {
                quantifier: TermId::new(2),
                pattern_idx: 0,
            },
            CodeTreeInstr::Halt,
        ],
        variables: FxHashMap::default(),
        quantifier: TermId::new(2),
        pattern_index: 0,
    };

    assert_eq!(pattern.instructions.len(), 3);
    assert_eq!(pattern.pattern_index, 0);
}

#[test]
fn test_match_result() {
    let mut subst = FxHashMap::default();
    subst.insert(0, TermId::new(100));

    let m = Match {
        quantifier: TermId::new(1),
        pattern_index: 0,
        substitution: subst,
    };

    assert_eq!(m.quantifier, TermId::new(1));
    assert_eq!(m.pattern_index, 0);
    assert_eq!(m.substitution.len(), 1);
}
