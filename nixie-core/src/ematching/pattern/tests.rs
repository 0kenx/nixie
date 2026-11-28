//! `tests`: tests for `pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

fn setup() -> TermManager {
    TermManager::new()
}

#[test]
fn test_pattern_config_default() {
    let config = PatternConfig::default();
    assert_eq!(config.max_depth, 10);
    assert!(!config.allow_var_only);
    assert!(config.allow_ground);
    assert_eq!(config.max_variables, 10);
}

#[test]
fn test_pattern_compiler_creation() {
    let compiler = PatternCompiler::new_default();
    assert_eq!(compiler.stats.patterns_compiled, 0);
}

#[test]
fn test_compile_simple_pattern() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    // Create pattern: f(x) where x is a bound variable
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    let pattern = compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");

    assert_eq!(pattern.root, f_x);
    assert_eq!(pattern.variables.len(), 1);
    assert_eq!(pattern.variables[0].name, x_name);
    assert_eq!(pattern.kind, PatternKind::Simple);
    assert!(!pattern.is_ground);
}

#[test]
fn test_compile_ground_pattern() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    // Create ground pattern: f(5)
    let int_sort = manager.sorts.int_sort;
    let five = manager.mk_int(5);
    let f_five = manager.mk_apply("f", [five], int_sort);

    let bound_vars = vec![];
    let pattern = compiler
        .compile(f_five, &bound_vars, &manager)
        .expect("test operation should succeed");

    assert_eq!(pattern.root, f_five);
    assert_eq!(pattern.variables.len(), 0);
    assert_eq!(pattern.kind, PatternKind::Ground);
    assert!(pattern.is_ground);
}

#[test]
fn test_compile_nested_pattern() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    // Create nested pattern: f(g(x)) where x is a bound variable
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let g_x = manager.mk_apply("g", [x], int_sort);
    let f_g_x = manager.mk_apply("f", [g_x], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    let pattern = compiler
        .compile(f_g_x, &bound_vars, &manager)
        .expect("test operation should succeed");

    assert_eq!(pattern.root, f_g_x);
    assert_eq!(pattern.variables.len(), 1);
    assert_eq!(pattern.kind, PatternKind::Nested);
    assert!(!pattern.is_ground);
}

#[test]
fn test_compile_multiple_variables() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    // Create pattern: f(x, y) where x and y are bound variables
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let f_xy = manager.mk_apply("f", [x, y], int_sort);

    let x_name = manager.intern_str("x");
    let y_name = manager.intern_str("y");
    let bound_vars = vec![(x_name, int_sort), (y_name, int_sort)];

    let pattern = compiler
        .compile(f_xy, &bound_vars, &manager)
        .expect("test operation should succeed");

    assert_eq!(pattern.root, f_xy);
    assert_eq!(pattern.variables.len(), 2);
    assert_eq!(pattern.kind, PatternKind::Simple);
}

#[test]
fn test_pattern_cost_calculation() {
    let mut manager = setup();
    let compiler = PatternCompiler::new_default();

    let int_sort = manager.sorts.int_sort;

    // Ground term should have lower cost
    let five = manager.mk_int(5);
    let ground_cost = compiler
        .compute_cost(five, &manager)
        .expect("test operation should succeed");

    // Variable should have higher cost
    let x = manager.mk_var("x", int_sort);
    let var_cost = compiler
        .compute_cost(x, &manager)
        .expect("test operation should succeed");

    assert!(var_cost > ground_cost);
}

#[test]
fn test_pattern_depth_calculation() {
    let mut manager = setup();
    let compiler = PatternCompiler::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    // Depth 1: x
    let depth1 = compiler
        .compute_depth(x, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth1, 1);

    // Depth 2: f(x)
    let f_x = manager.mk_apply("f", [x], int_sort);
    let depth2 = compiler
        .compute_depth(f_x, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth2, 2);

    // Depth 3: g(f(x))
    let g_f_x = manager.mk_apply("g", [f_x], int_sort);
    let depth3 = compiler
        .compute_depth(g_f_x, &manager)
        .expect("test operation should succeed");
    assert_eq!(depth3, 3);
}

#[test]
fn test_pattern_dag_build() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    let pattern = compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");
    let dag = compiler
        .build_dag(&pattern, &manager)
        .expect("test operation should succeed");

    // Should have nodes for x and f(x)
    assert!(dag.len() >= 2);

    // Find the root node (f(x))
    let root_node = dag.last().expect("collection should not be empty");
    assert_eq!(root_node.term, f_x);
    assert!(!root_node.children.is_empty());
}

#[test]
fn test_var_only_pattern_rejected() {
    let mut manager = setup();
    let config = PatternConfig {
        allow_var_only: false,
        ..Default::default()
    };
    let mut compiler = PatternCompiler::new(config);

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    let result = compiler.compile(x, &bound_vars, &manager);
    assert!(result.is_err());
}

#[test]
fn test_pattern_caching() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    // Compile twice
    let pattern1 = compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");
    let pattern2 = compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");

    // Should get the same pattern from cache
    assert_eq!(pattern1, pattern2);
    // Should only count as one compilation
    assert_eq!(compiler.stats.patterns_compiled, 1);
}

#[test]
fn test_pattern_stats() {
    let mut manager = setup();
    let mut compiler = PatternCompiler::new_default();

    let int_sort = manager.sorts.int_sort;

    // Compile a few patterns
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];

    compiler
        .compile(f_x, &bound_vars, &manager)
        .expect("test operation should succeed");

    let five = manager.mk_int(5);
    let f_five = manager.mk_apply("f", [five], int_sort);
    compiler
        .compile(f_five, &[], &manager)
        .expect("test operation should succeed");

    let stats = compiler.stats();
    assert_eq!(stats.patterns_compiled, 2);
    assert_eq!(stats.ground_patterns, 1);
}
