//! `tests`: tests for `dead_code_elim`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_elimination_config() {
    let config = EliminationConfig::aggressive();
    assert!(config.remove_functions);
    assert!(config.remove_globals);
    assert!(config.aggressive);

    let conservative = EliminationConfig::conservative();
    assert!(conservative.remove_functions);
    assert!(!conservative.remove_globals);
}

#[test]
fn test_function_info_builder() {
    let info = FunctionInfo::new(0)
        .with_name("test")
        .mark_exported()
        .add_call(1)
        .with_size(100);

    assert_eq!(info.index, 0);
    assert_eq!(info.name, Some("test".to_string()));
    assert!(info.exported);
    assert!(info.calls.contains(&1));
    assert_eq!(info.size_bytes, 100);
}

#[test]
fn test_dead_code_eliminator() {
    let mut eliminator = DeadCodeEliminator::new();

    // Add functions
    eliminator.register_function(FunctionInfo::new(0).mark_exported().with_size(100));
    eliminator.register_function(FunctionInfo::new(1).with_size(50));
    eliminator.register_function(FunctionInfo::new(2).add_call(1).with_size(75));

    // Only function 0 is exported, 1 and 2 are unreachable
    eliminator.mark_entry_points();

    let unreachable = eliminator.find_unreachable();
    assert_eq!(unreachable.len(), 2);
    assert!(unreachable.contains(&1));
    assert!(unreachable.contains(&2));
}

#[test]
fn test_reachability_through_calls() {
    let mut eliminator = DeadCodeEliminator::new();

    eliminator.register_function(
        FunctionInfo::new(0)
            .mark_exported()
            .add_call(1)
            .with_size(100),
    );
    eliminator.register_function(FunctionInfo::new(1).add_call(2).with_size(50));
    eliminator.register_function(FunctionInfo::new(2).with_size(75));

    eliminator.mark_entry_points();

    // All functions should be reachable
    let unreachable = eliminator.find_unreachable();
    assert_eq!(unreachable.len(), 0);
}

#[test]
fn test_elimination_result() {
    let result = EliminationResult {
        functions_removed: 10,
        globals_removed: 5,
        types_removed: 3,
        data_segments_removed: 2,
        original_size: 1000,
        new_size: 500,
        time_ms: 10.0,
    };

    assert_eq!(result.total_removed(), 20);
    assert_eq!(result.reduction_percent(), 50.0);
}

#[test]
fn test_call_graph_export() {
    let mut eliminator = DeadCodeEliminator::new();

    eliminator.register_function(
        FunctionInfo::new(0)
            .with_name("main")
            .mark_exported()
            .add_call(1),
    );
    eliminator.register_function(FunctionInfo::new(1).with_name("helper"));

    eliminator.mark_entry_points();
    let graph = eliminator.export_call_graph();

    assert_eq!(graph.functions.len(), 2);
    let dot = graph.to_dot();
    assert!(dot.contains("digraph CallGraph"));
    assert!(dot.contains("main"));
}

/// Stack size for the deep call-graph regression tests. A stack overflow
/// aborts the process rather than failing a test, so *returning at all* is
/// the assertion; the small stack also approximates the 1 MiB WASM stack
/// this code actually runs on, where an overflow is an unrecoverable trap.
///
/// What a recursive implementation trips over is the bytes-per-frame budget
/// `DEEP_GRAPH_STACK / depth`, not either number alone. So the WASM-native
/// pair of 1 MiB and a 200,000-node chain is scaled down by 8, to a 128 KiB
/// stack and 25,000-node chains: the same ~5 bytes per frame, at an eighth
/// of the graph-building cost. Stack and depth are deliberately tied –
/// restoring the longer chains without also restoring the larger stack
/// would silently stop every test below from catching a recursive rewrite.
const DEEP_GRAPH_STACK: usize = 1 << 17;

/// Run `body` on a thread with a deliberately small stack.
fn on_small_stack<F>(name: &str, body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(DEEP_GRAPH_STACK)
        .spawn(body)
        .expect("test thread should spawn")
        .join()
        .expect("test thread should not panic");
}

#[test]
fn mark_reachable_survives_a_deep_call_chain() {
    on_small_stack("wasm_deep_reachable", || {
        // Scaled with `DEEP_GRAPH_STACK`; see its doc comment.
        let depth = 25_000;
        let mut eliminator = DeadCodeEliminator::new();
        eliminator.register_function(FunctionInfo::new(0).mark_exported().add_call(1));
        for index in 1..depth {
            eliminator.register_function(FunctionInfo::new(index).add_call(index + 1));
        }
        eliminator.register_function(FunctionInfo::new(depth));

        eliminator.mark_entry_points();
        // Every function in the chain is reachable from the export.
        assert!(eliminator.find_unreachable().is_empty());
    });
}

#[test]
fn strongly_connected_components_survive_a_deep_call_chain() {
    on_small_stack("wasm_deep_tarjan", || {
        // Scaled with `DEEP_GRAPH_STACK`; see its doc comment.
        let depth = 25_000;
        let mut functions = Vec::with_capacity(depth + 1);
        for index in 0..depth {
            functions.push(CallGraphNode {
                index,
                name: None,
                exported: index == 0,
                reachable: true,
                calls: vec![index + 1],
                size_bytes: 1,
            });
        }
        functions.push(CallGraphNode {
            index: depth,
            name: None,
            exported: false,
            reachable: true,
            calls: Vec::new(),
            size_bytes: 1,
        });

        let graph = CallGraph { functions };
        let components = graph.strongly_connected_components();
        // An acyclic chain: every node is its own component.
        assert_eq!(components.len(), depth + 1);
        assert!(components.iter().all(|c| c.len() == 1));
    });
}

#[test]
fn strongly_connected_components_still_find_a_cycle() {
    // Semantic pin: the iterative Tarjan must group a genuine cycle.
    let functions = vec![
        CallGraphNode {
            index: 0,
            name: None,
            exported: true,
            reachable: true,
            calls: vec![1],
            size_bytes: 1,
        },
        CallGraphNode {
            index: 1,
            name: None,
            exported: false,
            reachable: true,
            calls: vec![2],
            size_bytes: 1,
        },
        CallGraphNode {
            index: 2,
            name: None,
            exported: false,
            reachable: true,
            calls: vec![1],
            size_bytes: 1,
        },
    ];
    let graph = CallGraph { functions };
    let components = graph.strongly_connected_components();
    assert_eq!(components.len(), 2);
    let mut cycle = components
        .iter()
        .find(|c| c.len() == 2)
        .cloned()
        .expect("the 1 <-> 2 cycle should be one component");
    cycle.sort_unstable();
    assert_eq!(cycle, vec![1, 2]);
}
