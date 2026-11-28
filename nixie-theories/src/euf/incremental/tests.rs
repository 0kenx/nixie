//! `tests`: tests for `incremental`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_eclass_id() {
    let id = EClassId::new(42);
    assert_eq!(id.raw(), 42);
}

#[test]
fn test_enode_creation() {
    let node = ENode::new(1, [EClassId::new(0), EClassId::new(1)]);
    assert_eq!(node.op, 1);
    assert_eq!(node.children.len(), 2);
}

#[test]
fn test_enode_leaf() {
    let node = ENode::leaf(42);
    assert_eq!(node.op, 42);
    assert!(node.children.is_empty());
}

#[test]
fn test_egraph_add() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    assert_ne!(a, b);
    assert_eq!(egraph.num_classes(), 2);
}

#[test]
fn test_egraph_hash_cons() {
    let mut egraph = EGraph::new();

    let a1 = egraph.add(ENode::leaf(1));
    let a2 = egraph.add(ENode::leaf(1));

    // Same E-node should return same E-class
    assert_eq!(a1, a2);
    assert_eq!(egraph.num_classes(), 1);
}

#[test]
fn test_egraph_merge() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    assert!(!egraph.are_equal(a, b));

    egraph.merge(a, b);

    assert!(egraph.are_equal(a, b));
}

#[test]
fn test_egraph_congruence() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    // f(a) and f(b)
    let fa = egraph.add(ENode::new(10, [a]));
    let fb = egraph.add(ENode::new(10, [b]));

    assert!(!egraph.are_equal(fa, fb));

    // Merge a and b
    egraph.merge(a, b);
    egraph.saturate();

    // f(a) and f(b) should now be equal by congruence
    assert!(egraph.are_equal(fa, fb));
}

#[test]
fn test_egraph_push_pop() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    egraph.push();

    egraph.merge(a, b);
    assert!(egraph.are_equal(a, b));

    egraph.pop();

    // After pop, a and b should be separate again
    assert!(!egraph.are_equal(a, b));
}

#[test]
fn test_egraph_lookup() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let _b = egraph.add(ENode::leaf(2));

    let node = ENode::leaf(1);
    let found = egraph.lookup(&node);

    assert_eq!(found, Some(a));

    let node2 = ENode::leaf(999);
    assert!(egraph.lookup(&node2).is_none());
}

#[test]
fn test_egraph_extract_smallest() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));

    let smallest = egraph.extract_smallest(a);
    assert!(smallest.is_some());
    assert_eq!(smallest.as_ref().map(|n| n.op), Some(1));
}

#[test]
fn test_egraph_stats() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    egraph.merge(a, b);

    let stats = egraph.stats();
    assert_eq!(stats.merges, 1);
    assert_eq!(stats.num_classes, 2);
}

#[test]
fn test_egraph_builder() {
    let egraph = EGraphBuilder::new()
        .max_classes(1000)
        .enable_analysis(true)
        .rebuild_batch_size(50)
        .build();

    assert_eq!(egraph.config.max_classes, 1000);
    assert!(egraph.config.enable_analysis);
    assert_eq!(egraph.config.rebuild_batch_size, 50);
}

#[test]
fn test_egraph_reset() {
    let mut egraph = EGraph::new();

    egraph.add(ENode::leaf(1));
    egraph.add(ENode::leaf(2));

    assert_eq!(egraph.num_classes(), 2);

    egraph.reset();

    assert_eq!(egraph.num_classes(), 0);
}

#[test]
fn test_analysis_data() {
    let const_data = AnalysisData::Constant(ConstValue::Int(42));
    assert!(matches!(
        const_data,
        AnalysisData::Constant(ConstValue::Int(42))
    ));

    let bounds_data = AnalysisData::Bounds {
        min: Some(0),
        max: Some(100),
    };
    assert!(matches!(bounds_data, AnalysisData::Bounds { .. }));
}

#[test]
fn test_nested_congruence() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));

    // f(a) and f(b)
    let fa = egraph.add(ENode::new(10, [a]));
    let fb = egraph.add(ENode::new(10, [b]));

    // g(f(a)) and g(f(b))
    let gfa = egraph.add(ENode::new(20, [fa]));
    let gfb = egraph.add(ENode::new(20, [fb]));

    assert!(!egraph.are_equal(gfa, gfb));

    // Merge a and b
    egraph.merge(a, b);
    egraph.saturate();

    // g(f(a)) and g(f(b)) should be equal by nested congruence
    assert!(egraph.are_equal(gfa, gfb));
}

#[test]
fn test_multiple_children() {
    let mut egraph = EGraph::new();

    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));
    let c = egraph.add(ENode::leaf(3));

    // f(a, b, c)
    let fabc = egraph.add(ENode::new(10, [a, b, c]));

    let class = egraph.get_class(fabc);
    assert!(class.is_some());
    assert_eq!(class.map(|c| c.nodes[0].children.len()), Some(3));
}

// ========  ========
// `node_size` cycle-safety regression tests (audit: merging `x = f(x)`
// puts `f(x)` in `x`'s own class, so naive recursion over "the first node
// of a class" can revisit its own starting point forever).
// ========  ========

#[test]
fn test_node_size_cycle_terminates_with_unbounded_sentinel() {
    let mut egraph = EGraph::new();
    let x = egraph.add(ENode::leaf(1));
    let fx = egraph.add(ENode::new(10, [x]));

    // Merge with f(x) as the first argument: with union-by-size ties
    // going to the first argument, this makes f(x)'s class the winner,
    // so the merged class's node list starts with the f(x) node itself
    // -- the shape that makes "recurse into class.nodes.first()" walk
    // straight back into the node it started from.
    egraph.merge(fx, x);

    let class = egraph
        .get_class(x)
        .expect("merged class must still exist")
        .clone();
    assert_eq!(class.nodes.len(), 2, "both x and f(x) share one class");

    // Every node's size must be computable -- this is the assertion:
    // the call below must return (not hang, not overflow the stack).
    let sizes: Vec<usize> = class.nodes.iter().map(|n| egraph.node_size(n)).collect();

    // The leaf `x` denotes a genuine finite term of size 1.
    assert!(
        sizes.contains(&1),
        "leaf node x must have finite size 1, got {sizes:?}"
    );
    // f(x)'s expansion is circular (it bottoms out back at f(x) itself
    // through the merged class), so its size must be reported as
    // unbounded rather than some plausible-looking finite number.
    assert!(
        sizes.contains(&usize::MAX),
        "cyclic f(x) node must be reported as unbounded, got {sizes:?}"
    );

    // extract_smallest must therefore prefer the finite leaf.
    let smallest = egraph
        .extract_smallest(x)
        .expect("class is non-empty, extract_smallest must return a node");
    assert_eq!(
        smallest.op, 1,
        "extract_smallest must pick the finite leaf, not the cyclic f(x) node"
    );
}

#[test]
fn test_node_size_self_application_cycle() {
    // An even more direct cycle: merge a leaf with a unary application
    // of itself to itself conceptually is not expressible directly
    // (children must already exist), so instead build `x` and `f(x)`
    // and merge with `x` winning, then confirm the OTHER merge order
    // (x as winner) is also handled -- f(x)'s size then routes through
    // x's class, whose first node is the leaf, so this order actually
    // terminates with a normal finite answer. Both merge orders must
    // terminate; only the shape in the test above is cyclic.
    let mut egraph = EGraph::new();
    let x = egraph.add(ENode::leaf(7));
    let fx = egraph.add(ENode::new(11, [x]));
    egraph.merge(x, fx); // x wins (tie -> first argument)

    let class = egraph.get_class(x).expect("class exists").clone();
    let sizes: Vec<usize> = class.nodes.iter().map(|n| egraph.node_size(n)).collect();
    // Regardless of which merge order is used, node_size must return
    // for every node in the class without hanging.
    assert_eq!(sizes.len(), 2);
}

#[test]
fn test_node_size_deep_acyclic_chain_small_stack() {
    // Build (iteratively -- never recursively) a long chain
    // f_n(f_{n-1}(...f_1(leaf)...)) and confirm node_size resolves it
    // correctly from inside a thread with a deliberately small (128 KiB)
    // stack. A stack overflow aborts the whole process, so "the thread
    // returned at all" is itself part of the assertion. The stack size and
    // `depth` are scaled together and only their ratio (~21 bytes per
    // level) matters -- never raise one without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut egraph = EGraph::new();
            let depth: u32 = 12_500;
            let mut current = egraph.add(ENode::leaf(0));
            for op in 1..=depth {
                current = egraph.add(ENode::new(op, [current]));
            }
            let smallest = egraph
                .extract_smallest(current)
                .expect("singleton class must have an extractable node");
            let size = egraph.node_size(&smallest);
            assert_eq!(size as u64, depth as u64 + 1);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep but acyclic chain must not overflow a 128 KiB stack");
}

#[test]
fn test_node_size_normal_dag_behaviour_preserved() {
    // Plain, non-cyclic structures must still compute the same finite
    // sizes as before the iterative conversion.
    let mut egraph = EGraph::new();
    let a = egraph.add(ENode::leaf(1));
    let b = egraph.add(ENode::leaf(2));
    let fab = egraph.add(ENode::new(10, [a, b]));

    let class = egraph.get_class(fab).expect("class exists").clone();
    assert_eq!(egraph.node_size(&class.nodes[0]), 3); // 1 (f) + 1 (a) + 1 (b)

    // Shared substructure: g(f(a,b), f(a,b)) reuses the same child twice.
    let g = egraph.add(ENode::new(20, [fab, fab]));
    let gclass = egraph.get_class(g).expect("class exists").clone();
    assert_eq!(egraph.node_size(&gclass.nodes[0]), 1 + 3 + 3); // 1 (g) + 2*size(f(a,b))
}
