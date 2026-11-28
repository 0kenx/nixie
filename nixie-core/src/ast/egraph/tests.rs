//! `tests`: tests for `egraph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_empty_egraph() {
    let egraph = EGraph::new();
    assert_eq!(egraph.classes.len(), 0);
}

#[test]
fn test_add_node() {
    let mut egraph = EGraph::new();
    let node = ENode {
        kind: ENodeKind::IntConst(42),
        children: Vec::new(),
    };
    let id = egraph.add(node);
    assert!(egraph.get_class(id).is_some());
}

#[test]
fn test_merge_classes() {
    let mut egraph = EGraph::new();

    let node1 = ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    };
    let node2 = ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    };

    let id1 = egraph.add(node1);
    let id2 = egraph.add(node2);

    assert!(!egraph.equiv(id1, id2));

    egraph.merge(id1, id2);

    assert!(egraph.equiv(id1, id2));
}

#[test]
fn test_congruence_closure() {
    let mut egraph = EGraph::new();

    // Create a and b
    let a = egraph.add(ENode {
        kind: ENodeKind::Var("a".to_string()),
        children: Vec::new(),
    });
    let b = egraph.add(ENode {
        kind: ENodeKind::Var("b".to_string()),
        children: Vec::new(),
    });

    // Create f(a) and f(b)
    let fa = egraph.add(ENode {
        kind: ENodeKind::Add,
        children: vec![a],
    });
    let fb = egraph.add(ENode {
        kind: ENodeKind::Add,
        children: vec![b],
    });

    // Assert a = b
    egraph.merge(a, b);
    egraph.rebuild();

    // f(a) should equal f(b) by congruence
    assert!(egraph.equiv(fa, fb));
}

#[test]
fn test_statistics() {
    let mut egraph = EGraph::new();

    egraph.add(ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    });
    egraph.add(ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    });

    let stats = egraph.statistics();
    assert_eq!(stats.num_eclasses, 2);
    assert_eq!(stats.num_enodes, 2);
}

#[test]
fn test_add_term() {
    let mut manager = TermManager::new();
    let mut egraph = EGraph::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sum = manager.mk_add(vec![x, y]);

    let sum_id = egraph.add_term(sum, &manager);
    assert!(sum_id.is_some());

    let stats = egraph.statistics();
    assert!(stats.num_eclasses >= 1);
}

#[test]
fn test_assert_equality() {
    let mut manager = TermManager::new();
    let mut egraph = EGraph::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);

    egraph.assert_eq(x, y, &manager);

    // x and y should be in the same e-class
    if let (Some(x_id), Some(y_id)) = (egraph.add_term(x, &manager), egraph.add_term(y, &manager)) {
        assert!(egraph.equiv(x_id, y_id));
    }
}

#[test]
fn test_extract_best_simple() {
    let mut egraph = EGraph::new();

    // Create two constants in the same e-class
    let const1 = ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    };
    let const2 = ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    };

    let id1 = egraph.add(const1.clone());
    let id2 = egraph.add(const2);

    // Merge them
    egraph.merge(id1, id2);

    // Cost function: prefer smaller constants
    let cost_fn = |kind: &ENodeKind, children: &[EClassId]| -> u64 {
        match kind {
            ENodeKind::IntConst(n) => n.unsigned_abs(),
            _ => children.len() as u64,
        }
    };

    // Extract should return const1 (cost 1) rather than const2 (cost 2)
    let best = egraph.extract_best(id1, cost_fn);
    assert!(best.is_some());
    assert_eq!(
        best.expect("test operation should succeed").kind,
        ENodeKind::IntConst(1)
    );
}

#[test]
fn test_extract_best_with_children() {
    let mut egraph = EGraph::new();

    // Create variable
    let var_x = ENode {
        kind: ENodeKind::Var("x".to_string()),
        children: Vec::new(),
    };
    let x_id = egraph.add(var_x);

    // Create two equivalent expressions: x + 0 and x
    let zero = ENode {
        kind: ENodeKind::IntConst(0),
        children: Vec::new(),
    };
    let zero_id = egraph.add(zero);

    let add_x_0 = ENode {
        kind: ENodeKind::Add,
        children: vec![x_id, zero_id],
    };
    let add_id = egraph.add(add_x_0);

    // Merge add_id with x_id (since x + 0 = x)
    egraph.merge(add_id, x_id);

    // Cost function: prefer fewer children
    let cost_fn =
        |_kind: &ENodeKind, children: &[EClassId]| -> u64 { (children.len() as u64 + 1) * 10 };

    // Extract should prefer var_x (no children) over add_x_0 (two children)
    let best = egraph.extract_best(x_id, cost_fn);
    assert!(best.is_some());
    let best_node = best.expect("test operation should succeed");
    assert_eq!(best_node.kind, ENodeKind::Var("x".to_string()));
    assert_eq!(best_node.children.len(), 0);
}

#[test]
fn test_extract_all() {
    let mut egraph = EGraph::new();

    // Create a simple expression: 1 + 2
    let one = ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    };
    let two = ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    };

    let id1 = egraph.add(one);
    let id2 = egraph.add(two);

    let add = ENode {
        kind: ENodeKind::Add,
        children: vec![id1, id2],
    };
    let add_id = egraph.add(add);

    // Simple cost function: constants cost 1, operations cost 10
    let node_cost = |kind: &ENodeKind| -> u64 {
        match kind {
            ENodeKind::IntConst(_) | ENodeKind::Var(_) | ENodeKind::BoolConst(_) => 1,
            _ => 10,
        }
    };

    let extracted = egraph.extract_all(node_cost);

    // Should have 3 e-classes (1, 2, and 1+2)
    assert_eq!(extracted.len(), 3);

    // Constants should have cost 1
    if let Some((_, cost)) = extracted.get(&id1) {
        assert_eq!(*cost, 1);
    }

    // Add should have cost 12 (10 for add + 1 for each child)
    if let Some((_, cost)) = extracted.get(&add_id) {
        assert_eq!(*cost, 12);
    }
}

#[test]
fn test_extract_all_with_merge() {
    let mut egraph = EGraph::new();

    // Create x and y
    let x = ENode {
        kind: ENodeKind::Var("x".to_string()),
        children: Vec::new(),
    };
    let y = ENode {
        kind: ENodeKind::Var("y".to_string()),
        children: Vec::new(),
    };

    let x_id = egraph.add(x.clone());
    let y_id = egraph.add(y);

    // Merge x and y
    egraph.merge(x_id, y_id);
    egraph.rebuild();

    // Cost function: prefer shorter variable names
    let node_cost = |kind: &ENodeKind| -> u64 {
        match kind {
            ENodeKind::Var(name) => name.len() as u64,
            _ => 100,
        }
    };

    let extracted = egraph.extract_all(node_cost);

    // Should pick the one with shorter name (both x and y have length 1)
    assert!(!extracted.is_empty());
    for (_, (node, cost)) in extracted {
        if matches!(node.kind, ENodeKind::Var(_)) {
            assert_eq!(cost, 1);
        }
    }
}

#[test]
fn test_find_canonical() {
    let mut egraph = EGraph::new();

    let node1 = ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    };
    let node2 = ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    };

    let id1 = egraph.add(node1);
    let id2 = egraph.add(node2);

    // Before merge, canonical IDs should be themselves
    assert_eq!(egraph.find_canonical(id1), id1);
    assert_eq!(egraph.find_canonical(id2), id2);

    // After merge, both should point to the same canonical ID
    let merged = egraph.merge(id1, id2);
    assert_eq!(egraph.find_canonical(id1), merged);
    assert_eq!(egraph.find_canonical(id2), merged);
}

/// Number of e-classes chained together by the union-find stress tests.
const CHAIN_LEN: i64 = 50_000;

/// Build `CHAIN_LEN` singleton e-classes and merge them in the order that
/// used to build a maximally deep parent chain: every merge makes the
/// *previous* root a child of a brand-new class, and no `find` in between
/// gets the chance to compress it.
fn build_worst_case_chain() -> (EGraph, Vec<EClassId>) {
    let mut egraph = EGraph::new();
    let ids: Vec<EClassId> = (0..CHAIN_LEN)
        .map(|i| {
            egraph.add(ENode {
                kind: ENodeKind::IntConst(i),
                children: Vec::new(),
            })
        })
        .collect();
    for i in 1..ids.len() {
        egraph.merge(ids[i], ids[i - 1]);
    }
    (egraph, ids)
}

#[test]
fn test_find_deep_union_chain_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let (mut egraph, ids) = build_worst_case_chain();
            let (Some(&first), Some(&last)) = (ids.first(), ids.last()) else {
                return false;
            };
            // The recursive `find` used one frame per link here.
            egraph.find(first) == egraph.find(last)
        })
        .expect("thread spawn should succeed");

    assert!(
        handle.join().expect("deep union-find must not overflow"),
        "every class in the chain must share one representative"
    );
}

#[test]
fn test_union_by_rank_keeps_chains_shallow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let (egraph, ids) = build_worst_case_chain();
            // Depth measured without any path compression: union-by-rank
            // alone must keep it logarithmic, not linear.
            let mut max_depth = 0usize;
            for &id in &ids {
                let mut depth = 0usize;
                let mut current = id;
                while let Some(&parent) = egraph.unionfind.get(&current) {
                    if parent == current {
                        break;
                    }
                    current = parent;
                    depth += 1;
                }
                max_depth = max_depth.max(depth);
            }
            max_depth
        })
        .expect("thread spawn should succeed");

    let max_depth = handle.join().expect("depth probe must not overflow");
    assert!(
        max_depth <= 64,
        "union-by-rank must bound the tree height (got {max_depth})"
    );
}

#[test]
fn test_merge_return_value_is_the_surviving_root() {
    let mut egraph = EGraph::new();
    let a = egraph.add(ENode {
        kind: ENodeKind::IntConst(1),
        children: Vec::new(),
    });
    let b = egraph.add(ENode {
        kind: ENodeKind::IntConst(2),
        children: Vec::new(),
    });
    let c = egraph.add(ENode {
        kind: ENodeKind::IntConst(3),
        children: Vec::new(),
    });

    let ab = egraph.merge(a, b);
    // `c` (rank 0) must lose against the deeper `ab` tree (rank 1), so the
    // returned root is `ab` even though `c` was the first argument.
    let abc = egraph.merge(c, ab);
    assert_eq!(abc, ab);
    assert_eq!(egraph.find(a), abc);
    assert_eq!(egraph.find(b), abc);
    assert_eq!(egraph.find(c), abc);
    assert!(egraph.get_class(abc).is_some());
}
