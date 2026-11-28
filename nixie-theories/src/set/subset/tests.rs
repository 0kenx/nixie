//! `tests`: tests for `subset`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::SetSort;
use super::*;

#[test]
fn test_subset_graph_add_edge() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    let cycle = graph.add_edge(s1, s2);
    assert!(!cycle);

    assert!(graph.has_path(s1, s2));
    assert!(!graph.has_path(s2, s1));
}

#[test]
fn test_subset_graph_cycle() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    graph.add_edge(s1, s2);
    let cycle = graph.add_edge(s2, s1);
    assert!(cycle); // Creates a cycle, meaning s1 = s2
}

#[test]
fn test_subset_graph_transitive() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    graph.add_edge(s1, s2);
    graph.add_edge(s2, s3);

    assert!(graph.has_path(s1, s3)); // Transitive
}

#[test]
fn test_subset_graph_closure() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    graph.add_edge(s1, s2);
    graph.add_edge(s2, s3);
    graph.compute_closure();

    let closure = graph
        .get_closure(s1)
        .expect("test operation should succeed");
    assert!(closure.contains(&s1));
    assert!(closure.contains(&s2));
    assert!(closure.contains(&s3));
}

#[test]
fn test_subset_graph_scc() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    graph.add_edge(s1, s2);
    graph.add_edge(s2, s3);
    graph.add_edge(s3, s1);

    let sccs = graph.find_scc();
    assert_eq!(sccs.len(), 1);
    assert_eq!(sccs[0].len(), 3);
}

#[test]
fn test_subset_graph_scc_deep_chain_small_stack() {
    // A long subset chain closed into one cycle: every variable is in the
    // same equivalence class, so the correct answer is a single SCC
    // containing all of them. Recursive Tarjan nests once per chain link,
    // and truncating the search would split the class -- `SubsetPropagator`
    // would then merge the wrong variables. Run on a deliberately small
    // (128 KiB) stack: a stack overflow aborts the process, so "the thread
    // returned at all" is itself part of the assertion. The stack size and
    // `depth` are scaled together and only their ratio (~21 bytes per
    // level) matters -- never raise one without the other.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let depth: u32 = 12_500;
            let mut graph = SubsetGraph::new();
            // Built directly rather than through `add_edge`, whose cycle
            // check is a full BFS per edge (quadratic at this size).
            for i in 0..depth {
                graph
                    .successors
                    .entry(SetVarId(i))
                    .or_default()
                    .insert(SetVarId(i + 1));
                graph
                    .predecessors
                    .entry(SetVarId(i + 1))
                    .or_default()
                    .insert(SetVarId(i));
            }
            // Close the cycle so the whole chain is one component.
            graph
                .successors
                .entry(SetVarId(depth))
                .or_default()
                .insert(SetVarId(0));
            graph
                .predecessors
                .entry(SetVarId(0))
                .or_default()
                .insert(SetVarId(depth));

            let sccs = graph.find_scc();
            assert_eq!(sccs.len(), 1);
            assert_eq!(sccs[0].len() as u32, depth + 1);
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep subset chain must not overflow a 128 KiB stack");
}

#[test]
fn test_subset_graph_scc_separates_components() {
    // Semantic pin for the iterative Tarjan: two disjoint cycles plus a
    // trivial (non-self-looping) node must yield exactly the two cycles.
    let mut graph = SubsetGraph::new();
    graph.add_edge(SetVarId(0), SetVarId(1));
    graph.add_edge(SetVarId(1), SetVarId(0));
    graph.add_edge(SetVarId(2), SetVarId(3));
    graph.add_edge(SetVarId(3), SetVarId(4));
    graph.add_edge(SetVarId(4), SetVarId(2));
    graph.add_edge(SetVarId(5), SetVarId(0));

    let mut sizes: Vec<usize> = graph.find_scc().iter().map(Vec::len).collect();
    sizes.sort_unstable();
    assert_eq!(sizes, vec![2, 3]);
}

#[test]
fn test_subset_graph_scc_self_loop() {
    // A single node with a self edge is a component; without the edge it
    // is not reported at all.
    let mut graph = SubsetGraph::new();
    graph.add_edge(SetVarId(7), SetVarId(7));
    let sccs = graph.find_scc();
    assert_eq!(sccs.len(), 1);
    assert_eq!(sccs[0], vec![SetVarId(7)]);

    let mut plain = SubsetGraph::new();
    plain.add_edge(SetVarId(8), SetVarId(9));
    assert!(plain.find_scc().is_empty());
}

#[test]
fn test_subset_propagator_add_constraint() {
    let mut prop = SubsetPropagator::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    let constraint = SubsetConstraint::new(s1, s2, true, 0);
    assert!(prop.add_constraint(constraint).is_ok());

    assert_eq!(prop.get_domain(s1, s2), SubsetDomain::True);
}

#[test]
fn test_subset_propagator_conflict() {
    let mut prop = SubsetPropagator::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    prop.add_constraint(SubsetConstraint::new(s1, s2, true, 0))
        .expect("test operation should succeed");

    let result = prop.add_constraint(SubsetConstraint::new(s1, s2, false, 0));
    assert!(result.is_err());
}

#[test]
fn test_subset_propagator_membership() {
    let mut prop = SubsetPropagator::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    prop.add_constraint(SubsetConstraint::new(s1, s2, true, 0))
        .expect("test operation should succeed");

    let mut vars = vec![
        SetVar::new(s1, "S1".to_string(), SetSort::IntSet, 0),
        SetVar::new(s2, "S2".to_string(), SetSort::IntSet, 0),
    ];

    // Add element 42 to S1
    vars[0].add_must_member(42);

    prop.propagate_membership(s1, s2, &mut vars)
        .expect("test operation should succeed");

    // Element 42 should now be in S2
    assert!(vars[1].must_members.contains(&42));
}

#[test]
fn test_subset_propagator_equivalence() {
    let mut prop = SubsetPropagator::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    // Create a cycle: S1 ⊆ S2 ⊆ S3 ⊆ S1
    prop.add_constraint(SubsetConstraint::new(s1, s2, true, 0))
        .expect("test operation should succeed");
    prop.add_constraint(SubsetConstraint::new(s2, s3, true, 0))
        .expect("test operation should succeed");
    prop.add_constraint(SubsetConstraint::new(s3, s1, true, 0))
        .expect("test operation should succeed");

    let mut vars = vec![
        SetVar::new(s1, "S1".to_string(), SetSort::IntSet, 0),
        SetVar::new(s2, "S2".to_string(), SetSort::IntSet, 0),
        SetVar::new(s3, "S3".to_string(), SetSort::IntSet, 0),
    ];

    vars[0].add_must_member(42);

    let scc = vec![s1, s2, s3];
    prop.propagate_equivalence(&scc, &mut vars)
        .expect("test operation should succeed");

    // All sets should have element 42
    assert!(vars[0].must_members.contains(&42));
    assert!(vars[1].must_members.contains(&42));
    assert!(vars[2].must_members.contains(&42));
}

#[test]
fn test_subset_constraint_is_satisfied() {
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    let constraint = SubsetConstraint::new(s1, s2, true, 0);

    let mut lhs_var = SetVar::new(s1, "S1".to_string(), SetSort::IntSet, 0);
    let mut rhs_var = SetVar::new(s2, "S2".to_string(), SetSort::IntSet, 0);

    lhs_var.add_must_member(1);
    rhs_var.add_must_member(1);
    rhs_var.add_must_member(2);

    // S1 = {1} ⊆ S2 = {1, 2} should be satisfiable
    let result = constraint.is_satisfied(&lhs_var, &rhs_var);
    // It's unknown because we don't know if S1 is fully determined
    assert!(result.is_none());

    // Add a may_members to make S1 fully determined
    let mut may = FxHashSet::default();
    may.insert(1);
    lhs_var.may_members = Some(may);

    let result = constraint.is_satisfied(&lhs_var, &rhs_var);
    assert_eq!(result, Some(true));
}

#[test]
fn test_subset_constraint_unsatisfied() {
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);

    let constraint = SubsetConstraint::new(s1, s2, true, 0);

    let mut lhs_var = SetVar::new(s1, "S1".to_string(), SetSort::IntSet, 0);
    let mut rhs_var = SetVar::new(s2, "S2".to_string(), SetSort::IntSet, 0);

    lhs_var.add_must_member(1);
    rhs_var.add_must_not_member(1);

    // S1 has element 1, S2 doesn't allow element 1
    let result = constraint.is_satisfied(&lhs_var, &rhs_var);
    assert_eq!(result, Some(false));
}

#[test]
fn test_subset_graph_supersets() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    graph.add_edge(s1, s2);
    graph.add_edge(s1, s3);

    let supersets = graph
        .get_supersets(s1)
        .expect("test operation should succeed");
    assert_eq!(supersets.len(), 2);
    assert!(supersets.contains(&s2));
    assert!(supersets.contains(&s3));
}

#[test]
fn test_subset_graph_subsets() {
    let mut graph = SubsetGraph::new();
    let s1 = SetVarId(0);
    let s2 = SetVarId(1);
    let s3 = SetVarId(2);

    graph.add_edge(s1, s3);
    graph.add_edge(s2, s3);

    let subsets = graph
        .get_subsets(s3)
        .expect("test operation should succeed");
    assert_eq!(subsets.len(), 2);
    assert!(subsets.contains(&s1));
    assert!(subsets.contains(&s2));
}
