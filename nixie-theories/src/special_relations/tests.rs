//! `tests`: tests for `special_relations`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::interner::Key;

#[test]
fn test_relation_properties() {
    let props = RelationProperties::TRANSITIVE.union(RelationProperties::REFLEXIVE);
    assert!(props.is_transitive());
    assert!(props.is_reflexive());
    assert!(!props.is_antisymmetric());
    assert!(!props.is_total());
}

#[test]
fn test_linear_order_properties() {
    let props = RelationKind::LinearOrder.properties();
    assert!(props.is_transitive());
    assert!(props.is_reflexive());
    assert!(props.is_antisymmetric());
    assert!(props.is_total());
}

#[test]
fn test_partial_order_properties() {
    let props = RelationKind::PartialOrder.properties();
    assert!(props.is_transitive());
    assert!(props.is_reflexive());
    assert!(props.is_antisymmetric());
    assert!(!props.is_total());
}

#[test]
fn test_solver_creation() {
    let solver = SpecialRelationSolver::new();
    assert_eq!(solver.stats().num_edges, 0);
}

#[test]
fn test_define_relation() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);
    assert!(solver.is_defined(name));

    let def = solver.get_relation(name).expect("relation exists");
    assert!(def.properties.is_transitive());
    assert!(def.properties.is_reflexive());
}

#[test]
fn test_add_edge() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);

    assert!(solver.add_edge(name, x, y));
    assert!(solver.has_edge(name, x, y));
    assert!(!solver.has_edge(name, y, x));
    assert_eq!(solver.stats().num_edges, 1);
}

#[test]
fn test_transitive_closure() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    // Add R(x,y) and R(y,z)
    solver.add_edge(name, x, y);
    solver.add_edge(name, y, z);

    // Compute closure - should include R(x,z)
    let closure = solver.compute_closure(name).expect("closure exists");

    // Check transitive edge exists
    assert!(closure.contains(&RelationEdge::new(x, z)));
    // Check reflexive edges (PO is reflexive)
    assert!(closure.contains(&RelationEdge::new(x, x)));
    assert!(closure.contains(&RelationEdge::new(y, y)));
    assert!(closure.contains(&RelationEdge::new(z, z)));
}

#[test]
fn test_antisymmetry_check() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);

    // Add R(x,y) and R(y,x) - violates antisymmetry
    solver.add_edge(name, x, y);
    solver.add_edge(name, y, x);

    let violations = solver.check_antisymmetry(name);
    assert!(!violations.is_empty());
    assert!(violations.contains(&(x, y)) || violations.contains(&(y, x)));
}

#[test]
fn test_propagate() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    solver.add_edge(name, x, y);
    solver.add_edge(name, y, z);

    let new_edges = solver.propagate(name);

    // Should propagate R(x,z) and reflexive edges
    assert!(!new_edges.is_empty());
}

#[test]
fn test_totality_branches() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::LinearOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    // Add R(x,y) and R(x,z) to create 3 nodes
    solver.add_edge(name, x, y);
    solver.add_edge(name, x, z);

    let branches = solver.get_totality_branches(name);

    // Should need to branch on (y,z) or (z,y) since neither is present
    assert!(!branches.is_empty());
    // The pair (y, z) or (z, y) should be in branches
    assert!(branches.contains(&(y, z)) || branches.contains(&(z, y)));
}

#[test]
fn test_push_pop() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);

    solver.push();
    solver.add_edge(name, x, y);
    assert!(solver.has_edge(name, x, y));

    solver.pop(1);
    // After pop, closures should be cleared
}

/// Regression test for the pop-edge-leak bug: `pop()` used to only pop
/// the context marker and clear closures, never rolling back the edges
/// that `add_edge` inserted since the matching `push()`. This asserts
/// the edge asserted inside a scope is actually gone after `pop()`.
#[test]
fn test_pop_removes_edges_added_since_push() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);

    // Edge added before the push must survive the pop.
    solver.add_edge(name, x, y);
    assert!(solver.has_edge(name, x, y));

    solver.push();
    solver.add_edge(name, y, z);
    assert!(solver.has_edge(name, y, z));
    assert_eq!(solver.stats().num_edges, 2);

    solver.pop(1);

    // Edge asserted inside the popped scope must be gone.
    assert!(!solver.has_edge(name, y, z));
    // Edge asserted before the push must remain.
    assert!(solver.has_edge(name, x, y));

    // The relation must also accept the same edge being re-added
    // (proving it was truly removed, not merely hidden).
    assert!(solver.add_edge(name, y, z));
}

/// Regression test: nested push/pop scopes each undo only their own
/// edges, mirroring standard incremental-solver trail semantics.
#[test]
fn test_pop_nested_scopes() {
    let mut solver = SpecialRelationSolver::new();
    let name = Spur::try_from_usize(0).expect("valid spur");
    let domain = SortId::new(0);

    solver.define_relation(name, domain, RelationKind::PartialOrder);

    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);
    let d = TermId::new(4);

    solver.add_edge(name, a, b); // base scope

    solver.push(); // scope 1
    solver.add_edge(name, b, c);

    solver.push(); // scope 2
    solver.add_edge(name, c, d);
    assert!(solver.has_edge(name, c, d));

    // Pop only the innermost scope.
    solver.pop(1);
    assert!(!solver.has_edge(name, c, d));
    assert!(solver.has_edge(name, b, c));
    assert!(solver.has_edge(name, a, b));

    // Pop the remaining scope.
    solver.pop(1);
    assert!(!solver.has_edge(name, b, c));
    assert!(solver.has_edge(name, a, b));
}
