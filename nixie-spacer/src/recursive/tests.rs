//! `tests`: tests for `recursive`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::TermManager;

/// Stack size and chain length for the long-chain Tarjan test below.
///
/// The two are scaled together on purpose: the DFS depth equals the chain
/// length, so what the test actually pins is the *ratio* -- about
/// 10 bytes of stack per graph node (128 KiB / 12_500). A natively
/// recursive Tarjan needs far more than that per frame and still
/// overflows, so the regression keeps every bit of its detection power.
/// The pair used to be 1 MiB / 100_000 -- the same 10 bytes -- and was
/// scaled down together with the rest of the crate's deep-nesting tests
/// to keep the suite's peak memory in check. Never raise `DEEP_DEPTH`
/// without raising `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 12_500;

#[test]
fn test_recursion_kind() {
    let info = RecursiveInfo::new(PredId(0));
    assert_eq!(info.kind, RecursionKind::NonRecursive);
    assert!(!info.is_recursive());
}

#[test]
fn test_recursive_info() {
    let mut info = RecursiveInfo::new(PredId(0));
    info.kind = RecursionKind::DirectRecursive;
    info.dependencies.insert(PredId(0));
    info.recursive_rules.push(0);
    info.base_rules.push(1);

    assert!(info.is_recursive());
    assert!(info.has_base_cases());
    assert_eq!(info.recursion_depth(), 1);
}

#[test]
fn test_analyzer_empty_system() {
    let system = ChcSystem::new();
    let mut analyzer = RecursiveAnalyzer::new(&system);
    assert!(analyzer.analyze().is_ok());
}

#[test]
fn test_analyzer_simple_system() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    // Create a simple non-recursive system
    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        init_constraint,
        inv,
        [x],
    );

    let mut analyzer = RecursiveAnalyzer::new(&system);
    assert!(analyzer.analyze().is_ok());

    // Check that predicate is non-recursive
    let info = analyzer.get_info(inv);
    assert!(info.is_some());
    let info = info.expect("test operation should succeed");
    assert_eq!(info.kind, RecursionKind::NonRecursive);
}

#[test]
fn test_scc_computation() {
    let system = ChcSystem::new();
    let analyzer = RecursiveAnalyzer::new(&system);
    let sccs = analyzer.strongly_connected_components();
    assert!(sccs.is_empty());
}

/// Regression: the previous Tarjan took `min` against the successor's
/// *index* rather than its *lowlink* on a tree edge, so the cycle closed
/// at `c -> a` did not propagate up to `a` and the mutually recursive
/// group `{a, b, c}` was split. All three predicates must land in one
/// SCC.
#[test]
fn scc_groups_the_whole_cycle() {
    let system = ChcSystem::new();
    let mut analyzer = RecursiveAnalyzer::new(&system);
    let (a, b, c) = (PredId(0), PredId(1), PredId(2));
    for (pred, dep) in [(a, b), (b, c), (c, a)] {
        let entry = analyzer
            .info
            .entry(pred)
            .or_insert_with(|| RecursiveInfo::new(pred));
        entry.dependencies.insert(dep);
    }

    let sccs = analyzer.strongly_connected_components();
    assert_eq!(sccs.len(), 1, "the 3-cycle is a single SCC");
    let scc = &sccs[0];
    assert_eq!(scc.len(), 3, "all three predicates belong to it");
    assert!(scc.contains(&a) && scc.contains(&b) && scc.contains(&c));
}

/// A [`DEEP_DEPTH`]-long dependency chain must not overflow the stack.
#[test]
fn scc_survives_long_dependency_chain() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let system = ChcSystem::new();
            let mut analyzer = RecursiveAnalyzer::new(&system);
            for i in 0..DEEP_DEPTH {
                let pred = PredId(i);
                let entry = analyzer
                    .info
                    .entry(pred)
                    .or_insert_with(|| RecursiveInfo::new(pred));
                entry.dependencies.insert(PredId(i + 1));
            }
            // No cycle and no self-loop, so nothing is reported.
            assert!(analyzer.strongly_connected_components().is_empty());
        })
        .expect("thread spawn should succeed");
    handle.join().expect("long-chain Tarjan must return");
}
