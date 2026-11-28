//! `tests`: tests for `lazy_loader`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_theory_descriptor_builder() {
    let desc = TheoryDescriptor::new("test")
        .with_size(1024)
        .with_dependency("dep1")
        .with_priority(5);

    assert_eq!(desc.name, "test");
    assert_eq!(desc.size_estimate, 1024);
    assert_eq!(desc.dependencies, vec!["dep1"]);
    assert_eq!(desc.priority, 5);
}

#[test]
fn test_lazy_loader_registration() {
    let mut loader = LazyLoader::new();
    let desc = TheoryDescriptor::new("arithmetic").with_size(128 * 1024);

    assert!(loader.register_theory(desc).is_ok());
    assert!(loader.is_registered("arithmetic"));
    assert!(!loader.is_loaded("arithmetic"));
}

#[test]
fn test_empty_name_rejected() {
    let mut loader = LazyLoader::new();
    let desc = TheoryDescriptor::new("");

    assert!(loader.register_theory(desc).is_err());
}

#[test]
fn test_memory_tracking() {
    let loader = LazyLoader::with_memory_budget(1024 * 1024);
    assert_eq!(loader.max_memory_budget, 1024 * 1024);
    assert_eq!(loader.memory_usage(), 0);
}

#[test]
fn test_load_stats() {
    let loader = LazyLoader::new();
    let stats = loader.get_stats();

    assert_eq!(stats.registered_count, 0);
    assert_eq!(stats.loaded_count, 0);
    assert_eq!(stats.memory_usage_bytes, 0);
}

/// `check_dependency_cycle` used to recurse once per dependency level, so
/// the cycle detector died on a deep *acyclic* graph before it could report
/// anything – on a 1 MiB WASM stack, where that is an unrecoverable trap.
/// A stack overflow aborts the process rather than failing a test, so
/// *returning at all* is the assertion.
///
/// What a recursive implementation trips over is the bytes-per-frame budget
/// `stack_size / depth`, not either number alone. So the WASM-native pair of
/// 1 MiB and a 100,000-long chain is scaled down by 8, to a 128 KiB stack
/// and a 12,500-long chain: the same ~10 bytes per frame, at an eighth of
/// the allocation. The two constants are deliberately tied – restoring the
/// longer chain without also restoring the larger stack would silently stop
/// this test from catching a recursive rewrite.
#[test]
fn deep_acyclic_dependency_chain_is_walked_without_recursion() {
    std::thread::Builder::new()
        .name("wasm_deep_deps".to_string())
        .stack_size(1 << 17)
        .spawn(|| {
            let depth = 12_500;
            let mut loader = LazyLoader::new();
            for level in 0..depth {
                loader
                    .register_theory(
                        TheoryDescriptor::new(format!("t{level}"))
                            .with_dependency(format!("t{}", level + 1)),
                    )
                    .expect("registration should succeed");
            }
            loader
                .register_theory(TheoryDescriptor::new(format!("t{depth}")))
                .expect("registration should succeed");

            let mut visited = HashSet::new();
            let mut rec_stack = Vec::new();
            loader
                .check_dependency_cycle("t0", &mut visited, &mut rec_stack)
                .expect("an acyclic chain must not be reported as cyclic");
            assert_eq!(visited.len(), depth + 1);
            assert!(rec_stack.is_empty());

            // Dependencies first, requested theory last.
            let order = loader
                .dependency_load_order("t0")
                .expect("every theory is registered");
            assert_eq!(order.len(), depth + 1);
            assert_eq!(
                order.first().map(String::as_str),
                Some(format!("t{depth}").as_str())
            );
            assert_eq!(order.last().map(String::as_str), Some("t0"));
        })
        .expect("test thread should spawn")
        .join()
        .expect("test thread should not panic");
}

/// Semantic pin: a genuine cycle is still reported as one.
#[test]
fn dependency_cycle_is_still_detected() {
    let mut loader = LazyLoader::new();
    for (name, dep) in [("a", "b"), ("b", "c"), ("c", "a")] {
        loader
            .register_theory(TheoryDescriptor::new(name).with_dependency(dep))
            .expect("registration should succeed");
    }

    let mut visited = HashSet::new();
    let mut rec_stack = Vec::new();
    let result = loader.check_dependency_cycle("a", &mut visited, &mut rec_stack);
    assert!(matches!(result, Err(LoadError::DependencyCycle(_))));
}
