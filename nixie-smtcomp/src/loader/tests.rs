//! `tests`: tests for `loader`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_expected_status_from_str() {
    assert_eq!(ExpectedStatus::parse("sat"), Some(ExpectedStatus::Sat));
    assert_eq!(ExpectedStatus::parse("unsat"), Some(ExpectedStatus::Unsat));
    assert_eq!(
        ExpectedStatus::parse("unknown"),
        Some(ExpectedStatus::Unknown)
    );
    assert_eq!(ExpectedStatus::parse("SAT"), Some(ExpectedStatus::Sat));
    assert_eq!(ExpectedStatus::parse("invalid"), None);
}

#[test]
fn test_extract_logic_from_content() {
    let content = "(set-logic QF_LIA)\n(declare-const x Int)";
    assert_eq!(
        Loader::extract_logic_from_content(content),
        Some("QF_LIA".to_string())
    );

    let content_spaces = "(set-logic   QF_BV  )";
    assert_eq!(
        Loader::extract_logic_from_content(content_spaces),
        Some("QF_BV".to_string())
    );
}

#[test]
fn test_extract_status_from_content() {
    let content = "(set-info :status sat)\n(declare-const x Int)";
    assert_eq!(
        Loader::extract_status_from_content(content),
        Some(ExpectedStatus::Sat)
    );

    let content_unsat = "(set-info :status unsat)";
    assert_eq!(
        Loader::extract_status_from_content(content_unsat),
        Some(ExpectedStatus::Unsat)
    );
}

#[test]
fn test_loader_config_builder() {
    let config = LoaderConfig::new("/tmp/benchmarks")
        .with_extension(".smt2")
        .with_max_file_size(5 * 1024 * 1024)
        .with_logics(vec!["QF_LIA".to_string()])
        .with_max_files(100)
        .with_recursive(false);

    assert_eq!(config.root_dir, PathBuf::from("/tmp/benchmarks"));
    assert_eq!(config.extension, ".smt2");
    assert_eq!(config.max_file_size, 5 * 1024 * 1024);
    assert_eq!(config.logic_filter, vec!["QF_LIA".to_string()]);
    assert_eq!(config.max_files, 100);
    assert!(!config.recursive);
}

/// Build a unique per-test temporary directory under [`std::env::temp_dir`].
///
/// The directory is seeded with the process id and the test-provided tag
/// to avoid collisions when tests run in parallel or are re-run quickly.
fn unique_temp_dir(tag: &str) -> PathBuf {
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("nixie_smtcomp_parse_cache_{pid}_{tag}"));
    // Best-effort cleanup of any previous run.
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("failed to create temp dir");
    dir
}

/// Write a benchmark file and return its metadata as it would be
/// produced by [`Loader::load_file`], without going through discovery.
fn write_bench(dir: &Path, name: &str, body: &str) -> BenchmarkMeta {
    let path = dir.join(name);
    fs::write(&path, body).expect("failed to write benchmark fixture");
    let size = fs::metadata(&path).expect("metadata for fixture").len();
    BenchmarkMeta {
        path,
        logic: Some("QF_LIA".to_string()),
        expected_status: None,
        file_size: size,
        category: None,
        structural_features: None,
    }
}

#[test]
fn test_parse_cache_hit() {
    let dir = unique_temp_dir("hit");
    let meta = write_bench(
        &dir,
        "bench_hit.smt2",
        "(set-logic QF_LIA)\n(assert (= 1 1))\n(check-sat)\n",
    );

    let cache = Arc::new(ParseCache::new());
    let loader = Loader::new(LoaderConfig::new(&dir)).with_cache(Arc::clone(&cache));

    let first = loader
        .load_cached(&meta)
        .expect("initial load should succeed");
    let second = loader
        .load_cached(&meta)
        .expect("second load should hit cache");

    assert!(
        Arc::ptr_eq(&first, &second),
        "second load must return the cached Arc"
    );
    assert_eq!(cache.len(), 1);

    // Cleanup
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_parse_cache_miss_on_file_mutation() {
    let dir = unique_temp_dir("mutate");
    let meta = write_bench(
        &dir,
        "bench_mutate.smt2",
        "(set-logic QF_LIA)\n(assert (= 1 1))\n(check-sat)\n",
    );

    let cache = Arc::new(ParseCache::new());
    let loader = Loader::new(LoaderConfig::new(&dir)).with_cache(Arc::clone(&cache));

    let first = loader
        .load_cached(&meta)
        .expect("initial load should succeed");

    // Mutate the file. We force a distinguishable `mtime` by first
    // rewinding the file's mtime to the past, then touching it with
    // new content. This defeats second-granularity mtime backends.
    let past = SystemTime::now() - std::time::Duration::from_secs(10);
    {
        let f = fs::File::create(&meta.path).expect("reopen for mutation");
        f.set_modified(past).expect("rewind mtime");
    }
    // Now write new content, which updates both the mtime and the size.
    fs::write(
        &meta.path,
        "(set-logic QF_LIA)\n(assert (= 2 2))\n(assert (= 3 3))\n(check-sat)\n",
    )
    .expect("rewrite fixture");

    // Refresh the metadata size so the meta matches the new file; the
    // cache itself re-reads size/mtime from the filesystem, so the
    // in-struct `file_size` is informational here, but keeping it in
    // sync mirrors real callers.
    let mut meta_v2 = meta.clone();
    meta_v2.file_size = fs::metadata(&meta.path)
        .expect("metadata after mutation")
        .len();

    let second = loader
        .load_cached(&meta_v2)
        .expect("post-mutation load should succeed");

    assert!(
        !Arc::ptr_eq(&first, &second),
        "after mutation the cache must return a fresh Arc"
    );
    assert!(
        second.content.contains("(= 2 2)"),
        "post-mutation content must reflect the new bytes, got: {}",
        second.content
    );
    assert_eq!(
        cache.len(),
        1,
        "stale entry should be replaced, not stacked"
    );

    // Cleanup
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_extract_logic_falls_back_to_detector() {
    // File has no `(set-logic ...)` header but declares an Int sort.
    // The automatic detector must fill in QF_LIA.
    let dir = unique_temp_dir("detect_qf_lia");
    let path = dir.join("detect.smt2");
    fs::write(
        &path,
        "(declare-const x Int)\n(assert (>= x 0))\n(check-sat)\n",
    )
    .expect("failed to write fixture");

    let loader = Loader::new(LoaderConfig::new(&dir));
    let logic = loader.extract_logic_from_path(&path);
    assert_eq!(logic.as_deref(), Some("QF_LIA"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_extract_logic_prefers_explicit_header() {
    // Explicit `(set-logic UFLIA)` must win over inference even when
    // the content would otherwise map to QF_LIA.
    let dir = unique_temp_dir("explicit_wins");
    let path = dir.join("explicit.smt2");
    fs::write(
        &path,
        "(set-logic UFLIA)\n(declare-const x Int)\n(assert (>= x 0))\n(check-sat)\n",
    )
    .expect("failed to write fixture");

    let loader = Loader::new(LoaderConfig::new(&dir));
    let logic = loader.extract_logic_from_path(&path);
    assert_eq!(logic.as_deref(), Some("UFLIA"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_parse_cache_lru_eviction() {
    let dir = unique_temp_dir("lru");
    let meta_a = write_bench(&dir, "a.smt2", "(set-logic QF_LIA)\n; A\n(check-sat)\n");
    let meta_b = write_bench(&dir, "b.smt2", "(set-logic QF_LIA)\n; B\n(check-sat)\n");
    let meta_c = write_bench(&dir, "c.smt2", "(set-logic QF_LIA)\n; C\n(check-sat)\n");

    let cache = Arc::new(ParseCache::with_capacity(2));
    assert_eq!(cache.capacity(), 2);
    let loader = Loader::new(LoaderConfig::new(&dir)).with_cache(Arc::clone(&cache));

    let a_first = loader.load_cached(&meta_a).expect("load a");
    let _b_first = loader.load_cached(&meta_b).expect("load b");

    // Touching `a` bumps it to most-recent, so `b` should be the LRU victim.
    let a_touch = loader.load_cached(&meta_a).expect("re-load a");
    assert!(
        Arc::ptr_eq(&a_first, &a_touch),
        "a should still be cached after touching"
    );

    // Loading `c` should now evict `b`.
    let _c_first = loader.load_cached(&meta_c).expect("load c");
    assert_eq!(cache.len(), 2, "cache must stay at capacity after eviction");

    // `b` is gone – a fresh load must produce a new Arc.
    let b_second = loader
        .load_cached(&meta_b)
        .expect("reload b after eviction");
    // We cannot compare against the first Arc for `b` because that would
    // require retaining both the "before" and "after" Arcs. Instead, we
    // assert the cache state indirectly: `a` should now be the LRU victim
    // after `c` and `b` became the two most-recent entries. Loading a
    // fourth file should evict `a`.
    let meta_d = write_bench(&dir, "d.smt2", "(set-logic QF_LIA)\n; D\n(check-sat)\n");
    let _d_first = loader.load_cached(&meta_d).expect("load d");
    let a_second = loader
        .load_cached(&meta_a)
        .expect("reload a after eviction");
    assert!(
        !Arc::ptr_eq(&a_first, &a_second),
        "a should have been evicted and re-parsed"
    );
    // Silence unused-binding lints on values used only for their side effects.
    let _ = b_second;

    // Cleanup
    let _ = fs::remove_dir_all(&dir);
}
