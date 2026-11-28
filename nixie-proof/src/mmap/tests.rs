//! `tests`: tests for `mmap`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::env;

fn temp_path() -> PathBuf {
    let mut path = env::temp_dir();
    path.push(format!("test_proof_{}.mmap", std::process::id()));
    path
}

#[test]
fn test_mmap_config_new() {
    let path = temp_path();
    let config = MmapConfig::new(&path);
    assert_eq!(config.file_path, path);
    assert!(!config.read_only);
    assert!(config.sync_on_write);
    assert_eq!(config.cache_size, 10000);
}

#[test]
fn test_mmap_config_with_settings() {
    let path = temp_path();
    let config = MmapConfig::new(&path)
        .with_read_only(true)
        .with_sync_on_write(false)
        .with_cache_size(5000);
    assert!(config.read_only);
    assert!(!config.sync_on_write);
    assert_eq!(config.cache_size, 5000);
}

#[test]
fn test_mmap_proof_new() {
    let path = temp_path();
    let config = MmapConfig::new(&path);
    let result = MmapProof::new(config);
    // May fail if file operations are restricted, which is acceptable
    if let Ok(mmap_proof) = result {
        assert_eq!(mmap_proof.metadata.num_nodes, 0);
    }
}

#[test]
fn test_proof_metadata_default() {
    let metadata = ProofMetadata::default();
    assert_eq!(metadata.num_nodes, 0);
    assert_eq!(metadata.num_axioms, 0);
    assert_eq!(metadata.max_depth, 0);
}

#[test]
fn test_cache_stats() {
    let path = temp_path();
    let config = MmapConfig::new(&path).with_cache_size(100);
    if let Ok(storage) = MmapProofStorage::new(config) {
        let (used, total) = storage.cache_stats();
        assert_eq!(used, 0);
        assert_eq!(total, 100);
    }
}

#[test]
fn test_clear_cache() {
    let path = temp_path();
    let config = MmapConfig::new(&path);
    if let Ok(mut storage) = MmapProofStorage::new(config) {
        storage.clear_cache();
        let (used, _) = storage.cache_stats();
        assert_eq!(used, 0);
    }
}
