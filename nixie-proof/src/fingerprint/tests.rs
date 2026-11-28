//! `tests`: tests for `fingerprint`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_fingerprint_generator_new() {
    let generator = FingerprintGenerator::new();
    assert_eq!(generator.bloom_size, 256);
    assert_eq!(generator.num_hash_functions, 3);
}

#[test]
fn test_fingerprint_generator_with_settings() {
    let generator = FingerprintGenerator::new()
        .with_bloom_size(512)
        .with_hash_functions(5);
    assert_eq!(generator.bloom_size, 512);
    assert_eq!(generator.num_hash_functions, 5);
}

#[test]
fn test_generate_fingerprint_empty_proof() {
    let generator = FingerprintGenerator::new();
    let proof = Proof::new();
    let fp = generator.generate(&proof);
    assert_eq!(fp.size_features.num_nodes, 0);
    assert_eq!(fp.size_features.max_depth, 0);
    assert_eq!(fp.size_features.num_axioms, 0);
}

#[test]
fn test_fingerprint_display() {
    let fp = ProofFingerprint {
        structural_hash: 0x1234567890abcdef,
        rule_hash: 0xfedcba0987654321,
        size_features: SizeFeatures {
            num_nodes: 10,
            max_depth: 5,
            num_axioms: 2,
            num_unique_rules: 3,
        },
        bloom_filter: vec![0, 0, 0, 0],
    };
    let display = fp.to_string();
    assert!(display.contains("1234567890abcdef"));
    assert!(display.contains("nodes:10"));
    assert!(display.contains("depth:5"));
}

#[test]
fn test_identical_proofs_same_fingerprint() {
    let generator = FingerprintGenerator::new();
    let mut proof = Proof::new();
    proof.add_axiom("x = x");

    let fp1 = generator.generate(&proof);
    let fp2 = generator.generate(&proof);

    assert_eq!(fp1, fp2);
}

#[test]
fn test_similarity_score_identical() {
    let generator = FingerprintGenerator::new();
    let proof = Proof::new();
    let fp = generator.generate(&proof);

    let score = generator.similarity_score(&fp, &fp);
    assert_eq!(score, 1.0);
}

#[test]
fn test_size_features_similar() {
    let generator = FingerprintGenerator::new();
    let sf1 = SizeFeatures {
        num_nodes: 100,
        max_depth: 10,
        num_axioms: 5,
        num_unique_rules: 3,
    };
    let sf2 = SizeFeatures {
        num_nodes: 105,
        max_depth: 11,
        num_axioms: 5,
        num_unique_rules: 3,
    };
    assert!(generator.size_features_similar(&sf1, &sf2));
}

#[test]
fn test_size_features_dissimilar() {
    let generator = FingerprintGenerator::new();
    let sf1 = SizeFeatures {
        num_nodes: 100,
        max_depth: 10,
        num_axioms: 5,
        num_unique_rules: 3,
    };
    let sf2 = SizeFeatures {
        num_nodes: 200,
        max_depth: 10,
        num_axioms: 5,
        num_unique_rules: 3,
    };
    assert!(!generator.size_features_similar(&sf1, &sf2));
}

#[test]
fn test_fingerprint_database_new() {
    let db = FingerprintDatabase::new();
    assert_eq!(db.len(), 0);
    assert!(db.is_empty());
}

#[test]
fn test_fingerprint_database_add() {
    let mut db = FingerprintDatabase::new();
    let proof = Proof::new();
    db.add_proof("proof1".to_string(), &proof);
    assert_eq!(db.len(), 1);
    assert!(!db.is_empty());
}

#[test]
fn test_fingerprint_database_find_similar() {
    let mut db = FingerprintDatabase::new();
    let proof1 = Proof::new();
    let proof2 = Proof::new();

    db.add_proof("proof1".to_string(), &proof1);

    let similar = db.find_similar(&proof2, 0.9);
    assert_eq!(similar.len(), 1);
    assert_eq!(similar[0].0, "proof1");
    assert_eq!(similar[0].1, 1.0);
}

#[test]
fn test_fingerprint_database_clear() {
    let mut db = FingerprintDatabase::new();
    let proof = Proof::new();
    db.add_proof("proof1".to_string(), &proof);
    db.clear();
    assert!(db.is_empty());
}
