//! `tests`: tests for `pcc`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_pcc_creation() {
    let pcc = ProofCarryingCode::new("fn safe_add(a: i32, b: i32) -> i32 { a + b }");
    assert_eq!(pcc.total_vc_count(), 0);
    assert_eq!(pcc.verified_count(), 0);
    assert!(pcc.is_complete());
}

#[test]
fn test_add_property() {
    let mut pcc = ProofCarryingCode::new("code");
    pcc.add_property(SafetyProperty::MemorySafety);
    assert_eq!(pcc.properties().len(), 1);
}

#[test]
fn test_add_vc() {
    let mut pcc = ProofCarryingCode::new("code");
    let vc = VerificationCondition {
        id: "vc1".to_string(),
        property: SafetyProperty::TypeSafety,
        condition: "typeof(x) = int".to_string(),
        location: CodeLocation {
            function: "main".to_string(),
            label: Some("entry".to_string()),
            line: Some(10),
        },
    };
    pcc.add_vc(vc);
    assert_eq!(pcc.total_vc_count(), 1);
    assert!(!pcc.is_complete());
}

#[test]
fn test_attach_proof() {
    let mut pcc = ProofCarryingCode::new("code");
    let vc = VerificationCondition {
        id: "vc1".to_string(),
        property: SafetyProperty::TypeSafety,
        condition: "typeof(x) = int".to_string(),
        location: CodeLocation {
            function: "main".to_string(),
            label: None,
            line: Some(5),
        },
    };
    pcc.add_vc(vc);

    let proof_node = pcc.proof_mut().add_axiom("typeof(x) = int");
    pcc.attach_proof("vc1", proof_node);

    assert!(pcc.is_complete());
    assert_eq!(pcc.verified_count(), 1);
    assert_eq!(pcc.vc_status("vc1"), VcStatus::Verified);
    assert!(pcc.to_certificate().contains("VERIFIED"));
}

#[test]
fn test_attach_proof_unrelated_conclusion_is_not_verified() {
    // PF-04 regression: attaching a proof whose conclusion does not
    // match the VC's condition must not be reported as VERIFIED.
    let mut pcc = ProofCarryingCode::new("code");
    let vc = VerificationCondition {
        id: "vc1".to_string(),
        property: SafetyProperty::TypeSafety,
        condition: "typeof(x) = int".to_string(),
        location: CodeLocation {
            function: "main".to_string(),
            label: None,
            line: Some(5),
        },
    };
    pcc.add_vc(vc);

    // Attach a proof of a completely unrelated fact.
    let proof_node = pcc.proof_mut().add_axiom("1 + 1 = 2");
    pcc.attach_proof("vc1", proof_node);

    assert!(!pcc.is_complete());
    assert_eq!(pcc.verified_count(), 0);
    assert!(matches!(pcc.vc_status("vc1"), VcStatus::Invalid(_)));
    let cert = pcc.to_certificate();
    assert!(!cert.contains("VERIFIED \u{2713}"));
}

#[test]
fn test_attach_proof_dangling_node_is_not_verified() {
    // PF-04 regression: attaching a `ProofNodeId` that does not exist
    // in the underlying proof at all must not be reported as VERIFIED.
    let mut pcc = ProofCarryingCode::new("code");
    let vc = VerificationCondition {
        id: "vc1".to_string(),
        property: SafetyProperty::TypeSafety,
        condition: "typeof(x) = int".to_string(),
        location: CodeLocation {
            function: "main".to_string(),
            label: None,
            line: Some(5),
        },
    };
    pcc.add_vc(vc);

    // No node with this ID was ever added to pcc's proof.
    pcc.attach_proof("vc1", ProofNodeId(42));

    assert!(!pcc.is_complete());
    assert_eq!(pcc.verified_count(), 0);
    assert!(matches!(pcc.vc_status("vc1"), VcStatus::Invalid(_)));
    assert!(!pcc.to_certificate().contains("VERIFIED \u{2713}"));
}

#[test]
fn test_attach_proof_structurally_corrupted_is_not_verified() {
    // PF-04 regression: an attached proof whose premises are corrupted
    // (dangling/forward reference) must not be reported as VERIFIED,
    // even if its top-level conclusion string happens to match the VC.
    let mut pcc = ProofCarryingCode::new("code");
    let vc = VerificationCondition {
        id: "vc1".to_string(),
        property: SafetyProperty::TypeSafety,
        condition: "derived".to_string(),
        location: CodeLocation {
            function: "main".to_string(),
            label: None,
            line: Some(5),
        },
    };
    pcc.add_vc(vc);

    let proof = pcc.proof_mut();
    let ax1 = proof.add_axiom("premise1");
    // Fabricate a bogus premise ID that was never added to the proof.
    let bogus_premise = ProofNodeId(ax1.0 + 999);
    let derived = proof.add_inference("rule", vec![bogus_premise], "derived");

    pcc.attach_proof("vc1", derived);

    assert!(!pcc.is_complete());
    assert_eq!(pcc.verified_count(), 0);
    assert!(matches!(pcc.vc_status("vc1"), VcStatus::Invalid(_)));
    assert!(!pcc.to_certificate().contains("VERIFIED \u{2713}"));
}

#[test]
fn test_pcc_builder() {
    let pcc = PccBuilder::new("safe code")
        .with_property(SafetyProperty::MemorySafety)
        .with_property(SafetyProperty::TypeSafety)
        .with_vc(VerificationCondition {
            id: "vc1".to_string(),
            property: SafetyProperty::MemorySafety,
            condition: "bounds_check(array, index)".to_string(),
            location: CodeLocation {
                function: "access".to_string(),
                label: None,
                line: Some(15),
            },
        })
        .build();

    assert_eq!(pcc.properties().len(), 2);
    assert_eq!(pcc.total_vc_count(), 1);
}

#[test]
fn test_certificate_generation() {
    let mut pcc = ProofCarryingCode::new("test code");
    pcc.add_property(SafetyProperty::MemorySafety);

    let cert = pcc.to_certificate();
    assert!(cert.contains("Proof-Carrying Code Certificate"));
    assert!(cert.contains("MemorySafety"));
}

#[test]
fn test_resource_bounds_display() {
    let prop = SafetyProperty::ResourceBounds {
        memory: Some(1024),
        time: Some(100),
    };
    let s = format!("{}", prop);
    assert!(s.contains("1024"));
    assert!(s.contains("100"));
}

#[test]
fn test_code_location_display() {
    let loc = CodeLocation {
        function: "process".to_string(),
        label: Some("loop_head".to_string()),
        line: Some(42),
    };
    let s = format!("{}", loc);
    assert!(s.contains("process"));
    assert!(s.contains("loop_head"));
    assert!(s.contains("42"));
}
