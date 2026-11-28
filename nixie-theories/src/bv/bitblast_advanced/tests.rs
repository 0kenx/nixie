//! `tests`: tests for `bitblast_advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_bitblaster_creation() {
    let blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    assert_eq!(blaster.stats().aig_nodes_created, 0);
}

#[test]
fn test_create_constant() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let bits = blaster.create_constant(0b1010, 4);
    assert_eq!(bits.len(), 4);
}

#[test]
fn test_encode_add() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(5, 8);
    let b = blaster.create_constant(3, 8);

    let result = blaster.encode_add(&a, &b);
    assert_eq!(result.len(), 8);
}

#[test]
fn test_encode_mul_simple() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(4, 4);
    let b = blaster.create_constant(3, 4);

    let result = blaster.encode_mul(&a, &b);
    assert_eq!(result.len(), 4);
}

#[test]
fn test_polarity_merge() {
    let p1 = Polarity::Positive;
    let p2 = Polarity::Negative;
    assert_eq!(p1.merge(p2), Polarity::Both);

    let p3 = Polarity::Positive;
    let p4 = Polarity::Positive;
    assert_eq!(p3.merge(p4), Polarity::Positive);
}

#[test]
fn test_polarity_flip() {
    assert_eq!(Polarity::Positive.flip(), Polarity::Negative);
    assert_eq!(Polarity::Negative.flip(), Polarity::Positive);
    assert_eq!(Polarity::Both.flip(), Polarity::Both);
}

#[test]
fn test_cut_trivial() {
    let node = NodeId::new(42);
    let cut = AigCut::trivial(node);
    assert_eq!(cut.size(), 1);
    assert_eq!(cut.root, node);
}

#[test]
fn test_encode_bitwise_ops() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(0b1100, 4);
    let b = blaster.create_constant(0b1010, 4);

    let and_result = blaster.encode_and(&a, &b);
    assert_eq!(and_result.len(), 4);

    let or_result = blaster.encode_or(&a, &b);
    assert_eq!(or_result.len(), 4);

    let xor_result = blaster.encode_xor(&a, &b);
    assert_eq!(xor_result.len(), 4);
}

#[test]
fn test_encode_shifts() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(0b1100, 4);

    let shl = blaster.encode_shl(&a, 1);
    assert_eq!(shl.len(), 4);

    let lshr = blaster.encode_lshr(&a, 1);
    assert_eq!(lshr.len(), 4);

    let ashr = blaster.encode_ashr(&a, 1);
    assert_eq!(ashr.len(), 4);
}

#[test]
fn test_encode_extract_concat() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(0b11001100, 8);

    let extracted = blaster.encode_extract(&a, 5, 2);
    assert_eq!(extracted.len(), 4);

    let low = blaster.create_constant(0b1010, 4);
    let high = blaster.create_constant(0b0101, 4);
    let concatenated = blaster.encode_concat(&high, &low);
    assert_eq!(concatenated.len(), 8);
}

#[test]
fn test_encode_extensions() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let a = blaster.create_constant(0b1100, 4);

    let zero_ext = blaster.encode_zero_extend(&a, 4);
    assert_eq!(zero_ext.len(), 8);

    let sign_ext = blaster.encode_sign_extend(&a, 4);
    assert_eq!(sign_ext.len(), 8);
}

#[test]
fn test_cost_estimation() {
    let mut blaster = AdvancedBitBlaster::new(BitBlastConfig::default());
    let term = TermId::new(1);

    let cost = blaster.estimate_blast_cost(term, 32);
    assert!(cost > 0.0);

    // Cost should be cached
    let cost2 = blaster.estimate_blast_cost(term, 32);
    assert_eq!(cost, cost2);
}
