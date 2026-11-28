//! `tests`: tests for `bdd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_bdd_constants() {
    let manager = BddManager::new();
    assert_eq!(manager.constant_false(), BDD_FALSE);
    assert_eq!(manager.constant_true(), BDD_TRUE);
}

#[test]
fn test_bdd_variable() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assert!(manager.eval(x, &assignment));

    assignment.insert(0, false);
    assert!(!manager.eval(x, &assignment));
}

/// Build the conjunction `x0 ∧ x1 ∧ … ∧ x_{n-1}` directly, bottom-up.
/// Going through `and` would be O(n²); `make_node` gives an n-node,
/// n-high diagram in O(n).
fn conjunction_chain(manager: &mut BddManager, vars: u32) -> NodeId {
    let mut node = BDD_TRUE;
    for var in (0..vars).rev() {
        node = manager.make_node(var, BDD_FALSE, node);
    }
    node
}

/// A 100_000-variable-high BDD negated on a 1 MiB stack. The recursive
/// form descended once per level and aborted the process; returning at
/// all is the assertion. Double negation pins the result.
#[test]
fn test_not_deep_diagram_does_not_overflow() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let mut manager = BddManager::new();
        let chain = conjunction_chain(&mut manager, 100_000);
        let negated = manager.not(chain);
        (negated != chain, manager.not(negated) == chain)
    });
    let (differs, involutive) = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(result)) => result,
        _ => panic!("deep-BDD negation worker thread did not complete"),
    };
    assert!(differs);
    assert!(involutive);
}

/// Same depth, through `apply` (`and`) and `ite`.
#[test]
fn test_apply_and_ite_deep_diagram_do_not_overflow() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let mut manager = BddManager::new();
        let chain = conjunction_chain(&mut manager, 100_000);
        let shifted = {
            let mut node = BDD_TRUE;
            for var in (0..100_000u32).rev() {
                node = manager.make_node(var, node, BDD_FALSE);
            }
            node
        };
        let conj = manager.and(chain, shifted);
        let selected = manager.ite(chain, shifted, BDD_FALSE);
        (conj, selected)
    });
    let (conj, selected) = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(result)) => result,
        _ => panic!("deep-BDD apply/ite worker thread did not complete"),
    };
    // `chain` requires every variable true, `shifted` every variable
    // false, so both operations yield the empty function.
    assert_eq!(conj, BDD_FALSE);
    assert_eq!(selected, BDD_FALSE);
}

/// A 40-variable parity (XOR) BDD has ~80 nodes but 2^40 tree
/// unfoldings. Without a computed table `not` re-expands every shared
/// node and never returns; this test simply has to finish.
#[test]
fn test_not_on_parity_bdd_uses_computed_table() {
    let mut manager = BddManager::new();
    let mut parity = BDD_FALSE;
    for var in 0..40 {
        let x = manager.variable(var);
        parity = manager.xor(parity, x);
    }
    let negated = manager.not(parity);
    assert_ne!(negated, parity);
    assert_eq!(manager.not(negated), parity);

    // Semantic pin: !parity(x) == parity(x) xor 1.
    let complement = manager.xor(parity, BDD_TRUE);
    assert_eq!(negated, complement);
}

#[test]
fn test_bdd_not() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let not_x = manager.not(x);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assert!(!manager.eval(not_x, &assignment));

    assignment.insert(0, false);
    assert!(manager.eval(not_x, &assignment));
}

#[test]
fn test_bdd_and() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(1);
    let x_and_y = manager.and(x, y);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assignment.insert(1, true);
    assert!(manager.eval(x_and_y, &assignment));

    assignment.insert(0, false);
    assert!(!manager.eval(x_and_y, &assignment));
}

#[test]
fn test_bdd_or() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(1);
    let x_or_y = manager.or(x, y);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, false);
    assignment.insert(1, false);
    assert!(!manager.eval(x_or_y, &assignment));

    assignment.insert(0, true);
    assert!(manager.eval(x_or_y, &assignment));
}

#[test]
fn test_bdd_xor() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(1);
    let x_xor_y = manager.xor(x, y);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assignment.insert(1, true);
    assert!(!manager.eval(x_xor_y, &assignment));

    assignment.insert(0, true);
    assignment.insert(1, false);
    assert!(manager.eval(x_xor_y, &assignment));
}

#[test]
fn test_bdd_ite() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(1);
    let z = manager.variable(2);

    // if x then y else z
    let result = manager.ite(x, y, z);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assignment.insert(1, true);
    assignment.insert(2, false);
    assert!(manager.eval(result, &assignment)); // x=T, y=T => T

    assignment.insert(0, false);
    assignment.insert(1, true);
    assignment.insert(2, false);
    assert!(!manager.eval(result, &assignment)); // x=F, z=F => F
}

#[test]
fn test_bdd_implies() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(1);
    let x_implies_y = manager.implies(x, y);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    assignment.insert(1, false);
    assert!(!manager.eval(x_implies_y, &assignment));

    assignment.insert(0, false);
    assignment.insert(1, false);
    assert!(manager.eval(x_implies_y, &assignment));
}

#[test]
fn test_bdd_sharing() {
    let mut manager = BddManager::new();
    let x = manager.variable(0);
    let y = manager.variable(0); // Same variable
    assert_eq!(x, y); // Should return the same node
}

// ZDD tests
#[test]
fn test_zdd_empty_and_base() {
    let manager = ZddManager::new();
    assert_eq!(manager.empty(), ZDD_EMPTY);
    assert_eq!(manager.base(), ZDD_BASE);
    assert_eq!(manager.count(ZDD_EMPTY), 0);
    assert_eq!(manager.count(ZDD_BASE), 1);
}

#[test]
fn test_zdd_singleton() {
    let mut manager = ZddManager::new();
    let x = manager.singleton(0);
    assert_eq!(manager.count(x), 1); // One set: {0}
    assert_ne!(x, ZDD_EMPTY);
    assert_ne!(x, ZDD_BASE);
}

#[test]
fn test_zdd_union() {
    let mut manager = ZddManager::new();
    let x = manager.singleton(0);
    let y = manager.singleton(1);
    let union = manager.union(x, y);

    // Union of {0} and {1} should give us 2 sets: {0} and {1}
    assert_eq!(manager.count(union), 2);
}

#[test]
fn test_zdd_intersection() {
    let mut manager = ZddManager::new();
    let x = manager.singleton(0);
    let y = manager.singleton(1);
    let intersection = manager.intersection(x, y);

    // Intersection of {0} and {1} should be empty
    assert_eq!(intersection, ZDD_EMPTY);
    assert_eq!(manager.count(intersection), 0);
}

#[test]
fn test_zdd_difference() {
    let mut manager = ZddManager::new();
    let x = manager.singleton(0);
    let y = manager.singleton(1);

    let diff1 = manager.difference(x, y);
    assert_eq!(manager.count(diff1), 1); // {0} - {1} = {0}

    let diff2 = manager.difference(x, x);
    assert_eq!(diff2, ZDD_EMPTY); // {0} - {0} = empty
}

#[test]
fn test_zdd_union_associative() {
    let mut manager = ZddManager::new();
    let x = manager.singleton(0);
    let y = manager.singleton(1);
    let z = manager.singleton(2);

    let xy = manager.union(x, y);
    let xyz1 = manager.union(xy, z);

    let yz = manager.union(y, z);
    let xyz2 = manager.union(x, yz);

    assert_eq!(manager.count(xyz1), manager.count(xyz2));
    assert_eq!(manager.count(xyz1), 3); // Three sets
}

// ADD tests
#[test]
fn test_add_constant() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let five = manager.constant(BigRational::from_integer(BigInt::from(5)));

    let assignment = FxHashMap::default();
    let result = manager.eval(five, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(5)));
}

#[test]
fn test_add_variable() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let x = manager.variable(0);

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    let result = manager.eval(x, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(1)));

    assignment.insert(0, false);
    let result = manager.eval(x, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(0)));
}

#[test]
fn test_add_addition() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let three = manager.constant(BigRational::from_integer(BigInt::from(3)));
    let five = manager.constant(BigRational::from_integer(BigInt::from(5)));
    let sum = manager.add(three, five);

    let assignment = FxHashMap::default();
    let result = manager.eval(sum, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(8)));
}

#[test]
fn test_add_multiplication() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let three = manager.constant(BigRational::from_integer(BigInt::from(3)));
    let five = manager.constant(BigRational::from_integer(BigInt::from(5)));
    let product = manager.mul(three, five);

    let assignment = FxHashMap::default();
    let result = manager.eval(product, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(15)));
}

#[test]
fn test_add_max_min() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let three = manager.constant(BigRational::from_integer(BigInt::from(3)));
    let five = manager.constant(BigRational::from_integer(BigInt::from(5)));

    let max_val = manager.max(three, five);
    let min_val = manager.min(three, five);

    let assignment = FxHashMap::default();
    assert_eq!(
        manager.eval(max_val, &assignment),
        BigRational::from_integer(BigInt::from(5))
    );
    assert_eq!(
        manager.eval(min_val, &assignment),
        BigRational::from_integer(BigInt::from(3))
    );
}

#[test]
fn test_add_scale() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let x = manager.variable(0);
    let scaled = manager.scale(x, &BigRational::from_integer(BigInt::from(5)));

    let mut assignment = FxHashMap::default();
    assignment.insert(0, true);
    let result = manager.eval(scaled, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(5)));

    assignment.insert(0, false);
    let result = manager.eval(scaled, &assignment);
    assert_eq!(result, BigRational::from_integer(BigInt::from(0)));
}

#[test]
fn test_add_sharing() {
    use num_bigint::BigInt;
    let mut manager = AddManager::new();
    let x = manager.constant(BigRational::from_integer(BigInt::from(5)));
    let y = manager.constant(BigRational::from_integer(BigInt::from(5)));
    assert_eq!(x, y); // Should return the same node
}
