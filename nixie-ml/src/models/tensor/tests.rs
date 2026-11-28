//! `tests`: tests for `tensor`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tensor_creation() {
    let t = Tensor::zeros(&[2, 3]);
    assert_eq!(t.size(), 6);
    assert_eq!(t.shape(), &[2, 3]);
    assert!(t.data.iter().all(|&x| x == 0.0));
}

#[test]
fn test_tensor_ones() {
    let t = Tensor::ones(&[3, 2]);
    assert_eq!(t.size(), 6);
    assert!(t.data.iter().all(|&x| x == 1.0));
}

#[test]
fn test_tensor_from_vec() {
    let data = vec![1.0, 2.0, 3.0, 4.0];
    let t = Tensor::from_vec(data.clone(), &[2, 2]).expect("test operation should succeed");
    assert_eq!(t.data, data);
    assert_eq!(t.shape(), &[2, 2]);
}

#[test]
fn test_tensor_from_vec_mismatch() {
    let data = vec![1.0, 2.0, 3.0];
    let result = Tensor::from_vec(data, &[2, 2]);
    assert!(result.is_err());
}

#[test]
fn test_tensor_from_slice() {
    let data = &[1.0, 2.0, 3.0];
    let t = Tensor::from_slice(data);
    assert_eq!(t.data, data);
    assert_eq!(t.shape(), &[3]);
}

#[test]
fn test_tensor_random_uniform() {
    let t = Tensor::random_uniform(&[100], 0.0, 1.0);
    assert_eq!(t.size(), 100);
    assert!(t.data.iter().all(|&x| (0.0..=1.0).contains(&x)));
}

#[test]
fn test_tensor_random_normal() {
    let t = Tensor::random_normal(&[1000], 0.0, 1.0);
    let mean = t.mean();
    let std = t.std();

    // Check if mean and std are roughly correct (within reasonable tolerance)
    assert!((mean - 0.0).abs() < 0.1);
    assert!((std - 1.0).abs() < 0.2);
}

#[test]
fn test_tensor_reshape() {
    let mut t = Tensor::zeros(&[2, 3]);
    assert!(t.reshape(&[3, 2]).is_ok());
    assert_eq!(t.shape(), &[3, 2]);

    assert!(t.reshape(&[2, 2]).is_err());
}

#[test]
fn test_tensor_get_set() {
    let mut t = Tensor::zeros(&[3]);
    t.set(1, 5.0).expect("test operation should succeed");
    assert_eq!(t.get(1), Some(5.0));
}

#[test]
fn test_tensor_fill() {
    let mut t = Tensor::zeros(&[3, 2]);
    t.fill(7.0);
    assert!(t.data.iter().all(|&x| x == 7.0));
}

#[test]
fn test_tensor_map() {
    let t = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let t2 = t.map(|x| x * 2.0);
    assert_eq!(t2.data, vec![2.0, 4.0, 6.0]);
}

#[test]
fn test_tensor_map_inplace() {
    let mut t = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    t.map_inplace(|x| x * 2.0);
    assert_eq!(t.data, vec![2.0, 4.0, 6.0]);
}

#[test]
fn test_tensor_has_nan_or_inf() {
    let t1 = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    assert!(!t1.has_nan_or_inf());

    let t2 = Tensor::from_slice(&[1.0, f64::NAN, 3.0]);
    assert!(t2.has_nan_or_inf());

    let t3 = Tensor::from_slice(&[1.0, f64::INFINITY, 3.0]);
    assert!(t3.has_nan_or_inf());
}

#[test]
fn test_tensor_clip() {
    let mut t = Tensor::from_slice(&[-2.0, 0.0, 5.0, 10.0]);
    t.clip(0.0, 5.0);
    assert_eq!(t.data, vec![0.0, 0.0, 5.0, 5.0]);
}

#[test]
fn test_tensor_add() {
    let t1 = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let t2 = Tensor::from_slice(&[4.0, 5.0, 6.0]);
    let result = t1.add(&t2).expect("test operation should succeed");
    assert_eq!(result.data, vec![5.0, 7.0, 9.0]);
}

#[test]
fn test_tensor_sub() {
    let t1 = Tensor::from_slice(&[4.0, 5.0, 6.0]);
    let t2 = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let result = t1.sub(&t2).expect("test operation should succeed");
    assert_eq!(result.data, vec![3.0, 3.0, 3.0]);
}

#[test]
fn test_tensor_mul() {
    let t1 = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let t2 = Tensor::from_slice(&[2.0, 3.0, 4.0]);
    let result = t1.mul(&t2).expect("test operation should succeed");
    assert_eq!(result.data, vec![2.0, 6.0, 12.0]);
}

#[test]
fn test_tensor_scale() {
    let t = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let result = t.scale(2.0);
    assert_eq!(result.data, vec![2.0, 4.0, 6.0]);
}

#[test]
fn test_tensor_dot() {
    let t1 = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let t2 = Tensor::from_slice(&[4.0, 5.0, 6.0]);
    let result = t1.dot(&t2).expect("test operation should succeed");
    assert_eq!(result, 32.0); // 1*4 + 2*5 + 3*6 = 4 + 10 + 18 = 32
}

#[test]
fn test_tensor_matmul_vec() {
    // Matrix: [[1, 2], [3, 4]]
    let mat =
        Tensor::from_vec(vec![1.0, 2.0, 3.0, 4.0], &[2, 2]).expect("test operation should succeed");
    let vec = Tensor::from_slice(&[5.0, 6.0]);

    let result = mat.matmul_vec(&vec).expect("test operation should succeed");
    // [1*5 + 2*6, 3*5 + 4*6] = [17, 39]
    assert_eq!(result.data, vec![17.0, 39.0]);
}

#[test]
fn test_tensor_sum() {
    let t = Tensor::from_slice(&[1.0, 2.0, 3.0, 4.0]);
    assert_eq!(t.sum(), 10.0);
}

#[test]
fn test_tensor_mean() {
    let t = Tensor::from_slice(&[1.0, 2.0, 3.0, 4.0]);
    assert_eq!(t.mean(), 2.5);
}

#[test]
fn test_tensor_std() {
    let t = Tensor::from_slice(&[1.0, 2.0, 3.0, 4.0, 5.0]);
    let std = t.std();
    // Approximate standard deviation
    assert!((std - 1.414).abs() < 0.01);
}

#[test]
fn test_tensor_norm() {
    let t = Tensor::from_slice(&[3.0, 4.0]);
    assert_eq!(t.norm(), 5.0); // sqrt(9 + 16) = 5
}
