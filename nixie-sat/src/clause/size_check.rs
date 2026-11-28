//! `size_check`: tests for `clause`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
#[test]
fn clause_size() {
    let s = std::mem::size_of::<Clause>();
    tracing::info!("Clause (SmallVec<[Lit;7]>): {} bytes", s);
    assert!(s <= 64, "Clause must fit in 1 cache line, got {} bytes", s);
}
