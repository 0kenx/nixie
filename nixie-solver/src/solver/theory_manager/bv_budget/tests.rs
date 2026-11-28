//! `tests`: tests for `bv_budget`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::effective_bv_embedded_check_ceiling;

#[test]
fn upstream_cap_can_only_be_lowered() {
    assert_eq!(effective_bv_embedded_check_ceiling(0), 250_000);
    assert_eq!(effective_bv_embedded_check_ceiling(20_000), 20_000);
    assert_eq!(effective_bv_embedded_check_ceiling(u64::MAX), 250_000);
}
