//! `tests`: tests for `reserved`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn families_do_not_match_user_names_or_other_tags() {
    let name = reserved_name("sk", "17");
    assert!(is_reserved_tag(&name, "sk"));
    assert!(!is_reserved_tag(&name, "skf"));
    assert!(!is_reserved_tag("sk!17", "sk"));
    assert!(CONST_ARRAY_FUNC.starts_with(RESERVED_PREFIX));
    assert!(ARRAY_EXT_WITNESS_PREFIX.starts_with(RESERVED_PREFIX));
    assert!(ARRAY_OFF_CHAIN_PREFIX.starts_with(RESERVED_PREFIX));
    assert!(is_encoder_proxy(&reserved_name("ite", "17")));
    assert!(is_encoder_proxy(&reserved_name("arith-proxy", "3")));
    assert!(!is_encoder_proxy("__nixie_ite_17"));
    assert!(!is_encoder_proxy("$price"));
    assert!(!is_encoder_proxy(&reserved_name("sk", "17")));
}
