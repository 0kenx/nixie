use super::*;

#[test]
fn reconstructs_only_matching_quotients_and_remainders() {
    let mut m = TermManager::new();
    for width in [1, 9, 32, 33, 65, 127] {
        let sort = m.sorts.bitvec(width);
        let x = m.mk_var("x", sort);
        let d = m.mk_var("d", sort);
        let y = m.mk_var("y", sort);
        let unsigned = m.mk_bv_udiv(x, d);
        let signed = m.mk_bv_sdiv(x, d);
        let ur = m.mk_bv_urem(x, d);
        let sr = m.mk_bv_srem(x, d);
        let up = m.mk_bv_mul(d, unsigned);
        let sp = m.mk_bv_mul(signed, d);
        for (product, remainder) in [(up, ur), (sp, sr)] {
            assert_eq!(m.mk_bv_add(product, remainder), x);
            assert_eq!(m.mk_bv_add(remainder, product), x);
        }
        assert_ne!(m.mk_bv_add(up, sr), x);
        assert_ne!(m.mk_bv_add(sp, ur), x);
        let wrong_factor = m.mk_bv_mul(unsigned, y);
        let wrong_divisor = m.mk_bv_urem(x, y);
        let wrong_dividend = m.mk_bv_urem(y, d);
        assert_ne!(m.mk_bv_add(wrong_factor, ur), x);
        assert_ne!(m.mk_bv_add(up, wrong_divisor), x);
        assert_ne!(m.mk_bv_add(up, wrong_dividend), y);
    }
}
