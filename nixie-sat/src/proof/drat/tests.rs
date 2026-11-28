//! `tests`: tests for `drat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Decode a base-128 varint (little-endian, high bit = continuation).
fn read_varint(bytes: &[u8], i: &mut usize) -> u64 {
    let mut x = 0u64;
    let mut shift = 0u32;
    loop {
        let b = bytes[*i];
        *i += 1;
        x |= ((b & 0x7f) as u64) << shift;
        if b & 0x80 == 0 {
            return x;
        }
        shift += 7;
    }
}
fn decode_lit(x: u64) -> i32 {
    let idx = (x / 2) as i32;
    if x & 1 == 1 { -idx } else { idx }
}

#[test]
fn text_add_and_delete_format() {
    let mut t = DratTracer::open("/tmp/_nixie_drat_text.drat").unwrap();
    t.add_clause(&[1, -2, 3]);
    t.delete_clause(7, false, &[4, 5]);
    t.close(false);
    drop(t);
    let s = std::fs::read_to_string("/tmp/_nixie_drat_text.drat").unwrap();
    assert_eq!(s, "1 -2 3 0\nd 4 5 0\n");
}

#[test]
fn binary_add_and_delete_format() {
    let mut t = DratTracer::open_binary("/tmp/_nixie_drat_bin.drat").unwrap();
    t.add_clause(&[1, -2, 3]);
    t.delete_clause(7, false, &[4, 5]);
    t.close(false);
    drop(t);
    let b = std::fs::read("/tmp/_nixie_drat_bin.drat").unwrap();
    let mut i = 0;
    // add: 'a' 1 -2 3 0
    assert_eq!(b[i], b'a');
    i += 1;
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 1);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), -2);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 3);
    assert_eq!(b[i], 0);
    i += 1;
    // delete: 'd' 4 5 0
    assert_eq!(b[i], b'd');
    i += 1;
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 4);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 5);
    assert_eq!(b[i], 0);
}

#[test]
fn empty_clause_emits_lone_zero() {
    let mut t = DratTracer::open("/tmp/_nixie_drat_empty.drat").unwrap();
    t.add_empty();
    t.close(false);
    drop(t);
    let s = std::fs::read_to_string("/tmp/_nixie_drat_empty.drat").unwrap();
    assert_eq!(s, "0\n");
}
