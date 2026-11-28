//! `tests`: tests for `lrat`, kept in a file of their own so the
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
fn decode_id(x: u64) -> i64 {
    let a = (x / 2) as i64;
    if x & 1 == 1 { -a } else { a }
}

#[test]
fn text_add_line_format() {
    let mut t = LratTracer::open("/tmp/_nixie_lrat_text.lrat").unwrap();
    t.add_clause(7, &[1, -2, 3], &[4, 5]);
    t.close(false);
    drop(t);
    let s = std::fs::read_to_string("/tmp/_nixie_lrat_text.lrat").unwrap();
    assert_eq!(s, "7 1 -2 3 0 4 5 0\n");
}

#[test]
fn text_deferred_deletion_batches_into_one_line() {
    let mut t = LratTracer::open("/tmp/_nixie_lrat_del.lrat").unwrap();
    t.delete_clause(2, false, &[]);
    t.delete_clause(5, false, &[]);
    t.add_clause(9, &[1], &[]); // flushes the deferred 'd' line first
    t.close(false);
    drop(t);
    let s = std::fs::read_to_string("/tmp/_nixie_lrat_del.lrat").unwrap();
    // delete line: "{latest_id=0} d 2 5 0\n" then the add line.
    assert_eq!(s, "0 d 2 5 0\n9 1 0 0\n");
}

#[test]
fn binary_add_line_format() {
    let mut t = LratTracer::open_binary("/tmp/_nixie_lrat_bin.lrat").unwrap();
    t.add_clause(1, &[1, -1], &[]); // id 1, lits 1,-1, no hints
    t.close(false);
    drop(t);
    let b = std::fs::read("/tmp/_nixie_lrat_bin.lrat").unwrap();
    let mut i = 0;
    assert_eq!(b[i], b'a');
    i += 1;
    assert_eq!(decode_id(read_varint(&b, &mut i)), 1);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 1);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), -1);
    assert_eq!(b[i], 0);
    i += 1;
    assert_eq!(b[i], 0); // empty hint chain terminator
}

#[test]
fn varint_roundtrip() {
    let mut t = LratTracer::open_binary("/tmp/_nixie_lrat_v.lrat").unwrap();
    // lit 100 → 200, lit -100 → 201; id 1 → 2.
    t.add_clause(1, &[100, -100], &[]);
    t.close(false);
    drop(t);
    let b = std::fs::read("/tmp/_nixie_lrat_v.lrat").unwrap();
    let mut i = 1; // skip 'a'
    assert_eq!(decode_id(read_varint(&b, &mut i)), 1);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), 100);
    assert_eq!(decode_lit(read_varint(&b, &mut i)), -100);
}

#[test]
fn memory_tracer_captures_originals_and_proof() {
    let (mut tracer, handle) = MemoryLratTracer::new();
    tracer.add_original_clause(1, false, &[1], false);
    tracer.add_original_clause(2, false, &[-1], false);
    tracer.add_derived_clause(3, false, 0, &[], &[1, 2]);

    let transcript = handle.snapshot().expect("transcript lock");
    assert_eq!(transcript.original_clauses, vec![vec![1], vec![-1]]);
    assert_eq!(transcript.proof, "3 0 1 2 0\n");
}

#[test]
fn memory_tracer_rejects_non_sequential_original_ids() {
    let (mut tracer, handle) = MemoryLratTracer::new();
    tracer.add_original_clause(2, false, &[1], false);

    assert!(
        handle
            .snapshot()
            .is_err_and(|error| error.contains("not the next sequential id"))
    );
}

#[test]
fn memory_tracer_rejects_restored_originals() {
    let (mut tracer, handle) = MemoryLratTracer::new();
    tracer.add_original_clause(1, false, &[1], true);

    assert!(
        handle
            .snapshot()
            .is_err_and(|error| error.contains("restored clauses"))
    );
}
