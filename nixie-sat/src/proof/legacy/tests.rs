//! `tests`: tests for `legacy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;
use std::fs;
use std::io::Read;
use std::sync::{Arc, Mutex};

/// In-memory writer sink whose accumulated bytes remain inspectable
/// after the owning proof logger is dropped, via a shared
/// `Arc<Mutex<Vec<u8>>>`. Wrap in `BufWriter` to match
/// `enable(&path)`'s buffering exactly.
struct SharedSink(Arc<Mutex<Vec<u8>>>);

impl Write for SharedSink {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0
            .lock()
            .expect("test operation should succeed")
            .extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Create a fresh shared byte buffer paired with a `BufWriter`-wrapped
/// [`SharedSink`] writing into it.
fn shared_sink() -> (Arc<Mutex<Vec<u8>>>, BufWriter<SharedSink>) {
    let captured: Arc<Mutex<Vec<u8>>> = Arc::new(Mutex::new(Vec::new()));
    let sink = BufWriter::new(SharedSink(captured.clone()));
    (captured, sink)
}

#[test]
fn test_drat_proof() {
    let path = std::env::temp_dir().join("test_drat.proof");
    let mut proof = DratWriter::new();

    assert!(!proof.is_enabled());

    proof.enable(&path).expect("test operation should succeed");
    assert!(proof.is_enabled());

    let v0 = Var(0);
    let v1 = Var(1);

    // Add a clause: x0 ∨ x1
    proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");

    // Add a clause: ~x0
    proof
        .add_clause(&[Lit::neg(v0)])
        .expect("test operation should succeed");

    // Delete a clause
    proof
        .delete_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");

    proof.flush().expect("test operation should succeed");
    proof.disable();

    // Read the proof file and verify
    let mut file = File::open(&path).expect("file operation failed");
    let mut contents = String::new();
    file.read_to_string(&mut contents)
        .expect("test operation should succeed");

    assert!(contents.contains("1 2 0"));
    assert!(contents.contains("-1 0"));
    assert!(contents.contains("d 1 2 0"));

    // Clean up
    fs::remove_file(&path).expect("test operation should succeed");
}

#[test]
fn test_disabled_proof() {
    let mut proof = DratWriter::new();

    // Should not error even though not enabled
    let v0 = Var(0);
    proof
        .add_clause(&[Lit::pos(v0)])
        .expect("test operation should succeed");
    proof
        .delete_clause(&[Lit::pos(v0)])
        .expect("test operation should succeed");
}

#[test]
fn test_lrat_proof() {
    let path = std::env::temp_dir().join("test_lrat.proof");
    let mut proof = LratWriter::new();

    assert!(!proof.is_enabled());

    proof.enable(&path).expect("test operation should succeed");
    assert!(proof.is_enabled());

    let v0 = Var(0);
    let v1 = Var(1);

    // Add an original clause: x0 ∨ x1
    let id1 = proof
        .add_original_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");
    assert_eq!(id1, 1);

    // Add a clause with hints: ~x0 (derived from clause 1)
    let id2 = proof
        .add_clause(&[Lit::neg(v0)], &[1])
        .expect("test operation should succeed");
    assert_eq!(id2, 2);

    // Delete clause 1
    proof
        .delete_clause(id1)
        .expect("test operation should succeed");

    proof.flush().expect("test operation should succeed");
    proof.disable();

    // Read the proof file and verify
    let mut file = File::open(&path).expect("file operation failed");
    let mut contents = String::new();
    file.read_to_string(&mut contents)
        .expect("test operation should succeed");

    assert!(contents.contains("1 1 2 0"));
    assert!(contents.contains("2 -1 0 1 0"));
    assert!(contents.contains("d 1 0"));

    // Clean up
    fs::remove_file(&path).expect("test operation should succeed");
}

#[test]
fn test_lrat_empty_clause() {
    let path = std::env::temp_dir().join("test_lrat_empty.proof");
    let mut proof = LratWriter::new();

    proof.enable(&path).expect("test operation should succeed");

    // Add empty clause (UNSAT proof) with hints
    let id = proof
        .add_empty_clause(&[1, 2, 3])
        .expect("test operation should succeed");
    assert_eq!(id, 1);

    proof.flush().expect("test operation should succeed");
    proof.disable();

    // Read the proof file
    let mut file = File::open(&path).expect("file operation failed");
    let mut contents = String::new();
    file.read_to_string(&mut contents)
        .expect("test operation should succeed");

    assert!(contents.contains("1 0 1 2 3 0"));

    // Clean up
    fs::remove_file(&path).expect("test operation should succeed");
}

// ======== enable_writer: in-memory DRAT/LRAT capture ========

#[test]
fn test_drat_enable_writer_captures_to_cursor() {
    use std::io::Cursor;
    let buffer = Cursor::new(Vec::<u8>::new());
    let mut proof = DratWriter::<Cursor<Vec<u8>>>::with_writer(buffer);

    let v0 = Var::new(0);
    let v1 = Var::new(1);
    proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");
    proof
        .add_clause(&[Lit::neg(v0)])
        .expect("test operation should succeed");
    proof
        .delete_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");
    proof.flush().expect("test operation should succeed");
    // The byte-identity guarantee is asserted by the parallel
    // file-vs-writer test; this test confirms the API surface
    // and that no panic / error occurs.
}

#[test]
fn test_drat_debug_format_default_typed_matches_derive() {
    // Strict-superset guard: the `Debug` impl on the default-typed
    // form must produce the same shape as upstream's
    // `#[derive(Debug)]` did pre-fork. We can't import the
    // pre-fork output but we can pin the current derive output
    // and assert it contains the expected field names and values.
    let proof = DratWriter::new();
    let s = format!("{:?}", proof);
    assert!(s.starts_with("DratWriter {"));
    assert!(s.contains("writer: None"));
    assert!(s.contains("enabled: false"));
}

#[test]
fn test_drat_writer_output_matches_file_path() {
    use std::io::Read;

    // Run the same sequence twice: once via enable(&path), once via
    // enable_writer(cursor). The byte streams must be identical.
    let path = std::env::temp_dir().join("nixie_drat_strict_superset.proof");
    let v0 = Var::new(0);
    let v1 = Var::new(1);

    // Path variant
    {
        let mut proof = DratWriter::new();
        proof.enable(&path).expect("enable path");
        proof
            .add_clause(&[Lit::pos(v0), Lit::pos(v1)])
            .expect("test operation should succeed");
        proof
            .add_clause(&[Lit::neg(v0)])
            .expect("test operation should succeed");
        proof
            .delete_clause(&[Lit::pos(v0), Lit::pos(v1)])
            .expect("test operation should succeed");
        proof.flush().expect("test operation should succeed");
        proof.disable();
    }
    let mut file_contents = Vec::new();
    File::open(&path)
        .expect("test operation should succeed")
        .read_to_end(&mut file_contents)
        .expect("test operation should succeed");
    fs::remove_file(&path).ok();

    // Writer variant – a Vec<u8> behind a shared Mutex wrapped in a
    // BufWriter so the buffering matches `enable(&path)` exactly.
    let (captured, sink) = shared_sink();

    {
        let mut proof = DratWriter::<BufWriter<SharedSink>>::with_writer(sink);
        proof
            .add_clause(&[Lit::pos(v0), Lit::pos(v1)])
            .expect("test operation should succeed");
        proof
            .add_clause(&[Lit::neg(v0)])
            .expect("test operation should succeed");
        proof
            .delete_clause(&[Lit::pos(v0), Lit::pos(v1)])
            .expect("test operation should succeed");
        proof.flush().expect("test operation should succeed");
        proof.disable();
    }
    let writer_contents = captured
        .lock()
        .expect("test operation should succeed")
        .clone();

    assert_eq!(
        file_contents, writer_contents,
        "enable_writer must produce byte-identical output to enable(&path)"
    );
}

// ======== LRAT in-memory capture (mirrors the DRAT tests above) ========

#[test]
fn test_lrat_enable_writer_captures_to_cursor() {
    use std::io::Cursor;
    let buffer = Cursor::new(Vec::<u8>::new());
    let mut proof = LratWriter::<Cursor<Vec<u8>>>::with_writer(buffer);

    let v0 = Var::new(0);
    let v1 = Var::new(1);

    // Original clause: x0 ∨ x1 (id 1).
    let id1 = proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
        .expect("test operation should succeed");
    // Derived clause: ~x0 with a resolution hint on clause 1 (id 2).
    let _id2 = proof
        .add_clause(&[Lit::neg(v0)], &[id1])
        .expect("test operation should succeed");
    proof
        .delete_clause(id1)
        .expect("test operation should succeed");
    proof.flush().expect("test operation should succeed");
    // The byte-identity guarantee is asserted by the parallel
    // file-vs-writer test; this test confirms the API surface
    // and that no panic / error occurs.
}

#[test]
fn test_lrat_writer_output_matches_file_path() {
    // Run the same LRAT sequence twice: once via enable(&path), once
    // via a BufWriter<SharedSink>. The byte streams must be identical.
    let path = std::env::temp_dir().join("nixie_lrat_strict_superset.proof");
    let v0 = Var::new(0);
    let v1 = Var::new(1);

    // Path variant
    {
        let mut proof = LratWriter::new();
        proof.enable(&path).expect("enable path");
        let id1 = proof
            .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
            .expect("test operation should succeed");
        proof
            .add_clause(&[Lit::neg(v0)], &[id1])
            .expect("test operation should succeed");
        proof
            .delete_clause(id1)
            .expect("test operation should succeed");
        proof.flush().expect("test operation should succeed");
        proof.disable();
    }
    let mut file_contents = Vec::new();
    File::open(&path)
        .expect("test operation should succeed")
        .read_to_end(&mut file_contents)
        .expect("test operation should succeed");
    fs::remove_file(&path).ok();

    // Writer variant – shared Mutex<Vec<u8>> behind a BufWriter so the
    // buffering matches `enable(&path)` exactly.
    let (captured, sink) = shared_sink();

    {
        let mut proof = LratWriter::<BufWriter<SharedSink>>::with_writer(sink);
        let id1 = proof
            .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
            .expect("test operation should succeed");
        proof
            .add_clause(&[Lit::neg(v0)], &[id1])
            .expect("test operation should succeed");
        proof
            .delete_clause(id1)
            .expect("test operation should succeed");
        proof.flush().expect("test operation should succeed");
        proof.disable();
    }
    let writer_contents = captured
        .lock()
        .expect("test operation should succeed")
        .clone();

    assert_eq!(
        file_contents, writer_contents,
        "enable_writer must produce byte-identical output to enable(&path)"
    );
}

// ======== enable_writer reassignment: bytes land in the new sink ========

#[test]
fn test_drat_enable_writer_reassigns_sink() {
    let (sink_a_buf, sink_a) = shared_sink();
    let (sink_b_buf, sink_b) = shared_sink();

    let v0 = Var::new(0);
    let v1 = Var::new(1);

    let mut proof = DratWriter::<BufWriter<SharedSink>>::with_writer(sink_a);
    // Reassign the sink before writing anything.
    proof
        .enable_writer(sink_b)
        .expect("test operation should succeed");
    proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)])
        .expect("test operation should succeed");
    proof.flush().expect("test operation should succeed");

    let a_bytes = sink_a_buf
        .lock()
        .expect("test operation should succeed")
        .clone();
    let b_bytes = sink_b_buf
        .lock()
        .expect("test operation should succeed")
        .clone();

    assert!(
        a_bytes.is_empty(),
        "original sink must stay empty after reassignment"
    );
    assert!(
        !b_bytes.is_empty(),
        "reassigned sink must receive the clause bytes"
    );
    assert_eq!(b_bytes, b"1 2 0\n");
}

#[test]
fn test_lrat_enable_writer_reassigns_sink() {
    let (sink_a_buf, sink_a) = shared_sink();
    let (sink_b_buf, sink_b) = shared_sink();

    let v0 = Var::new(0);
    let v1 = Var::new(1);

    let mut proof = LratWriter::<BufWriter<SharedSink>>::with_writer(sink_a);
    // Reassign the sink before writing anything.
    proof
        .enable_writer(sink_b)
        .expect("test operation should succeed");
    proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
        .expect("test operation should succeed");
    proof.flush().expect("test operation should succeed");

    let a_bytes = sink_a_buf
        .lock()
        .expect("test operation should succeed")
        .clone();
    let b_bytes = sink_b_buf
        .lock()
        .expect("test operation should succeed")
        .clone();

    assert!(
        a_bytes.is_empty(),
        "original sink must stay empty after reassignment"
    );
    assert!(
        !b_bytes.is_empty(),
        "reassigned sink must receive the clause bytes"
    );
    // Empty-hint LRAT addition lines carry the mandatory trailing hint `0`,
    // so the well-formed form is `1 1 2 0 0` (literals `0` then hints `0`).
    assert_eq!(b_bytes, b"1 1 2 0 0\n");
}

// ======== LRAT format-spec regressions (delete id + hint-less line fixes) ========

#[test]
fn test_lrat_delete_does_not_consume_id() {
    use std::io::Cursor;
    let v0 = Var::new(0);
    let v1 = Var::new(1);

    let mut proof = LratWriter::<Cursor<Vec<u8>>>::with_writer(Cursor::new(Vec::new()));
    let id1 = proof
        .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
        .expect("add id1");
    assert_eq!(id1, 1);
    let id2 = proof.add_clause(&[Lit::neg(v0)], &[id1]).expect("add id2");
    assert_eq!(id2, 2);

    // Deleting a clause must NOT burn a clause id: the next add is id 3.
    proof.delete_clause(id1).expect("delete id1");
    assert_eq!(
        proof.next_id(),
        3,
        "delete_clause must not consume a fresh clause id"
    );
    let id3 = proof.add_clause(&[Lit::neg(v1)], &[id2]).expect("add id3");
    assert_eq!(
        id3, 3,
        "clause id sequence must stay contiguous after a delete"
    );
}

#[test]
fn test_lrat_original_clause_line_is_well_formed() {
    // An original (hint-less) clause must emit `<id> <lits> 0 0` – the second
    // `0` terminates the mandatory (empty) hint section.
    let captured: Arc<Mutex<Vec<u8>>> = Arc::new(Mutex::new(Vec::new()));
    let sink = BufWriter::new(SharedSink(captured.clone()));
    let v0 = Var::new(0);
    let v1 = Var::new(1);
    {
        let mut proof = LratWriter::<BufWriter<SharedSink>>::with_writer(sink);
        proof
            .add_original_clause(&[Lit::pos(v0), Lit::pos(v1)])
            .expect("add original");
        proof.flush().expect("flush");
    }
    let bytes = captured.lock().expect("lock").clone();
    assert_eq!(bytes, b"1 1 2 0 0\n");
}

#[test]
fn test_lrat_delete_line_tagged_with_last_added_id() {
    let captured: Arc<Mutex<Vec<u8>>> = Arc::new(Mutex::new(Vec::new()));
    let sink = BufWriter::new(SharedSink(captured.clone()));
    let v0 = Var::new(0);
    let v1 = Var::new(1);
    {
        let mut proof = LratWriter::<BufWriter<SharedSink>>::with_writer(sink);
        let id1 = proof
            .add_clause(&[Lit::pos(v0), Lit::pos(v1)], &[])
            .expect("add id1");
        let _id2 = proof.add_clause(&[Lit::neg(v0)], &[id1]).expect("add id2");
        // Deletion line must lead with the id of the last added clause (2).
        proof.delete_clause(id1).expect("delete id1");
        proof.flush().expect("flush");
    }
    let text = String::from_utf8(captured.lock().expect("lock").clone()).expect("utf8");
    let delete_line = text
        .lines()
        .find(|l| l.contains(" d "))
        .expect("a deletion line must be present");
    assert_eq!(delete_line, "2 d 1 0");
}
