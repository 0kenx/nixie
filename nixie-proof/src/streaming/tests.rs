//! `tests`: tests for `streaming`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_stream_config_new() {
    let config = StreamConfig::new();
    assert_eq!(config.chunk_size, 1000);
    assert_eq!(config.buffer_size, 8192);
    assert!(!config.compress);
}

#[test]
fn test_stream_config_with_settings() {
    let config = StreamConfig::new()
        .with_chunk_size(500)
        .with_buffer_size(4096)
        .with_compression(true);
    assert_eq!(config.chunk_size, 500);
    assert_eq!(config.buffer_size, 4096);
    assert!(config.compress);
}

#[test]
fn test_proof_chunk_new() {
    let chunk = ProofChunk::new(ProofNodeId(0), Vec::new(), 0, 1);
    assert_eq!(chunk.index, 0);
    assert_eq!(chunk.total_chunks, 1);
    assert!(chunk.is_empty());
    assert!(chunk.is_last());
}

#[test]
fn test_proof_streamer_new() {
    let streamer = ProofStreamer::new();
    assert_eq!(streamer.config.chunk_size, 1000);
}

#[test]
fn test_stream_chunks() {
    let mut proof = Proof::new();
    for i in 0..5 {
        proof.add_axiom(format!("axiom_{}", i));
    }

    let streamer = ProofStreamer::with_config(StreamConfig::new().with_chunk_size(2));
    let chunks: Vec<ProofChunk> = streamer.stream_chunks(&proof).collect();

    assert_eq!(chunks.len(), 3); // 5 nodes / 2 per chunk = 3 chunks
    assert_eq!(chunks[0].len(), 2);
    assert_eq!(chunks[1].len(), 2);
    assert_eq!(chunks[2].len(), 1);
}

#[test]
fn test_chunk_iterator() {
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    proof.add_axiom("y = y");

    let mut iter = ProofChunkIterator::new(&proof, 1);
    let chunk1 = iter.next();
    assert!(chunk1.is_some());
    assert_eq!(chunk1.expect("test operation should succeed").len(), 1);

    let chunk2 = iter.next();
    assert!(chunk2.is_some());
    assert_eq!(chunk2.expect("test operation should succeed").len(), 1);

    let chunk3 = iter.next();
    assert!(chunk3.is_none());
}

#[test]
fn test_process_streaming() {
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    proof.add_axiom("y = y");

    let streamer = ProofStreamer::new();
    let mut count = 0;
    let result = streamer.process_streaming(&proof, |chunk| {
        count += chunk.len();
        Ok(())
    });

    assert!(result.is_ok());
    assert_eq!(count, 2);
}

#[test]
fn test_streaming_builder() {
    let mut builder = StreamingProofBuilder::new();
    builder.add_axiom("x = x");
    builder.add_axiom("y = y");

    assert_eq!(builder.len(), 2);
    assert!(!builder.is_empty());

    let proof = builder.flush();
    assert_eq!(proof.len(), 2);
    assert_eq!(builder.len(), 0);
}

#[test]
fn test_write_streaming() {
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    proof.add_axiom("y = y");

    let streamer = ProofStreamer::new();
    let mut output = Vec::new();
    let result = streamer.write_streaming(&proof, &mut output);

    assert!(result.is_ok());
    let output_str = String::from_utf8(output).expect("test operation should succeed");
    assert!(output_str.contains("axiom"));
    assert!(output_str.contains("x = x"));
}
