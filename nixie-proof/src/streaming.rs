//! Proof streaming for processing large proofs efficiently.
//!
//! This module provides streaming APIs to process large proofs without
//! loading the entire proof into memory at once.

use crate::proof::{Proof, ProofNode, ProofNodeId, ProofStep};
use rustc_hash::FxHashMap;
use std::io::{self, BufWriter, Write};

/// Configuration for proof streaming.
#[derive(Debug, Clone)]
pub struct StreamConfig {
    /// Chunk size for streaming (number of nodes)
    pub chunk_size: usize,
    /// Buffer size for I/O operations
    pub buffer_size: usize,
    /// Enable compression during streaming
    pub compress: bool,
}

impl Default for StreamConfig {
    fn default() -> Self {
        Self {
            chunk_size: 1000,
            buffer_size: 8192,
            compress: false,
        }
    }
}

impl StreamConfig {
    /// Create a new stream configuration.
    pub fn new() -> Self {
        Self::default()
    }

    /// Set the chunk size.
    pub fn with_chunk_size(mut self, size: usize) -> Self {
        self.chunk_size = size;
        self
    }

    /// Set the buffer size.
    pub fn with_buffer_size(mut self, size: usize) -> Self {
        self.buffer_size = size;
        self
    }

    /// Enable compression.
    pub fn with_compression(mut self, enabled: bool) -> Self {
        self.compress = enabled;
        self
    }
}

/// Chunk of proof nodes for streaming.
#[derive(Debug, Clone)]
pub struct ProofChunk {
    /// Starting node ID in this chunk
    pub start_id: ProofNodeId,
    /// Nodes in this chunk
    pub nodes: Vec<ProofNode>,
    /// Chunk index
    pub index: usize,
    /// Total number of chunks
    pub total_chunks: usize,
}

impl ProofChunk {
    /// Create a new proof chunk.
    pub fn new(
        start_id: ProofNodeId,
        nodes: Vec<ProofNode>,
        index: usize,
        total_chunks: usize,
    ) -> Self {
        Self {
            start_id,
            nodes,
            index,
            total_chunks,
        }
    }

    /// Get the number of nodes in this chunk.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Check if the chunk is empty.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Check if this is the last chunk.
    pub fn is_last(&self) -> bool {
        self.index + 1 == self.total_chunks
    }
}

/// Streaming proof reader.
pub struct ProofStreamer {
    config: StreamConfig,
}

impl Default for ProofStreamer {
    fn default() -> Self {
        Self::new()
    }
}

impl ProofStreamer {
    /// Create a new proof streamer.
    pub fn new() -> Self {
        Self {
            config: StreamConfig::default(),
        }
    }

    /// Create with custom configuration.
    pub fn with_config(config: StreamConfig) -> Self {
        Self { config }
    }

    /// Stream proof in chunks.
    pub fn stream_chunks<'a>(&self, proof: &'a Proof) -> ProofChunkIterator<'a> {
        ProofChunkIterator::new(proof, self.config.chunk_size)
    }

    /// Process proof in streaming fashion with a callback.
    pub fn process_streaming<F>(&self, proof: &Proof, mut callback: F) -> Result<(), String>
    where
        F: FnMut(&ProofChunk) -> Result<(), String>,
    {
        for chunk in self.stream_chunks(proof) {
            callback(&chunk)?;
        }
        Ok(())
    }

    /// Write proof to a writer in streaming fashion.
    pub fn write_streaming<W: Write>(&self, proof: &Proof, writer: W) -> io::Result<()> {
        let mut buf_writer = BufWriter::with_capacity(self.config.buffer_size, writer);

        for chunk in self.stream_chunks(proof) {
            for node in &chunk.nodes {
                writeln!(buf_writer, "{}", self.format_node(node))?;
            }
        }

        buf_writer.flush()
    }

    // Helper: Format a node for output
    fn format_node(&self, node: &ProofNode) -> String {
        match &node.step {
            ProofStep::Axiom { conclusion } => {
                format!("axiom {} : {}", node.id, conclusion)
            }
            ProofStep::Inference {
                rule,
                premises,
                conclusion,
                ..
            } => {
                let premise_str = premises
                    .iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "infer {} : {} from [{}] => {}",
                    node.id, rule, premise_str, conclusion
                )
            }
        }
    }
}

/// Iterator over proof chunks.
pub struct ProofChunkIterator<'a> {
    proof: &'a Proof,
    chunk_size: usize,
    current_index: usize,
    total_nodes: usize,
}

impl<'a> ProofChunkIterator<'a> {
    /// Create a new chunk iterator.
    pub fn new(proof: &'a Proof, chunk_size: usize) -> Self {
        Self {
            proof,
            chunk_size,
            current_index: 0,
            total_nodes: proof.len(),
        }
    }
}

impl<'a> Iterator for ProofChunkIterator<'a> {
    type Item = ProofChunk;

    fn next(&mut self) -> Option<Self::Item> {
        if self.current_index >= self.total_nodes {
            return None;
        }

        let start_idx = self.current_index;
        let end_idx = (start_idx + self.chunk_size).min(self.total_nodes);

        let nodes: Vec<ProofNode> = self.proof.nodes()[start_idx..end_idx].to_vec();

        let total_chunks = self.total_nodes.div_ceil(self.chunk_size);
        let chunk_index = start_idx / self.chunk_size;

        let start_id = if !nodes.is_empty() {
            nodes[0].id
        } else {
            ProofNodeId(0)
        };

        self.current_index = end_idx;

        Some(ProofChunk::new(start_id, nodes, chunk_index, total_chunks))
    }
}

/// Streaming proof builder for incremental construction.
pub struct StreamingProofBuilder {
    /// Accumulated proof nodes
    nodes: Vec<ProofNode>,
    /// Node ID mapping
    node_map: FxHashMap<ProofNodeId, usize>,
    /// Current proof
    proof: Proof,
}

impl Default for StreamingProofBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl StreamingProofBuilder {
    /// Create a new streaming proof builder.
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            node_map: FxHashMap::default(),
            proof: Proof::new(),
        }
    }

    /// Create with custom configuration.
    pub fn with_config(_config: StreamConfig) -> Self {
        Self {
            nodes: Vec::new(),
            node_map: FxHashMap::default(),
            proof: Proof::new(),
        }
    }

    /// Add an axiom to the stream.
    pub fn add_axiom(&mut self, conclusion: &str) -> ProofNodeId {
        self.proof.add_axiom(conclusion)
    }

    /// Add an inference to the stream.
    pub fn add_inference(
        &mut self,
        rule: &str,
        premises: Vec<ProofNodeId>,
        conclusion: &str,
    ) -> ProofNodeId {
        self.proof.add_inference(rule, premises, conclusion)
    }

    /// Flush accumulated nodes and get the current proof.
    pub fn flush(&mut self) -> Proof {
        let proof = std::mem::take(&mut self.proof);
        self.nodes.clear();
        self.node_map.clear();
        proof
    }

    /// Get the number of nodes in the stream.
    pub fn len(&self) -> usize {
        self.proof.len()
    }

    /// Check if the stream is empty.
    pub fn is_empty(&self) -> bool {
        self.proof.is_empty()
    }
}

#[cfg(test)]
mod tests;
