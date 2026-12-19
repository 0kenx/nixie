//! # nixie-proof
//!
//! Proof generation and checking for the Nixie SMT solver.
//!
//! This crate provides machine-checkable proof output in various formats,
//! enabling verification of solver results by external proof checkers.
//!
//! ## Beyond Z3
//!
//! While Z3 supports generic proofs, Nixie aims to generate **machine-checkable
//! proofs** (Alethe, LFSC) by default, making it more suitable for certified
//! verification workflows.
//!
//! ## Supported Formats
//!
//! - **DRAT**: For SAT core proofs
//! - **Alethe**: SMT-LIB proof format
//! - **Carcara**: Proof checker compatibility for Alethe format
//! - **LFSC**: Logical Framework with Side Conditions
//! - **Coq**: Export to Coq proof assistant
//! - **Lean**: Export to Lean theorem prover (Lean 3 & 4)
//! - **Isabelle**: Export to Isabelle/HOL
//! - **Theory**: Theory-specific proof steps
//! - **Checker**: Proof validation infrastructure
//! - **Farkas**: Certificates for conflicts of linear arithmetic, and the
//!   checker that accepts one (no search)
//! - **Merge**: Proof merging and slicing utilities
//! - **Normalize**: Proof normalization for canonical representation

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]

// Native builds must never silently end up on nixie-time's frozen stub clock
// (the `nixie-time/std` feature in this crate's manifest is what selects the
// real one; see nixie-time/src/lib.rs). `wasm32-unknown-unknown` is excluded
// because it has no clock: there the frozen stub is the intended build.
#[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
const _: () = assert!(!nixie_time::IS_FROZEN, "nixie-time/std must be forwarded");

pub mod alethe;
pub mod carcara;
pub mod checker;
pub mod compress;
pub mod conversion;
pub mod coq;
pub mod craig;
pub mod drat;
pub mod farkas;
pub mod fingerprint;
pub mod format;
pub mod incremental;
pub mod interpolant;
pub(crate) mod isabelle;
pub mod lazy;
pub mod lean;
pub mod lfsc;
pub mod lrat_check;
pub mod merge;
pub mod metadata;
pub mod minimize;
pub mod normalize;
pub mod pattern;
pub mod proof;
pub mod streaming;
pub mod theory;

// Internal modules

// Fluent builders for `Proof` and `TheoryProof`.
pub mod builder;
// `TheoryProof` -> `AletheProof` conversion (distinct from, and narrower
// than, `conversion`'s external-file-format converters).
pub mod convert;

// Premise tracking: public because `CraigInterpolator::new` (see `craig`)
// takes a `PremiseTracker` by value, so callers outside this crate need to
// be able to name and construct these types.
pub mod premise;

// Proof logging and replay (binary format for offline verification)
pub mod logging;
pub mod replay;

// Re-exports
pub use alethe::{AletheProof, AletheProofProducer, AletheRule, AletheStep};
pub use builder::{ProofBuilder, TheoryProofBuilder};
pub use carcara::{CarcaraProof, to_carcara_format, validate_for_carcara};
pub use checker::{CheckError, CheckResult, Checkable, CheckerConfig, ErrorSeverity, ProofChecker};
pub use compress::{
    CompressionConfig, CompressionResult, ProofCompressor, get_dependency_cone, trim_to_conclusion,
};
pub use conversion::{ConversionError, ConversionResult, FormatConverter};
pub use convert::{ConversionStats, theory_to_alethe, theory_to_alethe_with_stats};
pub use coq::{CoqExporter, export_theory_to_coq, export_to_coq};
pub use drat::{DratProof, DratProofProducer, DratStep};
pub use fingerprint::{FingerprintDatabase, FingerprintGenerator, ProofFingerprint, SizeFeatures};
pub use format::ProofFormat;
pub use incremental::{IncrementalProofBuilder, IncrementalStats, ProofRecorder};
pub use interpolant::{Color, Interpolant, InterpolantExtractor, Partition};
pub use isabelle::{IsabelleExporter, export_theory_to_isabelle, export_to_isabelle};
pub use lazy::{LazyDependencyResolver, LazyNode, LazyProof, LazyStats};
pub use lean::{LeanExporter, export_theory_to_lean, export_to_lean, export_to_lean3};
pub use lfsc::{LfscDecl, LfscProof, LfscProofProducer, LfscSort, LfscTerm};
pub use merge::{merge_proofs, slice_proof, slice_proof_multi};
pub use metadata::{Difficulty, Priority, Strategy};
pub use minimize::{MinimizeConfig, MinimizeResult, ProofMinimizer};
pub use normalize::{canonicalize_conclusions, normalize_proof};
pub use pattern::{LemmaPattern, PatternExtractor, PatternStructure};
pub use premise::{Premise, PremiseId, PremiseTracker};
pub use proof::{Proof, ProofNode, ProofNodeId, ProofStats, ProofStep};
pub use streaming::{
    ProofChunk, ProofChunkIterator, ProofStreamer, StreamConfig, StreamingProofBuilder,
};
pub use theory::{
    ArithProofRecorder, ArrayProofRecorder, EufProofRecorder, ProofTerm, TheoryProof,
    TheoryProofProducer, TheoryRule, TheoryStep, TheoryStepId,
};

// Craig interpolation
pub use craig::{
    ArrayInterpolator, CraigInterpolator, EufInterpolator, InterpolantColor, InterpolantPartition,
    InterpolantTerm, InterpolationAlgorithm, InterpolationConfig, InterpolationError,
    InterpolationStats, LiaInterpolator, Symbol, TheoryInterpolator, TreeNode,
};

/// If `text` is `(keyword ...)`, return the content following `keyword`.
pub(crate) fn strip_wrapped<'a>(text: &'a str, keyword: &str) -> Option<&'a str> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let inner = inner.trim();
    let rest = inner.strip_prefix(keyword)?;
    if rest.is_empty() {
        Some(rest)
    } else if rest.starts_with(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

/// Split `text` on top-level whitespace, treating parenthesised groups as
/// atomic (so `(not p) q` splits into `["(not p)", "q"]`).
pub(crate) fn split_top_level(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start: Option<usize> = None;

    for (i, ch) in text.char_indices() {
        match ch {
            '(' => {
                depth += 1;
                start.get_or_insert(i);
            }
            ')' => {
                depth -= 1;
            }
            c if c.is_whitespace() && depth == 0 => {
                if let Some(s) = start.take() {
                    out.push(&text[s..i]);
                }
            }
            _ => {
                start.get_or_insert(i);
            }
        }
    }
    if let Some(s) = start {
        out.push(&text[s..]);
    }
    out
}
