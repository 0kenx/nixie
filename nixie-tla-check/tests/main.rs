//! Every integration test of this crate, linked as ONE test binary.
//!
//! Each `tests/*.rs` file used to be its own crate, and each crate is a
//! separate link of the whole dependency stack (~0.5 GB of debug binary
//! apiece). Folding them into modules here links once per crate instead.
//! The files themselves are unchanged: a `#[path]`-loaded module owns its
//! directory, so their own `mod common;` / `#[path = ...]` lines and their
//! `#![cfg(...)]` gates keep working. nextest still runs every test in its
//! own process; only the binary is shared. Test names gain the file stem as a
//! prefix (`foo.rs`'s `bar` is now `foo::bar`), so run one file with
//! `just t nixie-tla-check 'test(/^foo::/)'`.
//!
//! `autotests = false` in Cargo.toml means a new `tests/*.rs` file is NOT
//! picked up by itself: add it below (or as a standalone `[[test]]` in
//! Cargo.toml if it installs a `#[global_allocator]` or mutates the process
//! environment). `every_test_file_is_registered` fails until you do.

#[path = "annotations.rs"]
mod annotations;
#[path = "apalache_stdlib.rs"]
mod apalache_stdlib;
#[path = "arena.rs"]
mod arena;
#[path = "assumptions.rs"]
mod assumptions;
#[path = "bags.rs"]
mod bags;
#[path = "bmc.rs"]
mod bmc;
#[path = "choose.rs"]
mod choose;
#[path = "cli.rs"]
mod cli;
#[path = "compositions.rs"]
mod compositions;
#[path = "comprehensions.rs"]
mod comprehensions;
#[path = "config_driven.rs"]
mod config_driven;
#[path = "deadlock.rs"]
mod deadlock;
#[path = "disk.rs"]
mod disk;
#[path = "dump.rs"]
mod dump;
#[path = "encode.rs"]
mod encode;
#[path = "explicit.rs"]
mod explicit;
#[path = "fairness.rs"]
mod fairness;
#[path = "folds.rs"]
mod folds;
#[path = "frames.rs"]
mod frames;
#[path = "function_values.rs"]
mod function_values;
#[path = "functions.rs"]
mod functions;
#[path = "ground_bounds.rs"]
mod ground_bounds;
#[path = "induct.rs"]
mod induct;
#[path = "induction.rs"]
mod induction;
#[path = "instanced_spec.rs"]
mod instanced_spec;
#[path = "itf_output.rs"]
mod itf_output;
#[path = "lexical_scope.rs"]
mod lexical_scope;
#[path = "library.rs"]
mod library;
#[path = "powers.rs"]
mod powers;
#[path = "powerset_witness.rs"]
mod powerset_witness;
#[path = "ranges.rs"]
mod ranges;
#[path = "ranking.rs"]
mod ranking;
#[path = "recursive_functions.rs"]
mod recursive_functions;
#[path = "reduce.rs"]
mod reduce;
#[path = "sequences.rs"]
mod sequences;
#[path = "skolem.rs"]
mod skolem;
#[path = "slice.rs"]
mod slice;
#[path = "structs.rs"]
mod structs;
#[path = "stuttering.rs"]
mod stuttering;
#[path = "temporal_props.rs"]
mod temporal_props;
#[path = "threads.rs"]
mod threads;
#[path = "tlc_io.rs"]
mod tlc_io;
#[path = "tlc_operators.rs"]
mod tlc_operators;
#[path = "trace_invariants.rs"]
mod trace_invariants;
#[path = "traces.rs"]
mod traces;
#[path = "unbounded.rs"]
mod unbounded;
#[path = "variants.rs"]
mod variants;

/// A `tests/*.rs` file that is neither a module here nor a `[[test]]` target
/// in Cargo.toml would silently never compile or run (`autotests = false`).
#[test]
fn every_test_file_is_registered() {
    let here = include_str!("main.rs");
    let manifest = include_str!("../Cargo.toml");
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut missing = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("tests/ is readable") {
        let path = entry.expect("tests/ entry is readable").path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.ends_with(".rs") || name == "main.rs" {
            continue;
        }
        let as_module = format!("#[path = \"{name}\"]");
        let as_target = format!("path = \"tests/{name}\"");
        if !here.contains(&as_module) && !manifest.contains(&as_target) {
            missing.push(name.to_string());
        }
    }
    missing.sort();
    assert!(
        missing.is_empty(),
        "tests/{{{}}} not registered: add `#[path = \"<file>\"] mod <stem>;` to \
         tests/main.rs, or a `[[test]]` to Cargo.toml",
        missing.join(",")
    );
}
