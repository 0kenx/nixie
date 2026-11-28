# 0013 – The CLI's other front ends are features; one DIMACS reader

**Date:** 2026-11-28 · **Status:** accepted

## Context

`nixie-cli` was the catch-all binary: the solver, a REPL, an LSP server, an
HTTP/WebSocket server with a live dashboard, a distributed solver, a model
counter, a TPTP front end, a tutorial, an SMT-COMP performance report and
a "JavaScript/WASM bindings scaffold" that wrote TypeScript strings to disk,
linked unconditionally against `tower-lsp`, `axum`, `tokio (full)`,
`nixie-smtcomp` and `nixie-ml`.  It also carried its own DIMACS/QDIMACS
parsers beside `nixie_sat::dimacs` (#62, #63).

## Decision

1. **A front end that is not the solver is a Cargo feature, off by
   default:** `lsp` (`--lsp`), `server` (`--server`), `bench` (`nixie
   dashboard render`, the SMT-COMP report), `dashboard` (`--dashboard`,
   which needs `server` and `bench`), `ml` (`--ml-tactic-selection`).
   `all-fronts` turns them all on, which is what `just build`, `just
   verify` and `just test` build. A flag whose feature is missing exits
   with a message naming the feature instead of solving without it.
2. **`tokio` stays a plain dependency:** `cli_main` is async and runs on
   a runtime whatever the features.
3. **`wasm_bindings.rs` is deleted.** Nothing called it; `nixie-wasm` has
   its own bindings.
4. **One DIMACS reader.** `DimacsCnf` and `QDimacsCnf` live in
   `nixie_sat::dimacs`; `DimacsCnf::parse` runs the same scanner the
   solver feed uses (`DimacsParser`), through a sink that is strict where
   the solver feed is lenient (no header, clause count mismatch and an
   unterminated last clause are errors, as the CLI's command path
   required).  The CLI's `dimacs.rs` keeps the command handling: the
   SMT-LIB rendering of a CNF/QDIMACS problem and the SAT-competition
   result lines.
5. **`FlatCnf` stays in the CLI.**  Its AVX2 kernels are `unsafe`, and the
   SAT crate is `#![deny(unsafe_code)]` by policy; it is the one DIMACS
   path that is not shared, and its doc says so.

## Consequences

- `cargo build -p nixie-cli` (or `cargo install --path nixie-cli`) is the
  solve-only binary; a user who wants `nixie --lsp` builds with
  `--features lsp`.  `main.rs` carries `#[cfg]` at the four dispatch sites
  and the two ML session sites.
- Integration tests for a feature are `#![cfg(feature = …)]`, so they are
  skipped, not failed, in a default build.
- A DIMACS file the CLI accepts is a file `nixie-sat` accepts into a
  solver, by construction; the one exception is the mmap fast path.
