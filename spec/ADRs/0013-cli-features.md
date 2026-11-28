# 0013 – The CLI's other front ends are features; one DIMACS reader

**Date:** 2026-11-28 · **Status:** accepted

## Context

The command-line crate was the catch-all binary: the solver, a REPL, an LSP
server, an HTTP/WebSocket server with a dashboard, a distributed solver, a
model counter, a TPTP front end, a tutorial, a competition report and a
bindings scaffold that wrote strings to disk – linked unconditionally
against the servers' and the learner's dependencies. It also carried its
own DIMACS and QDIMACS parsers beside the SAT crate's reader.

## Decision

1. A front end that is not the solver is a Cargo feature, off by default:
   `lsp`, `server`, `bench`, `dashboard` (which needs `server` and
   `bench`), `ml`. `all-fronts` turns them all on, which is what the
   workspace recipes build. A flag whose feature is missing exits with a
   message naming the feature instead of solving without it.
2. `tokio` stays a plain dependency: the main is async whatever the
   features.
3. The bindings scaffold does not exist; the wasm crate has its own
   bindings.
4. One DIMACS reader. `DimacsCnf` and `QDimacsCnf` live in
   `nixie_sat::dimacs`; the strict parse runs the solver feed's scanner
   through a strict sink. The CLI keeps the command handling: the SMT-LIB
   rendering of a CNF or QDIMACS problem and the competition's result
   lines.
5. The AVX2 fast path stays in the CLI: its kernels are `unsafe`, the SAT
   crate denies `unsafe_code`, and it is the one DIMACS path that is not
   shared – its doc says so.

## Consequences

- `cargo build -p nixie-cli` is the solve-only binary; a user who wants a
  front door builds with its feature. The main carries `#[cfg]` at the
  dispatch sites.
- Integration tests for a feature are skipped, not failed, in a default
  build.
- A DIMACS file the CLI accepts is a file the SAT crate accepts into a
  solver, by construction, with the mmap fast path as the one exception.
