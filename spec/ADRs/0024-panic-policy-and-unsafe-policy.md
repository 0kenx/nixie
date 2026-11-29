# 0024 – The shipped solver aborts on a panic; the servers unwind behind a request boundary; the `unsafe` policy is the tree's

**Date:** 2026-11-29 · **Status:** accepted · **Amends:** [0013](0013-cli-features.md)

## Context

The release profile aborts on any panic, by choice for the competition
binary: a panic is a defect, and a defect in a run that must not answer
wrongly is allowed to end the run. The same profile built the REST server
and the language server, which are long-lived and serve many requests: a
panic in one request – an input its author did not meet, an `unreachable!`
a formula can reach – took every session down with it, and nothing in
those front ends caught it. Decision 0013 recorded that the SAT crate is
`#![deny(unsafe_code)]` by policy; the crate denies it at its root and a
handful of files opt out, each with its reason, and a README sentence
promised a guarantee the tree does not give.

## Decision

1. **The shipped solver aborts.** `release` keeps `panic = "abort"`: the
   solve-only binary and the competition binary do not catch a panic, and
   a panic in them is reported as the defect it is (the engineering page's
   lint rule keeps every site visible).
2. **The servers unwind behind a request boundary.** A request handled by
   `nixie --server` or `nixie --lsp` runs inside a panic boundary: a panic
   becomes an error response for that request – status 500 with the panic's
   message over REST, a JSON-RPC internal error over the language server's
   connection – and a `tracing::error!` naming the panic, and the server
   serves the next request. The `server` profile is the release profile
   with `panic = "unwind"`, and is how the two servers are built and
   shipped; under `release` the boundary compiles and never runs.
3. **The boundary is tested.** Each server carries a `#[cfg(test)]` request
   that panics; its test asserts the error response and that the next
   request is served.
4. **The `unsafe` policy is stated as the tree has it.** A library crate
   denies or forbids `unsafe_code` at its root; an opt-out is a file on an
   audited list, allowed with a `reason` on its attribute and a safety
   comment on each block; `just unsafe-gate` fails on an opt-out without a
   reason and on an opt-out in a file outside the list. No page and no
   README says "guaranteed".

## Consequences

- Two release profiles: the competition binary's and the servers'. The
  servers' binary carries unwinding tables and is built by its own
  command; the build artifacts do not share a directory with `release`'s.
- A user of the servers sees one request fail where they saw the server
  disappear; the log line carries the panic message for the defect report.
- A new `unsafe` in a library crate is a decision: the file joins the
  gate's list in the same commit, with the rule's page named.
