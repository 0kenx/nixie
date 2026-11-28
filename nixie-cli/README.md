# nixie-cli

The `nixie` binary: batch solving of SMT-LIB, DIMACS, QDIMACS, TPTP and WCNF
inputs, an interactive REPL, watch mode, the SMT-COMP output mode, model
enumeration and counting, unsat cores, proof logging and offline
verification, certified mode, analysis and formatting modes, and – as Cargo
features off by default – an LSP server, a REST/WebSocket server with a live
dashboard, the SMT-COMP report and the learned tactic selection
(ADR [0013](../spec/ADRs/0013-cli-features.md)).

- Specification: [`spec/system/cli.md`](../spec/system/cli.md).
- Guide: [`agent/memory/guides/getting-started.md`](../agent/memory/guides/getting-started.md) §3.

```sh
nixie problem.smt2               # SMT-LIB responses on stdout, diagnostics on stderr
nixie -i                         # the REPL
nixie --preset thorough problem.smt2
nixie --dimacs problem.cnf       # DIMACS; --maxsat file.wcnf for MaxSAT
nixie --certified-mode problem.smt2
nixie --completions bash
```

The exit status is `0` when every input was processed to its end and `1`
when one could not be; an `(error …)` inside a script is a response, not an
exit.

## Build and install

```sh
cargo build -p nixie-cli                        # the solve-only binary
cargo build -p nixie-cli --features all-fronts  # every front door
cargo install --path nixie-cli                  # installs the default
```

A flag whose feature is missing exits with a message naming the feature.

## License

Apache-2.0.
