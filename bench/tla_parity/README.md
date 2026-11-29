# `bench/tla_parity` – TLA+ front-end parity against SANY

`run_parity.sh` checks `nixie-tla-syntax` (the parser, the level checker)
against SANY, the TLA+ parser Apalache shells out to, on the TLA+ examples
(`LevelDump.java` is the SANY-side probe); SANY is a test oracle, never
linked. The method is in [`METHODOLOGY.md`](METHODOLOGY.md). Needs
`tla2tools.jar` and the sibling checkouts of `agent/memory/guides/corpora.md`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
