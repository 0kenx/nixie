# Store chains

Cells for the array lemma discipline (#158): two store chains over one base
array, read at one point and asserted different. `gen.py N KIND TWIN
[--sorts int|uf] [--seed S]` writes one QF_AUFLIA (or QF_AUF) goal to stdout;
the docstring defines the three kinds and the two twins.

Measure conflicts, lemmas and rounds, not seconds: `--stats` gives the
conflicts, and `RUST_LOG=debug` prints one `ARRAY-LEMMA` line per lemma and
one `ARRAY-STORE-PAIRS` line per round. `--sorts uf` keeps every assertion and
takes arithmetic out; the two arms differ only in the index sort.

The ladder of the issue is `ax_N` in `outputs/perf-scan-2026-12-06/arr/gen/`
(dev box, gitignored). Results and reading: `agent/memory/studies/2026-12-19-store-chain-remeasure.md`.
