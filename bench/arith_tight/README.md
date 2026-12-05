# Arithmetic/EUF – the tight difference constraints' equalities (issue #118)

`gen.py SCRIPT N` prints the issue's reproducer – a closed cycle of `≤`
bounds whose members are UF arguments, `f(x₀) ≠ f(xₙ₋₁)` – and its
controls (the one-way chain, unrelated same-valued variables, a tight
cycle with a nonzero offset).  The combination pass's counters are on the
`--stats` line: `; stats combine: tight_graphs, tight_edges, tight_eq,
tight_atoms, equal_probes`.  The study is
`agent/memory/studies/2026-12-05-issue-118-tight-equalities.md`.

```sh
python3 gen.py cycle 512 > cycle_512.smt2
../../precompile/<commit>/nixie --stats cycle_512.smt2
```

The benchmarking rules are in
[`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
