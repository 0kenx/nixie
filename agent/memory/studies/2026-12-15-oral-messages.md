# `oral_messages`: the largest unsolved family, and how far it is

> **Study** – dated 2026-12-15; inputs: the 117 tasks of
> `sally-chc-benchmarks/oral_messages` (`LRA-Lin`), `main` at `fc4579d3`.
> Nothing behavioural landed from it: one micro-optimisation was measured
> and reverted, and the family's two exit paths are restated with numbers.

## Question

By count this is the largest unsolved family in the corpus: 117 tasks, 4
solved in the recorded run, 115 of them expected `sat`.  Is it at the edge
of the limit – a cheaper SMT query away – or far from it?

## Finding 1: it is both, and neither half is large

| run (30 s or as given) | solved |
|---|---|
| the campaign protocol, 14 parallel jobs, 30 s | 4 |
| 6 jobs, 60 s (host load 26–37) | 11 |

The eleven solve in 1.6, 2.0, 9.5, 14.2, 30.0, 31.1, 35.8, 42.9, 50.3,
52.6 and 56.9 s.  So a query twice as cheap moves the edge by about seven
tasks, not by a hundred.

One of the eleven is a clean edge case: `om1_with_relays_validity_000`
proves alone in 14.4–17.0 s whatever the limit given (20, 30, 60 s – the
search is the same every time: 4 levels, 143 POBs, 2 468 SMT queries) and
does not finish under the 14-job protocol.  On this host the protocol costs
a CPU-bound task more than twice its alone time; that is the same lesson as
`2026-12-12-fifteen-unknowns.md` §5, seen from the other side.

The 106 that do not finish within 60 s are of two shapes (a sample of five
at 40 s):

| task | levels | POBs | SMT queries | lemmas |
|---|---:|---:|---:|---:|
| `general_4_17_validity` | 1 | 1 | 8 | 1 |
| `general_3_9_validity` | 3 | 31 | 794 | 46 |
| `general_5_6_validity` | 3 | 46 | 1 068 | 75 |
| `agreement_faulty_relay` | 4 | 314 | 8 065 | 285 |
| `general_4_4_validity` | 4 | 354 | 9 906 | 385 |

One is stuck inside a single query for most of its limit; the others grind
through thousands of queries of ~5 ms at levels 3–4 and do not converge.
A cheaper query helps the second shape only if twice the queries reach a
fixpoint, which the counters do not promise.

## Finding 2: the profile is the December 12 profile

`om1_with_relays_validity_000`, `--profile perf` with `pprof-signal`, 3 573
samples:

| stack | share |
|---|---:|
| `final_check` | 79.5 % |
| — `Simplex::pivot` with its `substitute_row_fast` | 33.6 % |
| `Spacer::mic_generalize_cube_inner` | 14.0 % |
| — `Simplex::make_feasible` (the LP solve proper) | 1.9 % |

The pivots are the final check's; the search's own work is a sixth of the
run.  This is the shape `2026-12-12-final-check-only-conflicts.md` §5
measured on another `sally` family, unchanged by everything landed since.

## Finding 3: the line the profiler blames is not the cost

18 % of the samples sat on one line – `checked_mul_r64(f, coef)` in the
"term absent" branch of `LinExpr::try_add_term_mul`, the product every new
term of a substituted row pays.  A factor of `1` or `-1` needs no product,
so a unit-factor path was added and measured on the deterministic task,
interleaved, by CPU time under a host at load 50: 18.3 / 17.4 / 15.1 /
14.6 s against 17.7 / 16.2 / 15.8 / 15.8 s – 16.33 s against 16.38 s on
average.  Nothing.  Reverted.  With SIGPROF sampling and inlining a sample
is charged to the call site of whatever was inlined into it; a share read
off one line is a place to look, not a cost to remove.

## Conclusion

The two exits are the ones the December 12 study named, and both are
projects rather than fixes: eager theory combination for the stuck queries,
and an incremental full check for the grinding ones.  For the second the
code carries its own warning – `resync_theory_state` records that keeping
the interned rows across checks was tried and reverted (two benchmarks 100×
slower, the cause never isolated) – so it starts with profiling those two
paths, as the note says.  Until then the family is out of reach beyond its
edge, and the edge is worth about seven tasks to a query twice as cheap.

## Reproduction

```sh
RUST_LOG=nixie_spacer::pdr=debug target/release/nixie -t 20 \
    chc-comp/sally-chc-benchmarks/oral_messages/om1_with_relays_validity_000.smt2
cargo build --profile perf -p nixie-cli --features pprof-signal
NIXIE_PPROF=/tmp/p.svg NIXIE_PPROF_TEXT=/tmp/p.txt target/perf/nixie -t 30 "$task"
```

The `Spacer: done` summary line is printed on some limit exits and not on
others; a task that prints it is not the rule.
