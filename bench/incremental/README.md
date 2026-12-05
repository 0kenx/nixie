# Incremental sessions (issue #102)

`gen.py SCRIPT STEPS` prints one of the three incremental scripts of issue
#72 at a step count, as the study
`agent/memory/studies/2026-11-30-perf-issues-71-83.md` describes them:

| script  | shape | what it exercises |
|---|---|---|
| `growing` | QF_LIA, one bound and one `check-sat` per step | the theory replay at each check's entry over a growing root trail |
| `chain` | QF_LIA, the growing context as one strict chain | the same, with the chain's fill-in under the replay (#73) |
| `assuming` | QF_UF, two units and one `check-sat-assuming` per step | the SAT trail across `push` / `pop` |
| `pushpop` | QF_LIA, n root bounds, then `(push)(assert)(check-sat)(pop)` per step | both |

```sh
python3 gen.py growing 2000 > growing_2000.smt2
../../precompile/<commit>/nixie --stats growing_2000.smt2   # the `; stats incr:` line
```

The `incr` line is the issue's instrumentation: `checks`, the root-trail
literals at the checks' entry split into `old` (already there at the check
before) and `new`, the full theory rebuilds by reason, and the SAT core's
root-level propagations.

The benchmarking rules are in
[`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
