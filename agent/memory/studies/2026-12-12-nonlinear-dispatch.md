# Nonlinear dispatch on the QF_ANIA corpus

Study for [#163](https://github.com/0kenx/nixie/issues/163), 2026-12-12.
The branch starts at `ad3be378`. The issue pins `750bab4b` for its 13
solved inputs. On the starting revision, `avg20_true-unreach-call.i_2`
already returned `unknown`, leaving 12 decisive comparisons.

## Cost on the pinned inputs

The sample is the 13 QF_ANIA rows in
`outputs/perf-scan-2026-12-06/easy/ins.tsv`. Each run used the original
header, a 12-second limit and Z3 4.16.0. I measured each CLI from process
start with `taskset -c 6 perf stat -e cpu_core/instructions/u -- …`.
The ratios are geometric means of Nixie instructions divided by Z3
instructions on the same input. The pinned column is a fresh run of
`precompile/750bab4b/nixie` using the same counter setup as the candidate.

| Inputs | Verdict | Solved by both builds and Z3 | Pinned / Z3 | Candidate / Z3 |
|---|---|---:|---:|---:|
| 20190429 UltimateAutomizer, sum10 | sat | 8/8 | 766.79× | 2.35× |
| 20190429 UltimateAutomizer, avg20 | sat | 4/4 | 471.99× | 69.90× |
| UltimateAutomizer, cs_lazy | unsat | 1/1 | 55.19× | 34.58× |
| All | | 13/13 | 539.42× | 8.20× |

`sum10_true-unreach-call_true-termination.i_0.smt2` fell from
11,520,590,160 to 14,015,653 instructions. The one increase against
the pin was `avg20…i_2`, from 4.49 to 6.87 billion instructions.
On the 12 inputs also solved at `ad3be378`, the ratio fell from
629.32× to 6.30×.

## Routing and header comparison

The pinned logic contract rejects 10 of the 157 files when relabeled
`QF_AUFLIA`. Tracing `nixie_solver::nl_route=debug` under the original
header confirmed NIA dispatch for all 10. Three of the other 147 also
require NIA because the contract's product check misses symbolic divisors.
They are the 2019 rangesum40 iteration 19 trace and floppy2 cases 0 and 2.

With `--decision-limit 5000 --conflict-limit 100`, changing only the header
gave identical responses on all 147 files (9 sat and 138 unknown).
A second run with a 12-second limit and no decision or conflict limit gave
23 sat pairs, 5 unsat pairs, 36 unknown pairs and 83 paired timeouts.
Z3 agreed with all 28 decisive pairs on the original inputs.
An unknown or a timeout provides no evidence of correctness.
