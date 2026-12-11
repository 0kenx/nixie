# CHC-COMP corpus (issue #207)

The Horn-clause path (`(set-logic HORN)` → `nixie-spacer`) is measured on
three arithmetic tracks of the CHC-COMP 2026 benchmarks:

| track | tasks | clauses |
|---|---:|---|
| `LIA-Lin` | 1 406 | linear (at most one predicate in a body), integer |
| `LIA` | 1 287 | nonlinear, integer |
| `LRA-Lin` | 277 | linear, real |

## Files

- `fetch.sh` checks the corpus out into `<repo>/chc-comp` (gitignored;
  ~100 MB, sparse) at a pinned commit of
  [`chc-comp/chc-comp26-benchmarks`](https://github.com/chc-comp/chc-comp26-benchmarks).
- `expected.tsv` is the verdict per task, read from that commit's `.yml`
  files by `chc.py expected`: `expected` is `sat`, `unsat` or `-` (no tool
  solved it at the competition); `basis` is the `majority_vote_verdict`
  (`sat_validated` – a model checked by the competition's validation
  track; `sat`/`unsat` – a majority, unchecked); `spacer_chccomp26` is
  z3 Spacer's answer at the competition.
- `chc.py` runs a solver over a track and compares results:

```sh
bench/chc/fetch.sh
bench/chc/chc.py run --solver nixie --bin target/release/nixie \
    --track LIA-Lin --timeout 60 --jobs 8 --out /tmp/nixie.tsv
bench/chc/chc.py compare /tmp/nixie.tsv bench/chc/eldarica-2.3.tsv
```

`compare` exits non-zero when an answer contradicts a *validated*
verdict: that is a soundness bug. A contradiction of a majority verdict is
listed for a reader to check.

- `eldarica-2.3.tsv` (the baseline) and `nixie.tsv` are recorded runs (see
  below).

## Recorded runs

Both runs: 30 s per task, the whole corpus, on a 20-thread host at load
average ~55 (other sessions' builds and tests), so an answer near the limit
may flip between runs. An `unknown` at 98 % of the limit or later is counted
as a `timeout`; an `unknown` before that is the solver giving up.

- `eldarica-2.3.tsv`: Eldarica 2.3, built from `9c3addb` (2026-10-09) with
  `sbt assembly`, run as `eld -t:30` on OpenJDK 11, 6 jobs.
- `nixie.tsv`: `target/release/nixie --timeout 30` from this branch, 4 jobs.

| track | solver | sat | unsat | unknown | timeout | error | wrong |
|---|---|---:|---:|---:|---:|---:|---:|
| LIA-Lin | Eldarica | 451 | 213 | 0 | 742 | 0 | 0 |
| LIA-Lin | nixie | 193 | 16 | 991 | 206 | 0 | 0 |
| LIA | Eldarica | 467 | 284 | 0 | 534 | 2 | 0 |
| LIA | nixie | 0 | 0 | 1 287 | 0 | 0 | 0 |
| LRA-Lin | Eldarica | 16 | 4 | 0 | 257 | 0 | 0 |
| LRA-Lin | nixie | 0 | 0 | 5 | 272 | 0 | 0 |

No answer of either solver contradicts an expected verdict, and the two
never disagree. nixie's `unknown`s are Spacer refusing a system outside its
fragment (`nixie-spacer/src/pdr.rs`, `is_supported_fragment`): one
predicate, at most one in a body, distinct variables as its arguments, no
auxiliary variable in an init or query constraint. That covers all of LIA
and 991 of LIA-Lin's tasks. Of the 415 LIA-Lin tasks inside the fragment
nixie answers 209; 156 of them Eldarica does not answer in 30 s (153 from
`vmt-chc-benchmarks`, all `sat_validated`; nixie's median time on them is
0.9 s). LRA-Lin is inside the fragment and times out: the predecessor search
pins every state variable to a value, and over the reals there is no end
of values. That, and the auxiliary-variable restriction, is what
model-based projection (#207) removes.

Eldarica's two errors are `hcai-bench/arrays_orig/selection_sort_*`: its
parser rejects the predicate name `exit` (a syntax error, not a verdict).
