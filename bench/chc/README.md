# CHC-COMP corpus

Role: measures the Horn-clause path (`(set-logic HORN)` / `--logic HORN` → `nixie-spacer`)
on three arithmetic tracks of the CHC-COMP 2026 benchmarks:

- `LIA-Lin` – linear (at most one predicate in a body), integer
- `LIA` – nonlinear, integer
- `LRA-Lin` – linear, real

Specification: [`spec/system/model-checking.md`](../../spec/system/model-checking.md) §4,
[`spec/system/cli.md`](../../spec/system/cli.md) §4.
Corpus guide: [`agent/memory/guides/corpora.md`](../../agent/memory/guides/corpora.md).
Recorded measurements: [`agent/memory/studies/2026-12-11-spacer-mbp.md`](../../agent/memory/studies/2026-12-11-spacer-mbp.md),
[`agent/memory/studies/2026-12-12-spacer-incremental-gg.md`](../../agent/memory/studies/2026-12-12-spacer-incremental-gg.md).
Where the remaining time goes (three failure classes, the SMT-layer gap
behind `LRA-Lin`, and a mechanism measured and reverted):
[`agent/memory/studies/2026-12-12-smt-fixed-equality-gap.md`](../../agent/memory/studies/2026-12-12-smt-fixed-equality-gap.md).
Why the enumerated-selector `LRA-Lin` queries stay open (conflicts only the
final check sees, ~6 ms each, a thousand of them):
[`agent/memory/studies/2026-12-12-final-check-only-conflicts.md`](../../agent/memory/studies/2026-12-12-final-check-only-conflicts.md).
The fifteen `unknown` answers: none is a timeout, ten have a validated `sat`
verdict, and they leave by two Spacer exits and a model the honesty gate
keeps refusing (the first lead to take):
[`agent/memory/studies/2026-12-12-fifteen-unknowns.md`](../../agent/memory/studies/2026-12-12-fifteen-unknowns.md).

## Files

- `fetch.sh` checks the corpus out into `<repo>/chc-comp` (gitignored;
  ~100 MB, sparse) at a pinned commit of
  [`chc-comp/chc-comp26-benchmarks`](https://github.com/chc-comp/chc-comp26-benchmarks).
- `expected.tsv` records the competition verdict per task read from that
  commit's `.yml` files by `chc.py expected`: `expected` (`sat`, `unsat`,
  or `-`), `basis` (`sat_validated`, `sat`, `unsat`), and `spacer_chccomp26`
  (z3 Spacer's competition answer).
- `eldarica-2.3.tsv` and `nixie.tsv` hold recorded 30 s full-corpus runs.

## Usage

```sh
bench/chc/fetch.sh
bench/chc/chc.py run --solver nixie --bin target/release/nixie \
    --track LIA-Lin --timeout 30 --jobs 8 --out /tmp/nixie.tsv
bench/chc/chc.py compare /tmp/nixie.tsv bench/chc/eldarica-2.3.tsv
```

`compare` exits non-zero when an answer contradicts a validated verdict or
when two recorded runs disagree (`sat` vs `unsat`).
