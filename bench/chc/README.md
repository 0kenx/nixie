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
verdict; nine left through a model the honesty gate kept refusing – the
arithmetic solver's model snapshot skipped every term interned after a row,
which only an incremental session does – fixed, with a Spacer exit still
open. `nixie.tsv` now records 2 250 / 2 970 at 30 s (`LIA-Lin` 1 091,
`LIA` 1 113, `LRA-Lin` 46; 2 226 before), and the study says why its track
totals are worth less than its paired runs on a shared host:
[`agent/memory/studies/2026-12-12-fifteen-unknowns.md`](../../agent/memory/studies/2026-12-12-fifteen-unknowns.md).
Why the sat walk is neither the POB cubes' size nor the single-bound
widening (pruning implied literals loses tasks paired; the widening never
fires on one-literal cubes, and an exploration of its ray finds the right
invariant for one predicate, gains nothing on 48 unsolved tasks and loses
one on `LIA`):
[`agent/memory/studies/2026-12-13-cube-dominance.md`](../../agent/memory/studies/2026-12-13-cube-dominance.md).
The "no progress" exits are a false `unsat` in the LIA solver (two `div`/`mod`
definitions, one invalid conflict in 221; reduced to fourteen assertions, kept
as an ignored test):
[`agent/memory/studies/2026-12-13-false-unsat-lia-divmod.md`](../../agent/memory/studies/2026-12-13-false-unsat-lia-divmod.md).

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
