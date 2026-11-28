# Handoff: performance-optimization campaign (2026-11-14, HEAD `1bc1dc16`)

You are continuing a long-running performance campaign on nixie (pure-Rust
SMT solver, ~440kloc, 17 crates).  Read `AGENTS.md` first – it is canonical
(soundness rules, verification bar, git discipline, benchmarking protocol).
This handoff adds campaign-specific state that exists nowhere else in one
place.

## Where things stand

Three profiling scans + two differential scans (nixie vs z3/CaDiCaL/Kissat)
have been run.  Every identified item is either **landed**, or **closed with
a measured negative and a documented precondition** in
`agent/memory/studies/` (see `2026-11-10-perf-opportunity-scan.md` through
`2026-11-14-qfbv-differential.md`, plus `2026-11-12-diff-scan-4.md` – the
QF_LIA thread – and `2026-11-14-dimacs-preset-study.md`).

Landed this campaign (most recent last): FxHash interner + hashcons
hash-reject, O(1) simplex column removal, EUF term_to_node trail, Arc row
sharing, checked-i64 nl_eval, ScanProbes, iter_views, the derive-memo
(bound-version stamps), `--mbqi-max-rounds` work unit, deep-encode cap +
1 GiB CLI stack worker, **three soundness fixes in the propagation channel**
(i64-wrapping accumulation; reason-id aliasing across scope rollback; the
single-term latch that re-armed on the 3rd term – see
`agent/memory/studies/2026-11-12-diff-scan-4.md` for the full root-cause chain),
gate split (`bound_prop_armed` vs `is_dl_family`), and the **lean-BV path
v1+v2** (QF_BV-declared problems skip redundant EUF treatment of equalities:
gryzzles-as-BV 13.2s → 5.3s; QF_BV sample 138→142/165 vs z3, zero wrong
verdicts).

## The open work items (ranked, each with its measured precondition)

1. **AIG-style structural hashing in the bit-blaster** (QF_BV class gap).
   Diagnosis in `agent/memory/studies/2026-11-14-qfbv-differential.md`: BBB-32
   spends 27s in blast+SAT over a circuit miter whose sides z3 collapses
   in 0.03s (`NIXIE_PRE_TRACE` proves preprocessing is instant and finds
   nothing – the collapse is structural).  `nixie-theories/src/bv/
   bitblast_advanced.rs` (AIG machinery) is the natural base.  Gate:
   stratified QF_BV sample solve-rate, zero wrong verdicts, full bar.
2. **`theory_i_arith`-class general arithmetic** – the convergent
   precondition behind THREE closed threads: LIA propagation (wisa/bofill/
   nec-smt classes, scan-4), dense-DL routing (gryzzles-as-IDL 31s vs z3
   0.25s; both sparse and simplex fallbacks measured slower than the dense
   core), and the CDCL(T) wrapper residual.  Weeks-scale; read
   `../temp/z3/src/smt/theory_arith*` first.  The propagation channel is
   now correctness-CLEAN (`NIXIE_APROP_VERIFY` oracle runs 0/500 invalid)
   and its re-widening precondition is a row-driven schedule – but
   measured NET NEGATIVE solve-rate as of `65a366d3`; do not re-arm
   without the redesign.
3. **SAT core on structured/industrial CNF** (2–26× vs kissat on satcomp
   mid-size; PBAG class: `analyze`/`reason` 33% = clause-header cache-miss
   attribution).  Watch layout is at kissat parity (8B direct+blocker,
   AVX2 block filter, BIG-only binaries); the gap is heuristic
   (inprocessing schedules).  Any change is heuristic-class: pre-register
   per `agent/memory/guides/benchmarking.md`.

## Process discipline that this campaign learned the hard way

- **Differential before believing any single-instance number.**  The DIMACS
  preset study: a 1.8× "win" that was 27× seed-spread noise.  Use
  `NIXIE_SAT_SEED=<u64>` (both DIMACS paths), ≥10 seeds, fixed instance
  lists, and matched caps.  Never compare runs at different timeouts.
- **Equivalent-work changes must be counter-identical** (`STATS=1`
  conflicts/decisions/propagations).  The lean-BV gates were validated this
  way; the aprop oracle (`NIXIE_APROP_VERIFY=2` reconstructs every pushed
  clause as SMT-LIB, checkable with z3) is the tool for
  soundness-sensitive work – it found all three channel bugs.
- **Gates must be `&&`-chained into the commit command.**  Separate shell
  lines fail silently (twice this campaign).
- **Never `git restore`/`checkout --`/`stash`** – inverse edits only
  (violated three times under time pressure; each provably harmless only
  because the edits were my own, but the rule exists for the day they
  aren't).
- **Revert probes by inverse edit**, record every negative result in the
  study (the repo's own rule), and archive raw cells under
  `agent/memory/studies/data/`.

## Profiling how-to (the part that wastes hours if unknown)

- `perf_event_open` is blocked in this sandbox.  Use the pprof crate at
  250 Hz **inside a sync-process harness** (a ~20-line bin linking
  `nixie-solver` + `Context::execute_script`, watchdog thread dumps the
  flamegraph so timeouts still profile).  Rebuild with
  `RUSTFLAGS="-C force-frame-pointers=yes"`.
- **The CLI cannot be profiled directly**: `async fn main` + tokio + the
  1 GiB stack worker break FP unwinding (frames truncate at
  `start_thread`; only the sample count survives).  The sync harness is
  the workaround.  Known flakiness: completion-vs-watchdog dump races
  produce 1–2-sample SVGs intermittently – rerun until deep frames
  appear.  The landed `--features pprof-signal` + `NIXIE_PPROF=<svg>` CLI
  hook has the same limitation; keep it for count-only checks.
- Flamegraph leaf-attribution: single-accessor frames at 30%+ = cache
  misses, not code cost (seen four times).  Verify mechanism before
  optimizing.

## Benchmarking corpora (all in-repo, don't `find /`)

`smt-lib/non-incremental/{QF_LIA,QF_BV,QF_UFIDL,QF_IDL,QF_UFLIA,AUFLIA,UF,...}`
(family-stratified sampling scripts are in the studies' data dirs and are
re-creatable with fixed seeds – record the seed in the study);
`satcomp2024/bench`, `satcomp2025/main_2025`, `satlib/RND3SAT` for CNF.
z3 4.16.0 is installed; cadical/kissat binaries at `../temp/*/build/`.

## Verification bar (per AGENTS.md, unchanged)

Per-commit: clippy `-D warnings` (check ITS exit code, never trust piped
output), fmt, `cargo doc`, targeted package tests.  Every ~3 commits or at
any landing: full `cargo nextest run --release --workspace --all-features`
(12,800 tests), `./bench/z3_parity/run_parity.sh` (expect 171 Correct /
0 wrong / 6 inconclusive vs z3 4.16.0), `bench/perf_gate/run_gate.sh`
(PASS).  Binaries are cached per commit under `precompile/<full-sha>/` –
copy after landing; the docs-only commits intentionally have none.

## Session-start checklist

1. `git log --oneline -15`, `git status` (expect clean at `1bc1dc16` or
   its descendants), `git worktree list`.
2. Pick from the ranked items above; re-read its study section first –
   each carries its precondition and the measurements that closed it.
3. If extending the lean-BV path or the propagation channel, re-run the
   relevant oracle/differential FIRST to confirm the baseline behavior
   still matches the studies.
