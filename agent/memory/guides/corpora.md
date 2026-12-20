# Test inputs

> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/system/verification.md`](../../../spec/system/verification.md) §5 for the rule and §3 for the gate; this page is how to fetch the corpora today.
> Content unchanged since it was written except for its links.

Every test obtains its input through `nixie-testcorpus` – `read`,
`read_bytes`, `require_path` or `read_or_skip!` – and that loader resolves
the path against the workspace root. There is no other way, so this page
is the one place that says where an input comes from. Two kinds exist.

## 1. Tracked fixtures

Small files under `<crate>/tests/fixtures/`, in git. A fixture whose plain
form would exceed the repository's size ceiling (no tracked file over 1 MB,
issue #70) is stored xz-compressed and the loader decompresses
it on read, so the test names the `.xz` file and sees the content:

| Fixture | Plain size | Pins |
|---|---|---|
| `nixie-sat/tests/fixtures/constraints_17_0.4_1.sanitized.cnf.xz` | 28.8 MB | the four cadical-reduce soundness arms (`reduce_arm_soundness_*.rs`: a satisfiable instance each arm once answered `unsat`) |
| `nixie-sat/tests/fixtures/summle_x4044.cnf.xz` | 3.9 MB | `minimizer_chrono_soundness.rs` (false `unsat` from over-strong clause minimization under chronological backtracking) and the CLI's `--preset cadical` DIMACS path |
| `nixie-sat/tests/fixtures/c7552.cnf.xz` | 156 KB | `drat_tracer_soundness.rs` (#226): a traced solve whose proof `drat-trim` refused before the fix, verdict right |
| `nixie-sat/tests/fixtures/sage2_bench_4683_elim_model.cnf.xz` | 147 KB | `drat_tracer_soundness.rs` (#226): a satisfiable cut on which the traced elimination published a model violating 10 clauses |
| `nixie-sat/tests/fixtures/sage2_bench_4683_elim_false_sat.cnf.xz` | 212 KB | `drat_tracer_soundness.rs` (#226): an unsatisfiable cut the traced elimination answered `sat` |

`constraints_17_0.4_1.sanitized.cnf` is byte-identical to the SAT
Competition 2024 copy in `satcomp2024/bench/`; `summle_x4044.cnf`
(sha256 `6fdc72e3…`) is the SATCOMP 2025 `summle_X4044` false-`unsat`
reproducer and is in no corpus on this machine. Both are tracked,
compressed, so that these soundness pins run in a fresh clone with no
corpus at all.

`c7552.cnf.xz` is the SATCOMP 2025 copy of the ISCAS-85 circuit
(`satcomp2025/main_2025/5c24cfeff…-c7552.cnf.xz`), tracked so the pin runs
without the corpus. The two `sage2_bench_4683_*` fixtures are in no corpus:
they are clause-minimized cuts of the CNF nixie blasts for
`QF_BV/Sage2/bench_4683.smt2` after z3's `simplify` (147,543 variables,
471,276 clauses; `NIXIE_DUMP_CNF`), each reduced while the property it pins
held. Their content hashes are in the test.

## 2. External corpora

Gitignored trees at the workspace root, fetched out of band. A test that
needs one and finds it absent **fails loudly** with a `[corpus-missing]`
diagnosis that names the file and the fix – a soundness test that cannot
run its input must never report success. `NIXIE_CORPUS_MISSING=skip` turns
that into a visible `[corpus-skip]` note and an early return, for a run
that deliberately goes without; a linked worktree reads the primary
checkout's copy automatically.

### The fetch step

A fresh clone runs `just test` in full after this one step. It is well
over 50 GB and takes a while, so run it once per machine and share the
trees between checkouts (symlink the roots into a worktree, which the
loader also follows).

```bash
# 1. SMT-LIB, release 2025, non-incremental benchmarks – the 12 logics the
#    tests and the differential sample read (Zenodo record 16740866, CC-BY-4.0;
#    the per-logic GitLab repos are the upstream). ~53 GiB unpacked.
mkdir -p /tmp/smtlib-dl && cd /tmp/smtlib-dl
base="https://zenodo.org/api/records/16740866/files"
for k in AUFLIA QF_ANIA QF_AUFLIA QF_BV QF_IDL QF_LIA QF_NIA QF_UF QF_UFIDL QF_UFLIA UF UFLRA; do
    curl -sL -C - --retry 3 "$base/$k.tar.zst/content" -o "$k.tar.zst" &
done; wait
for f in *.tar.zst; do zstd -t -q "$f" || echo "FAIL $f"; done   # integrity
cd <repo>/smt-lib && for f in /tmp/smtlib-dl/*.tar.zst; do tar --zstd -xf "$f"; done

# 2. SAT Competition 2025, main track – 400 CNF instances from the Global
#    Benchmark Database, named <md5>-<name>.cnf. The bench harnesses read
#    them; no test does.
mkdir -p <repo>/satcomp2025/main_2025 && cd <repo>/satcomp2025/main_2025
curl -sL -A 'nixie-corpus' 'https://benchmark-database.de/getinstances?query=track%3Dmain_2025&context=cnf' \
  | while read -r url; do curl -sL -O -J "$url"; done

# 3. SAT Competition 2024, main track – the nixie-sat tests read four of
#    its 399 instances, decompressed. The download names them by content.
mkdir -p <repo>/satcomp2024/bench && cd <repo>/satcomp2024/bench
curl -sL -A 'nixie-corpus' 'https://benchmark-database.de/getinstances?query=track%3Dmain_2024&context=cnf' \
  | while read -r url; do curl -sL -O -J "$url"; done
for n in 07e6413459f92b613498a719125b6239-j3037_10_mdd_bm1 \
         303480ca7e8322d771c94caf4ebd4e95-circuit_48in64out_with_700gates_4in4out_dist128_seed1.sanitized \
         8e720686372c5037f30b4fc7b1c71d48-constraints_17_0.4_1.sanitized \
         af750c18578d52e60472315692ad83c0-si2-b03m-m800-03; do
    xz -d "$n.cnf.xz"
done
# (the other 395 are not read by any test; delete them)
# 4. CHC-COMP 2026 arithmetic tracks (`LIA-Lin`, `LIA`, `LRA-Lin`; 2 970
#    tasks, ~100 MB sparse checkout at a pinned commit).
bench/chc/fetch.sh
```

### What reads what

| Root | Read by | Absent |
|---|---|---|
| `smt-lib/` | `nixie-solver/tests/{known_unsound_regressions,model_soundness_regressions,qfidl_dl_regressions}.rs`, the `check_bv` unit test; `bench/differential` | the tests above skip under `NIXIE_CORPUS_MISSING=skip`, otherwise fail loudly; `bench/differential/sample/selected*.json` lists the 270 pinned paths |
| `satcomp2024/bench/` | `nixie-sat/tests/{els_value_filter_soundness,preprocessor_slot_bound_regression,shrink_inprocessing_regression,watch_position_soundness}.rs` | same |
| `chc-comp/` | `bench/chc/chc.py` (CHC-COMP'26 `LIA-Lin`, `LIA`, `LRA-Lin` tracks) | fetched on demand by `bench/chc/fetch.sh`; no unit test requires it |
| `precompile/` | `nixie-sat/tests/otfs_tightness_regression.rs` (behind `NIXIE_SLOW_REGRESSIONS=1`); the perf gate's baseline binaries (`bench/perf_gate/BASELINE`) | the regression skips; the perf gate refuses to run |
| `satcomp2025/main_2025/` | `bench/perf_gate` (its `external.d/*.list`), the 3-way benchmark scripts | the gate runs on its eight tracked cells |
| `satlib/` | no test; a script corpus | – |

`precompile/` is not fetched but built: `precompile/<commit>/nixie` is a
release binary of that commit, made to compare a candidate against its
baseline at identical solver counters. `precompile/corpus-sc24f/` holds the
three SAT Competition 2024 instances the slow regression reads, under the
same `<md5>-<name>` spelling as `satcomp2024/bench/`.

## Bench inputs

`bench/` tracks a small, selected corpus and nothing over the size
ceiling:

- `bench/perf_gate/corpus/` – eight xz-compressed SAT Competition 2025
  instances (`MANIFEST.md`); the big cells are listed in `external.d/` and
  read from the corpus when it is present.
- `bench/ff/` – the QF_FF families. `bn254_chain_planted_1024x1536.smt2`
  is not tracked; `gen_chain.py` reproduces it byte for byte
  (`bench/ff/README.md`).
- `bench/differential/sample/all_smt2.txt` – a generated list of every
  `.smt2` under `smt-lib/`, 7 MB of machine-specific paths; the README's
  "Regenerating the sample" shows the `find` that produces it.

## Checking the ceiling

```bash
git ls-files -z | xargs -0 du -k | sort -rn | head    # nothing over 1024 anywhere
```
