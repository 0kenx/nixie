# MaxSAT benchmark

The performance sample for `nixie --maxsat` (issue #175):
189 instances of the [MaxSAT Evaluation 2021](https://maxsat-evaluations.github.io/2021/)
complete track, 96 unweighted and 93 weighted. Each is the instance at a fixed stride
through one family's members of at most 3 MB compressed, up to two per family, over
the 51 unweighted and 52 weighted families. `instances.txt` lists the archive members.

```bash
python3 -I bench/maxsat/fetch.py                   # ~190 MB, by HTTP range requests
bench/maxsat/run.sh target/release/nixie > r.tsv   # candidate, pinned baseline, z3
python3 -I bench/maxsat/summarize.py r.tsv
```

`fetch.py` reads the two evaluation archives (3.2 GB and 11.8 GB) by byte range and
extracts only the pinned members, into `bench/maxsat/instances/<track>/<family>/`
(gitignored). Each instance names its own `sha1sum` in its header.

`run.sh` runs every instance under the candidate, the baseline (default: the perf
gate's pinned binary) and z3 when it is on `PATH`, at `CAP` seconds (default 60) with
`JOBS` in parallel (default 6). Each line of output gives the arm, instance, verdict,
cost, user-space instructions (`perf stat`, both core types summed) and wall-clock
seconds.

- `SEED=<u64>` passes `NIXIE_SAT_SEED` to both Nixie arms (seed replication).
- On a host with more than one core type, pin the whole run to one
  (`taskset -c 0-7 bench/maxsat/run.sh …`): unpinned, a process the scheduler
  moves between core types is counted differently on each, and with identical
  search counters the instruction ratios cluster near 0.5 and near 2.
- `python3 -I bench/maxsat/duplicates.py` counts repeated soft clauses in the
  pinned sample (0.02 % of its clauses, in five instances).
- `ENV="NAME=VALUE …"` sets switches on the candidate only; the RC2 switches are
  listed in `nixie-cli/src/maxsat.rs`, `config_from_env`.
- `ARMS="cand base"` leaves z3 out.

`summarize.py` gives, for each arm:

- the counts of `optimal`, `sat` (a model found before the cap, without proof), `unsat`
  and `unknown` answers;
- the cost disagreements with z3 (z3 prints a cost only when it proved it optimal);
- the paired instruction geomean over instances both arms proved optimal;
- the instances only one arm proved optimal.

An `optimal` cost that differs from z3's optimum is a soundness failure, unless
z3 is the one in error. Its WCNF reader gives wrong costs when weights have 13 digits or
more: on two `simNo_*` instances it reports costs that no sum of the instance's
weights can make. Settle a disagreement through `wcnf2smt.py`, which hands z3's
SMT-LIB optimizer the same instance with exact integer weights.

## The cost at the cap

`summarize.py` scores proofs. `score.py` scores the anytime answer: the cost a run
reaches before the cap, with the MaxSAT Evaluation's incomplete-track score.

```bash
python3 -I bench/maxsat/score.py base.tsv cand.tsv [more.tsv …]
```

An instance scores `(best + 1) / (cost + 1)` in a run, where `best` is the cheapest
cost any of the given runs found, and 0 if the run found no model. For each run it
prints:

- the sum of that score over every instance;
- the same sum over the *open* instances, those not every run proved optimal;
- the number of instances where it found a cheaper or a dearer model than the first
  run.

## Seed sweeps

`sweep.sh` measures each RC2 switch on its own. It runs the candidate with
the defaults and with each refinement turned off, under ten seeds: AM1, WCE,
soft-clause grouping (one selector per distinct soft clause; off, one per soft
clause), stratification, minimization, hardening, exhaustion, trim, the initial
model.

```bash
bench/maxsat/sweep.sh target/release/nixie sweep-out   # 10 arms × 10 seeds
python3 -I bench/maxsat/sweep_summary.py sweep-out
```

The instance set is `sweep_instances.txt`: the 86 instances the first RC2 build
proved optimal in under 20 s. Every arm finishes them well inside the cap, so the
paired instructions compare the same proofs.

`sweep_summary.py` gives, for each arm against the defaults:

- the optimal count per seed;
- the paired instruction geomean per seed, with its median, range and pooled value
  across seeds;
- the noise floor, which is the defaults against themselves under the other seeds.

An arm whose geomeans sit inside the noise floor has no measured effect.
