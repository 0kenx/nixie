# The precompile cache

> **Guide** – describes the tree as it is, not a requirement; verified
> against the tree on 2026-11-29. The rules are in
> [`spec/system/measurement.md`](../../../spec/system/measurement.md) §2
> (the landing gate and its baseline) and
> [`spec/system/engineering.md`](../../../spec/system/engineering.md) §7
> (what a landed step may leave behind).

`precompile/` is a per-machine tree under the repository root, gitignored
in full. Nothing in it is committed, because nothing in it travels: a
binary is compared only with a candidate built on the same machine, and a
benchmark record is comparable only with records of the same `host.id`.

## Layout

```
precompile/
├── <commit>/                 # one directory per landed commit whose binary is kept
│   ├── nixie                 # release binaries of that commit: the solver,
│   ├── nixie-tla             # the TLA+ checker, an example …
│   └── benchmark/            # the result store for that commit
│       ├── runs/<suite>/<instance>__<inst8>__c<cfghex16>__s<seed>.json
│       └── trans/*.tsv
└── corpus-sc24f/             # where present: the three SAT Competition 2024 instances
                              # the slow regression reads, under <md5>-<name>
```

`<commit>` is the short hash of the commit the binary was built from. The
result store's layout and the `nixie-bench-record/1` schema are in
[`benchmarking.md`](benchmarking.md) §9; the slow regression and the
`corpus-sc24f/` cells are in [`corpora.md`](corpora.md) §2.

## What it is for

1. **The perf gate's baseline.** `bench/perf_gate/run_gate.sh` compares
   the candidate binary with the one named in `bench/perf_gate/BASELINE`
   at identical solver counters. Re-pinning the baseline is a deliberate
   act: land the commit, build its release binary into
   `precompile/<commit>/`, update `BASELINE`, and say so in the commit
   (`spec/system/measurement.md` §2).
2. **An A/B's other arm.** A study that compares a candidate with a
   landed state builds both from the tree and keeps the baseline binary
   here for the length of the study; the study's handoff names the
   directory it kept and why.
3. **The result store.** Every recorded run of a harness lands under the
   commit's `benchmark/`, so a later study reuses a measured cell instead
   of re-measuring it.

## Making a baseline

```bash
cargo build --release -p nixie-cli                          # the binary the gate runs
sha=$(git rev-parse --short HEAD)
mkdir -p precompile/$sha && cp target/release/nixie precompile/$sha/
printf '%s\n' "$sha" > bench/perf_gate/BASELINE             # with the commit that says so
```

Build from a clean tree: the record's `git.dirty` flag excludes a
dirty-tree run from reuse unless a harness is asked for it explicitly.

## What it costs

The tree grows by one directory per kept commit; a release binary is
about 9 MB stripped and a result store grows with every harness run. A
directory is removed when no study names it and the baseline has moved
past it (`spec/system/engineering.md` §7.3: a worktree's artifacts are
removed when the step lands; a baseline binary may stay).
