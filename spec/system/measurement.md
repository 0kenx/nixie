# Measurement

**Scope.** How a change to the solver's search is measured, claimed and
landed. It applies to every change that alters the *path* the search takes
without altering the answer – branching, phase, restarts, rephasing, clause
deletion, in-processing schedules, stabilization, cache and tier policies,
every learned variant of these – and to the landing of any change to a
solving path. It does not apply to soundness: a wrong answer is a bug at
n = 1 ([`verification.md`](verification.md) §2.1).

The evidence that motivated each rule – the measured noise, the case
studies, the addenda – is in the guide
`agent/memory/guides/benchmarking.md`; this page states the rules.

## 1. Metrics

1. **The primary metric is a deterministic work counter** (conflicts,
   decisions, propagations, instructions-to-verdict, or a sum of the
   reference solver's tick counters), never wall-clock time. Wall-clock
   time is a contaminable, nondeterministic quantity; using it as a policy
   input would make the solver nondeterministic and break reproduction,
   the parity suite and differential fuzzing.
2. **The counter's coverage is verified before it is used.** A counter
   that excludes work the change touches (local-search ticks, an
   in-processing phase) measures a different question; the report says
   which work the counter covers, and a record that claims coverage without
   checking it is invalid.
3. **Wall-clock time is reported separately**, measured on a quiet machine,
   as a sanity check that the deterministic proxy tracks reality.
4. **Cost and score are both reported.** A geomean cost ratio answers "is
   the search cheaper?"; solved-at-cap answers "how many instances finish
   inside the cap?". They come apart under the heavy tail, so every report
   carries both from the same paired runs.
5. Cross-solver tick definitions are not interchangeable; a comparison
   states each side's counters instead of dividing unlike totals.

## 2. The landing gate

Every commit that touches solving – the SAT core, a theory, the
combination, the preprocessing, a default – clears, besides the soundness
gates:

```bash
bench/perf_gate/run_gate.sh          # the baseline pinned in bench/perf_gate/BASELINE
```

It compares the candidate against a pinned precompiled binary on a fixed
in-repo corpus (and the big external cells when the corpora are present)
at deterministic counters, verified bit-identical across repeated runs:

| Outcome | Verdict |
|---|---|
| a verdict mismatch against the baseline | **FAIL** – a soundness canary |
| a drop in solved count, or a lost sample's budget overrun | **FAIL** |
| conflicts geomean ≤ 1.05 | **PASS** |
| conflicts geomean 1.05–1.15 | **WARN** – the delta is recorded in the landing message |
| conflicts geomean > 1.15 | **FAIL** – measure, justify or fix before landing |

1. The baseline is re-pinned as a deliberate act: land, cache the binary
   under `precompile/<commit>/`, update `BASELINE`, and say so in the
   commit.
2. An effect too small for the single-seed gate is replicated with
   `NIXIE_SAT_SEED=<u64>` over ≥ 10 seeds (§4): `run_gate.sh` with
   `GATE_SEEDS=10`, and the paired instruction probes with `SEEDS=10`.
3. A change that touches shared solver code ships with a fresh SMT
   differential at the landing commit: a SAT-core change is an SMT-path
   change whenever the embedded CDCL(T) core executes it.

## 3. Claims of improvement

1. **Every heuristic comparison ships with a matched null**: a placebo that
   perturbs the search as hard as the change – same magnitude, timing,
   frequency, code path, determinism and number of choices – differing
   only in the semantic content claimed to do the work. The reported
   quantity is `treatment effect / matched-null effect`; a ratio ≤ 1 is no
   result, whatever the raw number looked like.
2. **The null is verified to move the cost** before it is trusted; a null
   that barely perturbs makes any change look good.
3. **Selection opportunities are equal**: a method that takes the best of
   *k* candidates is nulled by a best-of-*k* over scrambled scores.
4. **A learned model is nulled by permuting its weights or shuffling its
   labels**: the marginal output distribution stays, the input→output
   mapping goes. A model that still "wins" was never using its input.
5. **The neutrality band is ±5%** of geomean cost, reported as *neutral* –
   no win or loss language, no landing or reverting on it alone. A
   pre-registered go-bar inside the band prices a change's complexity; a
   landing inside the band that fails its bar is "neutral, below the bar".
6. **A component-level effect above the band with a neutral end-to-end
   result is landable** when the component gain is measured real and the
   landing adds no new risk – verified inert or measured on every path
   that executes the component, not only on the presets benchmarked.
7. **The band applies to paired, deterministic, complete-work metrics
   only**; unpaired or single-seed numbers do not borrow it.
8. **Report per family, and SAT and UNSAT separately.** An aggregate-only
   report is not accepted.
9. **Solved-at-cap gains are treated like any other measurement**: paired,
   ≥ 10 seeds, matched null; the flip *list* is the evidence, not the flip
   *count* – a change that gains six files and loses four has produced a
   reshuffle unless the gains concentrate where the mechanism predicts.
10. **The regime is stated in the pre-registration**: whether the change
    targets instances whose median cost is above or below the cap. Behind
    the cap, variance is worth buying; ahead of it, determinism is.

## 4. Seeds and pairing

1. **A deterministic policy compared with a stochastic baseline at one
   seed compares a fixed point with one draw.** The baseline is reported as
   a distribution over ≥ 10 seeds, never as a point.
2. **Common-random-numbers pairing is mandatory**: the same instances, the
   same seeds, the same order across arms.
3. **A hindsight-selected configuration is replayed at a fresh seed**
   before its gain is claimed; an oracle selected per instance or per
   decision is an upper bound, not a policy.
4. **A diagnostic for chaos**: when an effect appears only on the instances
   whose seed-noise is largest, it is measurement, not effect.
5. **Oracle-agreement is a screening metric**, not a result: it ranks
   candidates cheaply on held-out instances; the survivor still climbs the
   ladder of §6 and needs the matched-null comparison before a default
   changes.

## 5. The result store

1. **Run once, reuse everywhere.** Every run is recorded on disk in the
   per-machine, gitignored tree as one JSON record per `(instance × config
   × seed)` under the `nixie-bench-record/1` schema, and reused by every
   later experiment that needs that exact cell. An existing cell is never
   re-run to get a nicer number; a superseded record is deleted explicitly
   and the write-up says why.
2. **Identity is the join key** `(host id, git sha, binary sha256, suite,
   instance sha256, config hash, seed)`. The config hash is the hash of the
   canonical flags: two arms with different labels and identical flags are
   the same cell. A behavioural difference that is not in the flags does
   not exist.
3. **Per machine.** Records are never committed and never compared across
   hosts; tooling refuses to mix hosts by default. A dirty-tree run is
   excluded from reuse.
4. **Required fields** make the discipline part of the data: the host, the
   tree state and binary hash, the content-addressed instance with its
   family, the arm's role (`treatment`, `null`, `baseline`, `reference`),
   the primary metric with `counter_coverage_verified`, the optional
   wall-clock, and the verdict with whether its model or proof was checked.
5. **The experiment protocol**: write the manifest and the
   pre-registration (§6.2) before running; compute the missing cells; run
   exactly those with the target commit's precompiled binary; record each
   run immediately; compare arms by joining on `(instance, config, seed)`.

## 6. Discipline

1. **The escalation ladder**: `telemetry / oracle study → shadow mode →
   flag-gated matched-null A/B → default flip`. No behaviour changes before
   the previous rung passes with pre-registered exit criteria.
2. **Pre-register falsification**: the go/no-go metrics and the
   falsification criteria are written into the study before anything runs;
   post-hoc metrics migrate toward whatever moved. An intermediate proxy
   is not success.
3. **The strongest-baseline rule**: the baseline arm is the strongest
   existing Nixie path for the class, and a reference implementation is
   present where one exists – kissat as the goal and CaDiCaL as the parity
   source for SAT-side work, Z3 for SMT. Beating a weakened or superseded
   arm proves nothing.
4. **Tick-accounting changes are schedule changes** and need their own
   matched-null study before they are classed as engineering.
5. **Isolated policies are never tuned against PAR-2 or wall-clock.**
6. **Complete fallback or no merge**: a new mechanism degrades to the
   trusted path or returns `unknown`; exhaustion never fabricates a
   consequence, a model or an answer.
7. **Negative results are recorded** as studies under
   `agent/memory/studies/`, with the verdict; a cancelled idea with a
   recorded result is a finished step.
8. **Sound-by-construction mechanisms** – those whose soundness is an
   argument, not a measurement – may be enabled by default when a screening
   shows no obvious regress: a full differential at the new default with
   zero verdict disagreements and a solved count not worse than before.
   The default flip still ships with that differential and the parity run;
   if a later multi-seed A/B shows the flip was wrong, the revert is a
   one-line change, not a measurement program.
