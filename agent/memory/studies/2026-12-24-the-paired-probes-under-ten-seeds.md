# The paired probes under ten seeds: a floor, a false pairing, and #261's cost under common random numbers at last

Measured 2026-12-24, on `main` at `f40c56fb`'s tree (nixie 0.4.9 for every
binary but one, built for this from the same commit), with the `SEEDS`
option this change adds to `bench/perf_gate/smt_probe_ab.sh` and
`paired_instructions.sh`. The handoff of
[`2026-12-24-the-seeded-differential-as-one-command.md`](../handoffs/2026-12-24-the-seeded-differential-as-one-command.md)
named it next: `spec/system/measurement.md` §4.2 makes common-random-numbers
pairing mandatory, and both probes ran one trajectory. It is also the record
#261 asked for, done the way §4 asks – which the
[`2026-12-23`](2026-12-23-sat-seed-on-the-smt-path.md) study could not, and
whose reading of `c7idw_s` this corrects.

## 1. What changed

`SEEDS=n` (default 0) runs the cells once more per seed after the default
pass, both arms under the same `NIXIE_SAT_SEED=sd × 7919` – the ten seeds
`env_ab.sh` and `run_gate.sh` already use. Each pass is the table the probe
always printed; `seed_summary.awk` then reports the ratio as a distribution:
the geomean per pass with its min, median and max, and per cell the geomean,
its extreme passes and the spread between them, widest first. The variable
is removed for the default pass, so a `NIXIE_SAT_SEED` in the shell seeds no
pass twice. Verdicts and counters are checked on every pass; a mismatching
cell is not a pair; a cell a pass leaves without a verdict is listed, not
dropped. With `SEEDS=0` the output is what it was, line for line.

Two things the change found on the way. **A solver that read stdin would
have eaten the cell list**: the SMT probe reads its cells on the loop's
stdin, and the child inherited it (my fake solver did exactly that, `cat
"$2"` with `$2` an option). The child's stdin is closed now. **An arm that
does not read the seed is named.** The probes record each arm's counters on
the default pass and tell the summary whether they moved under any seed; an
arm whose counters never moved does not read the row, or no cell here draws
from it, and the summary says which arm, on every seeded run where it is
so. The first wording was written from one morning's mistake ("the seed
moved nothing" when every ratio was equal) and the same-binary floor run on
the CNF twin showed it wrong: there both arms move together and the ratio
is constant. What the ratios cannot see, the counters can; the probes pass
what they know. Fed ratios alone, the summary names the symptom and what to
check.

Nine unit checks of the summary over a synthetic table (every number
computed by hand first: the geomeans, the median of an even count, which
pass is the minimum, the order by spread, the 5% list, the missing-pair
list, the mismatch row, the arm that did not move); thirteen mutations
attempted, the eleven that change a behaviour each caught, the other two
equivalent for every value the probes pass. The
two probes were run end to end against fake solvers that answer `unsat`,
`sat` or a shifted counter by the cell's name: the flags, the counts, the
exit codes with and without `EXPECT_TRAJECTORY_SHIFT`, the default output's
shape against the old script's.

## 2. The floor: the same binary against itself, eleven passes

`nixie-main-d0d17ecb` as both arms, `SEEDS=10`, both standing sets (28
cells, 60 s cap), 31 minutes at load 40–50.

- Per-pass geomean over the 28 cells: **0.9999 to 1.0003**, median 1.0000.
- Per cell: the widest spread is 1.005, on the shortest runs
  (`smt101358492275879472`, 0.9999–1.0050; `storecomm_t1_np_nf_ni_00050_001`,
  0.9980–1.0029), where a few thousand instructions of process start are a
  visible fraction. The long budget cells – pete2, storecomm_invalid, swap,
  vlsat3, the `xs` cells – sit at 1.0000 with spreads of a tenth of a percent.
- 308 pairs, every one valid: no seed pushed a budget cell past the cap,
  and the counters were identical on every pair, as one binary against
  itself must be.

The header's "reproducibility ~2e-7" was measured on one big cell; across
trajectories and cells the instruction counter's floor is **±0.05% per cell
at the widest and ±0.03% per pass**. A ratio outside that is the change's.

## 3. A false pairing, and how it showed

The first real pair I ran was #261's: `outputs/s261/bin/nixie-cycle`
against `nixie-main-2ad3f945`, `SEEDS=10`. Every pass came out equal to the
default – `c6n` 0.8174 eleven times to four decimals, spreads of 1.000 – and
for a minute I read it as "#261's effect is seed-independent". It was not a
measurement. **Both binaries predate #305**: the SMT path read no seed row
before it, and `--stats` under seeds 1, 2 and 7919 gives the same counters
for both, to the digit. The eleven passes were eleven copies of the seedless
comparison (×1.102 / 0.817 / 0.954), and the report's shape was the tell:
every pass equal to `none`, every spread 1.000. That is what the arm-that-did-not-move
line is for; the same pair now ends `NEITHER ARM'S COUNTERS MOVED UNDER ANY
SEED`, and `main` against the pre-#261 binary – the 2026-12-23 study's
shape – ends `THE BASELINE'S COUNTERS DID NOT MOVE UNDER ANY SEED`.

The same thing, backwards, is what the 2026-12-23 study's §4.2 had to do:
with a baseline that ignores the seed, it compared #261's solver *at each
seed* against the pre-#261 solver's *one* trajectory, and said so. It is a
comparison of each seeded candidate against a fixed point – §4.1's "a fixed
point against one draw" – and it could not tell the change's cost from the
seed's.

## 4. #261 under common random numbers

A baseline that has the seed row and not #261's change did not exist; it
was built for this: `main` at `f40c56fb` with #261's merge (`07cdd3c4`)
reverted cleanly (three source files and their tests), release-built, read
by the seed (63,380 decisions at seed 1 against 57,835 at seed 2 on `c6n`,
where `main` gives 64,754 and 57,780). Candidate `nixie-main-d0d17ecb` –
`main`'s solver, no solver source between it and `f40c56fb`. `SEEDS=10`,
`EXPECT_TRAJECTORY_SHIFT=1` (the change moves the three pete2 trajectories by
design; the 25 others keep identical counters and ratios of 0.9998–1.0005).
2000-conflict budgets, pinned instructions, 33 minutes.

**Per pass over the 28 cells:** 0.9495 to 0.9946, median 0.9807 – cheaper on
every pass, and the default trajectory is the least favourable of the
eleven.

**The three cells the change touches** (candidate / baseline instructions
to the 2000th conflict):

| cell | seedless figure | paired over the ten seeds | dearer passes | range |
|---|---:|---:|---:|---|
| `c7idw_s` | **1.103** | **0.948** | 4 of 10 | 0.735 – 1.146 |
| `c6n` | 0.817 | 0.740 | 0 of 10 | 0.570 – 0.965 |
| `f7b` | 0.954 | 0.716 | 0 of 10 | 0.516 – 0.902 |
| 30 (cell, seed) pairs | 0.951 | **0.795** | | |

Against the 2026-12-23 record, which compared each seeded candidate with the
one seedless baseline trajectory: `c7idw_s` 1.046 (dearer on 7 of 10),
`c6n` 0.782, `f7b` 0.739; 30 pairs 0.8455.

Three readings, in order of what they hold fixed.

1. **The seedless figure understated #261 on every cell.** The default
   trajectory is the change's worst of the eleven on all three (1.103, 0.817,
   0.954 are each the range's top). The single-seed gate saw the least of the
   gain; #261's "on balance cheaper" was right, and too modest.
2. **The unpaired record misread `c7idw_s`.** "Dearer on seven seeds" was
   the baseline's default trajectory being cheap against its own seeded ones,
   not the change: paired, `c7idw_s` is cheaper on six seeds and dearer on
   four, geomean 0.948. The spread is real and wide – 0.735 to 1.146 – so
   the honest statement is "cheaper on most seeds, dearer by up to 15% on
   some", which neither earlier record could make.
3. **`f7b` and `c6n` gain on every seed under pairing too**, and more than
   either record showed (0.716 and 0.740). On these two the earlier reading
   ("not a lucky trajectory") stands.

This is the case for §4.2 in one table: the same change, the same cells, the
same seeds, and three ratios – 0.951, 0.8455, 0.795 – that differ only in
how much of the seed each comparison held fixed.

## 5. The CNF twin

`paired_instructions.sh`, `SEEDS=2`, the same binary against itself on the
in-repo corpus (eight cells of 6 to 110 billion instructions, 150 s cap),
14 minutes at load 50–90: **1.0000 on every pass, 23 pairs**, every spread
1.000; the summary says nothing, one binary in both arms being the floor.
`WS_500_16_90_70.apx_1_DS-ST` had no pair on the default pass – it ran to
the cap and was killed before printing a counter, at a load near 100 – and
a valid pair under both seeds; the summary lists it. This run is also where
the first diagnostic showed wrong (§1), by crying "the seed moved nothing"
over a seed that had moved both arms together.

## 6. What it does not say

It is one change on three cells that reach the seeded check; #261's cost on
cells that reach it under other logics is not in either standing set. The
ten seeds are the gate's, `sd × 7919`, not a random sample. And it prices
the 2000th conflict, not a verdict: the budget cells are budget cells
because their verdicts take minutes.

## 7. Not done

- A seeded pass of `run_gate.sh` for this pair (`GATE_SEEDS=10`): the
  conflict-count view of the same question.
- The cells that reach the seeded check outside QF_UFIDL: none is in the
  standing sets (the 2026-12-19 note in `smt_probe_cells.txt` says so).
- The harness's verdict cells under seeds are the same cells; a cell whose
  verdict flips with the seed would show as `VERDICT-MISMATCH` only against
  the other arm, which is right.

## 8. Artifacts (dev box, gitignored, `outputs/s405/`)

`bin/nixie-no261-f40c56fb` (`main` with #261 reverted); `floor.log`,
`dl261.log` (the false pairing), `paired261.log`, `cnffloor.log`.
