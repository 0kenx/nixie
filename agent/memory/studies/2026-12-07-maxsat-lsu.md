# Study – issue #181: core-boosted linear search after the RC2 core phase

**Study** – 2026-12-07. It follows `2026-12-07-maxsat-rc2.md` (issue #175, PRs #179).

- **Inputs:** the 188 instances of `bench/maxsat` at a 60 s cap, and the 86 of
  `sweep_instances.txt` for the minimization-budget sweep.
- **Binary:** `cargo build --release -p nixie-cli` on `feat/maxsat-lsu` (`c1fd9c2d`).
- **Measurement:** user-space instructions by `perf stat`; the cost at the cap
  scored by the new `bench/maxsat/score.py`.
- **Load:** the machine ran at a load average of 150–190 on 20 cores from other
  sessions for the whole study. On the full bench, the defaults' proved-optimal
  count ranged from 96 to 105 across three seeds. Wall-clock outcomes (optimal
  counts and the cost at the cap) are therefore read across seeds only. The
  instruction ratios are the stable figures.

## What landed

**Linear search.** `Rc2Options::lsu_after` (`NIXIE_MAXSAT_LSU_AFTER=<conflicts>`),
off by default.

- **Trigger:** once the SAT core has spent that many conflicts and a model
  exists, the core phase stops.
- **Search:** the engine bounds the reformulated objective below `upper − lower`
  and tightens the bound with each model (Berg, Demirović & Stuckey, CPAIOR
  2019). The first refutation proves the best model optimal.
- **Encoding:** a generalized totalizer (`nixie-opt/src/maxsat/oll/gte.rs`; Joshi,
  Martins & Manquinho, CP 2015):
  - sums at or above the bound share one output;
  - the root's outputs are chained, so one assumption sets the bound;
  - the weights' gcd is factored out, so unit weights give a plain totalizer.
- **Limit:** past `lsu_max_clauses` (default 1 M), the core phase simply
  continues.

**The exact objective, and a corrected claim.** The first draft bounded the sum
of the live selectors' weights. On `brock200_3` the linear phase then found
522 442 models while the cost moved only from 189 to 186. Instrumented, a model
of cost 192 was charged `lower + 14 = 187`.

- **Why:** OLL introduces totalizer levels lazily. "At least 3 violated" exists
  only once "at least 2" has been in a core, and its weight grows as the level
  below is split. So the live selectors charge a *lower bound* on a model's cost.
- **When the two agree:** only when every selector holds, which is all the core
  phase needs. Its answers were never affected.
- **The error:** the module doc of #179 called that form exact, and was wrong.
- **The exact objective:** each sum selector "at most `b`" of weight `w` is
  charged `w` at every output "at least `j`", `j > b`, of its totalizer. The
  totalizer is extended to its full size for this. A hardened level caps it.
- **Guard:** a debug assertion checks that every model the linear phase finds
  costs at most `lower + charged` and less than the bound.
- **New test:** `rc2_linear_search_charges_every_totalizer_level`, with "at
  least k of n" and large cores. It fails on the lazy objective and passes on
  the exact one. The random families did not catch the bug, because their cores
  are of 2–3 members.

**A refuted selector that receives weight.** A selector refuted by a
one-member core is asserted false. Weight later merged into it, by a split of
the level below, used to sit on a selector that is never assumed, so it was
neither paid nor charged. That weight is now paid into the lower bound at once
and passed one level up, as for a one-member core.

**Measurement tools.**
- `NIXIE_MAXSAT_MINIMIZE_BUDGET` sets the minimization probe's conflict budget.
- `bench/maxsat/score.py` scores the cost at the cap with the MaxSAT
  Evaluation's incomplete-track score: `(best + 1) / (cost + 1)` per instance,
  `best` being the cheapest cost any compared run found.
- `sweep.sh` gains the minimization-budget and linear-search arms.

## Results

**The cost at the cap** (full bench, 3 seeds):

| arm | optimal, mean (range) | score, mean (range) | cheaper / dearer than defaults | instructions vs defaults (median) |
|---|---:|---:|---:|---:|
| defaults | 99.3 (96–105) | 168.1 (165.5–172.1) | – | 1 |
| linear search after 10⁴ conflicts | 98.3 (94–105) | 173.8 (170.8–175.7) | 36.0 / 11.0 | 0.952 |
| linear search after 10⁵ conflicts | 98.3 (97–100) | 171.4 (170.8–171.8) | 27.7 / 6.3 | 0.977 |
| WCE (no linear search) | 102.0 (93–107) | 177.8 (175.3–179.0) | 45.3 / 13.3 | 0.998 |

The score columns are relative within each seed's four runs.

- **Linear search after 10⁴ conflicts:** it raises the score in every seed, by
  3.6–8.2. It finds a cheaper model than the defaults on 36 instances for every
  11 where it finds a dearer one. It proves one fewer instance on average, which
  is inside the run-to-run spread.
- **WCE**, which the first study left off for 2 fewer optimal in one run, scores
  higher than linear search in every seed. Every WCE seed beats every
  defaults seed. Its proved-optimal count is the highest of the four on average,
  but the range is 93–107.
- **On instructions** over the instances both prove, the three arms are at or
  below the defaults.

**Minimization probe budget** (`sweep.sh`, 10 seeds, 86 instances). The noise
floor this time is 0.863–0.985.

| budget (conflicts) | optimal, mean | geomean vs 1 000 (median, range) |
|---|---:|---:|
| 1 000 (default) | 85.1 | 1 |
| 100 | 84.5 | 1.013 (0.981–1.053) |
| 300 | 85.0 | 1.018 (0.983–1.092) |
| 3 000 | 84.9 | 1.020 (0.926–1.097) |

No budget is distinguishable from the default, which stays at 1 000. The
24 % instruction cost of minimization found in the first study is the cost of
running the probes at all, not of their budget.

**Soundness.**
- The brute-force differential runs all 256 switch combinations, with linear
  search from the first model and after 20 conflicts, and a clause limit that
  exercises the fallback.
- A dedicated test of 1 500 instances checks that linear search starts (over 300
  times), finds models, and proves every optimum.
- The level-charging test is described above.
- `nixie-z3-parity --maxsat 300`: 0 mismatches.

## Decisions and what is left

- **Defaults:** linear search stays off, because the measured gain is smaller
  than WCE's. WCE also stays off in this change, but the measurements now favour
  it: a higher score in every seed, neutral instructions, and mixed proved-optimal
  counts (−2 in the first study's single run, +2.7 here, −0.3 on the 10-seed
  sweep). Turning it on is a one-line change that wants a quieter machine to
  confirm the optimal count.
- **Not measured:** WCE and linear search together.
- **Seeds:** the full bench took about 25 minutes per arm and seed at this load,
  so it ran 3 seeds rather than 10.
- **Weighted instances with many distinct weights:** on some (`w_med`,
  `scp46_weighted`) the generalized totalizer passes its limit, so linear search
  never starts. Loandra's varying resolution, which rounds the weights to a
  coarser grid and refines it, is the known remedy.

## Follow-up: WCE on by default

WCE is now on by default (`Rc2Options::wce: true`); `NIXIE_MAXSAT_NO_WCE=1`
turns it off, and the sweep's `wce` arm became `no_wce`. The basis is the
measurements above: a higher cost-at-cap score in every seed at neutral
instructions. Its proved-optimal count was not re-confirmed on a quieter
machine; the next sweep's `no_wce` arm does that. Checks: the `nixie-opt` and
`nixie-cli` tests (350, every switch combination against brute force) and
`nixie-z3-parity --maxsat 300` with 0 mismatches.
