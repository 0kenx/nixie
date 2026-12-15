# One selector per distinct soft clause

> **Study** – dated 2026-12-15; issue #217, the first of the tracking
> issue's small input transformations.  The mechanism, its cost where
> nothing repeats, how often repeats occur, and the one capped instance on
> which the grouped search lands on a dearer model.  `main` at `ea6c20fb`
> is the base.

## Question

512 copies of each of four binary soft clauses cost the RC2 engine 3,073
SAT calls over 512 cores; the same objective written as four clauses of
weight 512 takes 7 over 1.  Is the merge worth the engine's doing, what does
it cost an instance with no repeated clause, and how common are repeats?

## The mechanism

Two soft clauses that reduce to the same clause – sorted, without repeated
literals, without a literal beside its negation – are violated by exactly the
same models, so together they cost the sum of their weights and are one soft
clause of that weight.  `OllEngine::encode` now keys each soft clause by its
reduced form and folds the weights of the copies onto the first occurrence;
the group is installed with the first occurrence's literals *as written*.
Models are still priced over the clauses as given.  A tautology costs
nothing, an empty clause its weight, as before; a sum that would overflow
`u128` cannot (the caller hands back an instance whose total does not fit)
and would in any case stand as a clause of its own.

The switch is `Rc2Options::group_softs`, `NIXIE_MAXSAT_NO_GROUPS` on the
command line, and an arm of `bench/maxsat/sweep.sh` (`no_groups`), like
every other RC2 refinement.

## A first version, replaced before it landed

It installed each group with its literals *sorted*.  That rewrites the
selector clause of every non-unit soft clause in every instance, so no
search was unchanged: the paired benchmark read a geomean of 0.98 with one
instance gained and three lost at the cap, on a sample with 435 repeats in
2.4 M clauses – trajectory noise the grouping could not explain.  Keying on
the reduced clause and installing the first occurrence as written makes the
change inert wherever nothing repeats.  Verified: 59 instances of the sweep
set without a repeated clause, the whole `c maxsat …` counter line and the
verdict bit-identical between the arms; and the eight instances of the
benchmark that both arms prove `optimal`, conflicts and cores identical when
run alone.

## The reproducer

| input | verdict | SAT calls | cores | selectors | instructions (user, one P-core) |
|---|---|---:|---:|---:|---:|
| 512 copies × 4 clauses, base | `optimal 512` | 3,073 | 512 | 2,048 | 5,870,016,317 |
| the same, grouped | `optimal 512` | 7 | 1 | 4 | 9,137,672 |
| four clauses of weight 512, base | `optimal 512` | 7 | 1 | 4 | 3,980,649 |
| the same, grouped | `optimal 512` | 7 | 1 | 4 | 3,984,132 |

643× fewer instructions on the input as written; the canonicalization of
four clauses is the 0.1 % on the last line.

## How common repeats are

Over the 189 instances of `bench/maxsat` (`bench/maxsat/duplicates.py`, a
canonical form per soft clause): 2,373,016 soft clauses, 435 repeats
(0.02 %), in five instances – `ac97_ctrl-debug` 384, `mem_ctrl-debug` 24, `dividers10` 24,
`random-net-40-5_network-8` 2, `kbtree9_7_3_5_40_4` 1.

## Cost where nothing repeats

Both arms pinned to one P-core, interleaved, 120 s cap, eight instances of
the sweep set without a repeat: instruction geomean **1.0056** (1.0002 to
1.0222; the maximum on `synthetic-10`, 14,623 clauses, where a fixed cost is
the largest share).  On the two repeat instances that prove optimal: 1.0084
(`ac97_ctrl-debug`, 168k clauses) and 1.0025 (`mem_ctrl-debug`, 505k).

The standing `run.sh` does not pin, and on this hybrid host at load 50–90
its instruction column is not usable: with identical search counters the
per-instance ratios cluster at 0.51 and at 1.8–2.8, a process counted on an
E-core against one counted on a P-core.  Its verdicts and costs are sound;
its instructions should be read pinned (`taskset -c 0-7`, as its README now
says).

## The sample

`bench/maxsat/run.sh`, 189 instances, 60 s, both nixie arms back to back,
z3's lines from the same day for the oracle:

| arm | optimal | sat | unknown | cost disagreements with z3 |
|---|---:|---:|---:|---:|
| base | 114 | 70 | 5 | 2 |
| grouped | 114 | 70 | 5 | 2 |

The two disagreements are the `simNo_*` pair the bench README records as
z3's own reader error (13-digit weights), identical on both arms.  No
verdict and no proven optimum moved.  Run alone, the nine instances whose
capped answer differed are all wall-clock cutoffs except `dividers10`:
the three both arms prove agree to the conflict, and the rest stop at
different points of one search.

## The capped instance

`dividers10` (24 repeats among 162k clauses) is the one instance where the
grouped search lands elsewhere and the cap hides where.  Pinned and
sequential it is deterministic: three of three `sat 45` on the base, `sat 63`
grouped.  Under `NIXIE_SAT_SEED`, 60 s, the seeds that gave both arms an
answer:

| seed | base | grouped |
|---:|---:|---:|
| 1 | 265 | 271 |
| 2 | 255 | 268 |
| 3 | 59 | 67 |
| 4 | 51 | 60 |
| 5 | 59 | 39 |
| 6 | 280 | 285 |

Dearer in five pairs, cheaper in one; medians 157 and 167.5.  Six pairs do
not separate a systematic shift from the chaos of a capped instance (five of
six one-sided is p ≈ 0.11), and the host (load 90 by then) returned nothing
for 24 further seeds.  The other four repeat instances are identical per
seed, or within the per-seed swing of the base (`random-net-40-5`: 36 135 to
36 706 on both arms).  Neither arm proves `dividers10` in 60 s and neither
does z3.

## Verdict

Landed on by default (`spec/system/measurement.md` §6.8: sound by
construction, the solved count not worse, zero verdict change).  The target
case is 643× cheaper; an instance without a repeat pays under a per cent and
searches identically; one capped instance reaches a dearer model in most of
six seeds, which is recorded here and is one line to revert should a quiet
host with more seeds show it systematic.  The re-measurement that would
settle it: `dividers10` under 30 seeds on a quiet host, pinned, both arms –
or a conflict budget in place of the wall-clock cap, which the engine does
not expose today.

## Tests

Six in `nixie-opt/src/maxsat/oll/tests.rs`.  The 512-copy case: `optimal
512`, four selectors, one core and at most ten SAT calls in the core-only
mode, the same optimum with linear search from the first model (fails
without the change: the unmerged engine takes 35 s).  A soft clause a hard
clause satisfies, twice over, costs nothing and takes one selector (fails
without the change: three).  A tautology costs nothing and an empty clause
its weight.  Two copies of weight 2¹²⁷ − 1 fold exactly; three do not fit
and the caller routes the instance away without a panic.  300 random
instances whose 25 soft clauses repeat, shuffle their literals, repeat a
literal inside, turn tautological or empty now and then, against brute
force under all 256 switch combinations; and the same ungrouped.

## Reproduction

```sh
python3 - > dup512.wcnf <<'EOF'
n = 512
print("p wcnf", 2, 4*n, 4*n+1)
for _ in range(n):
    for x,y in [(1,2),(-1,2),(1,-2),(-1,-2)]:
        print(1,x,y,0)
EOF
NIXIE_MAXSAT_STATS=1 nixie --maxsat dup512.wcnf
NIXIE_MAXSAT_NO_GROUPS=1 NIXIE_MAXSAT_STATS=1 nixie --maxsat dup512.wcnf
python3 -I bench/maxsat/fetch.py
python3 -I bench/maxsat/duplicates.py
bench/maxsat/run.sh <grouped> <base> > r.tsv; python3 -I bench/maxsat/summarize.py r.tsv
SEEDS="1 2 3" ARMS="default no_groups" bench/maxsat/sweep.sh target/release/nixie sweep-out
```
