# The conflict core of a sign split

> **Study** – dated 2026-12-13; the fix for the false `unsat` of
> `2026-12-13-false-unsat-lia-divmod.md`, measured paired at 30 s against
> `main` at `0df24a40`.  Landed: the fix, two unit-level regressions, and
> the instance's test – ignored when it was recorded – active.

## Question

The arithmetic solver reports a conflict whose antecedents are satisfiable.
Which code exports it, what is the smallest change that makes it impossible,
and what does that cost?

## Finding: the core of a split was its last branch's

A tag at every `Unsat` exit, run on the reduced instance: every conflict of
the run comes from the free-variable sign split
(`close_free_vars_then_bnb` – four free variables, then one), and the
children return cores of one, three, four and six atoms.  The exit "both
branches refuted" exports six – the six of the invalid conflict.

`lia_cuts_then_bnb` cleared the collected conflict atoms on entry, and a
split runs it once per branch.  So when both branches were refuted, the
core exported at the end held only the *second* branch's atoms.  That is a
refutation only when the first branch's atoms happen to be unnecessary; a
sign split exists precisely because they are not – the two branches are
refuted by different facts.  The clause CDCL learns from such a core is
implied by nothing, and it refutes satisfiable assignments later.

Two more things about it, both measured:

- **History decides whether it shows.**  In one-shot solves nothing
  reproduces: the instance's atoms over 16 000 random subsets (15 887
  refuted checks, every core valid), the six-literal conflict on its own, a
  hand-built three-atom split, the full instance asserted at once.  It
  takes a search that has already run under other partial assignments –
  a satisfied check still moves the LP basis, and which path the next check
  takes into the split depends on it.  In the reduced stream below the
  broken core is the *second* check after the final pop; the first is sound.
- **A second hole, by analysis.**  The "genuinely dead leaf" arm of
  `bnb_search` (`bnb_search`, the re-solve of an integral leaf) discarded
  the infeasibility's reasons, where every other conflict site records
  them.  No instance found it; the argument is the same.

## Fix

Three sites in `nixie-theories/src/arithmetic/solver/lia.rs`:

1. `lia_branch_and_bound` clears the collection once per theory check.
2. `lia_cuts_then_bnb` no longer clears it – it runs once per branch.
3. The dead-leaf arm records its reasons.

The core is now the union of every conflict of the search.  Why that is a
refutation: an integer solution satisfies every atom in the union; at each
split it lies in one branch, and it satisfies that branch's atoms and
branch bound; every cut on its path is valid for it (root cuts for the
whole search, split-scope cuts under their branch bound, which it
satisfies); so that branch's leaf conflict excludes it.  A branch that
returns `Unknown` still downgrades the verdict, so a core is exported only
for a fully explored tree.

## Tests

- `nixie-theories`, `fuzz_incremental.rs`:
  `arith_unsat_core_replays_as_unsat_fuzz` – the property the verdict
  differential cannot see (an incremental solver and its replay go wrong
  together): a random stream of assertions, pushes and pops, a check after
  every step, and every exported core replayed in a fresh solver with only
  its own atoms.  30 seeds × 600 steps, 2.9 s.  On the unfixed search it
  fails at seed 302, step 40.
  `unsat_core_of_a_sign_split_covers_both_branches` – that stream reduced
  to 23 operations.
- `nixie-solver`: `false_unsat_lia_divmod` (the fourteen-assertion
  instance), active.  Both it and the 23-step stream fail on the unfixed
  search.
- `audit_solver_p3c::lia_depth2_disjunction_is_sat`, ignored since its
  audit as a spurious UNSAT, is active again – but not as this fix's doing:
  it passes on `main` in both profiles with and without the change.  What
  closed it between the audit and now is not established; a second
  instance of the same class, not a second instance of this bug.
- The unit suites of `nixie-theories`, `-solver`, `-sat`, `-spacer`,
  `-cli`: 5 938 passed.

## Measurement

Paired against `main`, base then fixed, track by track.  The host was the
quietest of the campaign when the base sides ran (load 5–17) and jumped to
45–51 when the fixed sides did (other sessions).

| track | base | fixed | paired |
|---|---|---|---|
| `LRA-Lin` | 61 | 61 | 0 / 0 |
| `LIA-Lin` | 1 122 | 1 115 | +2 / −9 |
| `LIA` | 1 117 | 1 111 | +0 / −6 |

0 wrong answers on both sides, no `sat`/`unsat` disagreement.  Every one of
the 15 losses was a task the base solved at 14–29 s, and the median time
ratio on both-solved tasks moved from 1.30 to 0.95 between tracks: host
noise.  So the 16 flipped tasks were run again interleaved, each base and
fixed back to back, three rounds (load 40–45):

- **12 losses do not reproduce** – `DRAGON_*`, `metros_2/3`, `IF_fg_*`,
  `strncmp`, `13_unverif`, `fibo`: the two sides within a second or two in
  every round, both pushed over the limit by the host now and then.
- **3 are real, in all three rounds**: `aeval-unsafe/s_split_21` (`unsat`
  15–18 s → the limit), `extra-small-lia/s_multipl_17` (`sat` 19–29 s →
  `unknown` at 17–27 s), `lustre/metros_4_e2_968_e1_956` (`unsat` 17–20 s →
  the limit).
- **2 gains are real**: `multi-phase/s_split_18` (`unknown` in 1.9 s →
  `sat` in 10 s, its expected verdict) and `ctigar/svd4.c` (`timeout` →
  `sat`).  `fib_bench_safe_v1` no longer leaves in 0.8 s and does not
  finish either.

Net **−1 task at 30 s** for a sound solver.  The valid core has more atoms
than the invalid one it replaces, so its clause is weaker; that is the
mechanism behind the three losses, and the reason the next two leads are
about precision rather than soundness.

`bench/chc/nixie.tsv` now records the fixed binary: 2 287 / 2 970
(`LIA-Lin` 1 115, `LIA` 1 111, `LRA-Lin` 61).  The total is not comparable
with the 2 250 recorded before (a host at load 5–17 against 30–60); the
paired rows above are the measurement.

## Next steps

1. **A smaller core, soundly.**  The union is a refutation and rarely a
   minimal one.  Two designs: (a) at the exit of a refuted split, replay
   each branch's core alone in a scratch solver and export it if it is a
   refutation by itself – the old behaviour wherever the old behaviour was
   right (measured the next day: rarely right, and little to gain –
   `2026-12-14-split-core-measurement.md`); (b) hand the split to CDCL: record a `LiaBranchRequest` for the
   free variable (`(>= u 0) ∨ (< u 0)`), so later checks see a decided atom,
   no free variable and no internal split, and each branch's conflict is a
   clause of its own size.  (b) is Z3's shape and the one the
   branch-and-bound request already uses; it changes the search and needs
   its own paired run.  Tried the next day and reverted – it dead-ends on basic free
   variables: `2026-12-14-sign-split-handoff.md`.
2. Core validity as a standing oracle: `arith_unsat_core_replays_as_unsat_
   fuzz` is cheap enough to widen (seeds, steps, term pool).
