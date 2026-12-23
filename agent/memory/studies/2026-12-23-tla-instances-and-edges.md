# Study: a user's four reports on nixie-tla 0.4.5, and what stood behind them

**Date:** 2026-12-23
**Branch:** `fix/tla-mitos-0.4.5-report`
**Oracle:** TLC 2.19 on the same files, one worker

## 1. The verdict that depended on the threads

`CallerKeys` (mitos) was `Unknown` – "the lasso is not fair" – in 1 of 14 runs
at 20 threads on 0.4.2. 0.4.4 and 0.4.5 ran clean, 14 and 2 times; at that rate
14 clean runs come by luck one time in three.

Two threads look a state up, both miss, both offer it. The second offer took
the first's place, so a third thread that stepped to the state twice from one
of its own, before and after, recorded two edges for one. The fairness facts
are laid out by the recorded edges. `80bdc1d7` (0.4.4) repaired it twice, and
the repairs cancel: the merge dropped the repeat from the list and not from the
facts, and `graph_facts` looked for it in the list. Every fact past the repeat
was its neighbour's.

Measured with `NIXIE_TLA_DEBUG_FACTS=1`, which recomputes the facts: 0.4.5
differed in 1 of 20 runs of one stress model and 1 of 12 of another. A shifted
fact can hide a fair cycle as well as invent one; no wrong proof was seen.

Now the first offer stands, the merge keeps the record as it is, and
`graph_facts` asserts that the two have one length. The test drives three
threads by hand in the order that lost.

## 2. An instance forgotten (R14, R15)

Found from a refusal: `Init` of an unnamed `INSTANCE` in a module reached by
`EXTENDS` had "no kernel form". `visible_definition` returned a member's body
and the module it is written in, and not the instance it is visible by. Every
reader of the body was therefore wrong wherever the instance substitutes:

- `INSTANCE Base WITH N <- 3` beside `N == 1`, `SPECIFICATION Spec`: `x <= 1`
  proved, by both engines. TLC: violated.
- the same with `x <- y`: `Unknown`, `x` not ground.
- `F => WF_x(Next)` through `INSTANCE Guard WITH F <- ~F`, named or not: the
  root's `F` settled the guard, and `<>(x = 2)` was proved. TLC: violated.

The path of named instances a formula is read through was there already; an
unnamed instance is now a step of it, and a guard's constants are followed back
along it.

## 3. Names, values, coverage

TLC names the steps of a replaced definition after the replacement, those of a
specification that comes by any instance `UnnamedAction`, and writes a model
value bare. `--coverage` counts by those names; the counts agree with
`-coverage 1` on `tests/threads.rs`'s `COVER`.
