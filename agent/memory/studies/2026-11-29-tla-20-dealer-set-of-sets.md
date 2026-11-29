# Issue #20 – `dealer` stated: a set chosen from a set of sets, and `Init` read in every round

Study – 2026-11-29, on `main` @ `3b9505b7`, release binaries, the 907-module
corpus (`tlaplus-examples` + `apalache`, depth 4, 20 000 conflicts).

## Where #20 stood

The `--paranoid` sweep's three unstatable universes were two; the third
was `CigaretteSmokers.tla`'s `dealer`, recorded as "a model value in an
annotated domain" whose candidate would have to be rebuilt at the element
sort. That diagnosis was wrong, and the debug line that suggested it said
so once the sorts were rendered by name:

```text
[frame] `dealer` at step 0: the candidate SetEnum([Str("ModelValue_matches"),
        Str("ModelValue_paper")]) encodes at sort Set(Str), not the element
        sort Str; the obligation cannot be stated
```

`dealer` is a set of ingredients (`Set(Str)`, its elements the model
values), and the candidate offered for its **member** universe was
`{matches, paper}` – a *set of* ingredients, one of `Offers`'s members.
The frame analysis took the members of `Offers` for the members of
`dealer`.

## The defect, and its direction

`collect_assignments` read `v' \in S` through `offer(v, S)`, whose
extractor is `elements`: the members of `S`. That is right for a variable
whose *value* is one of `S`'s members only when the variable is not
itself set-valued. For a set-valued `v`, `v \in S` says `v` is one member
of `S`, every member of `S` is a set, and the members `v` may have are the
members of `S`'s members. The universe built the other way holds sets at
the element sort of ingredients: no containment obligation can be stated
with it (the probe refused, as it should), and a quantifier over `v` would
have instantiated over sets – `x \in dealer` with `x = {matches, paper}`.
No corpus verdict rested on it: the module has no quantifier over `dealer`,
and the probe was the only thing that read the universe.

The same reading, done properly, found a second and older gap in the
analysis: `Init` was walked **once**, as a seed, against the empty state.
`Init == t = {4, 5} /\ s = t \cup {1}` gave `s` the universe `{1}` – the
members `t`'s own assignment names in the same formula were never read –
which is the unsound direction for a `\A x \in s` at step 0. The probe
would have caught it (`s@0 \subseteq {1}` is falsified), and no corpus
module in the sweep was falsified by it; the shape simply was not in the
26 undecided and 1 falsified cells. It is now: `Init` is walked in every
round of the fixpoint, with the transition.

## What was built

* [`frames::members_of_sets`]: the members of `S` in `v \in S` for a
  set-valued `v`, each a set term – a literal's elements, a union's, a
  filter's base, a conditional's branches, a set-valued variable's
  universe, a function's keys, a map's image, the members of the members
  of `UNION S` – or, for `v \in SUBSET T`, the **cover** `T` (every member
  is a subset of it). The universe takes every member of each of those
  sets and of each cover. A member nobody can read as a set (an unpinned
  `CONSTANT` among the choices) poisons the variable, as an unreadable
  assignment always did.
* `analyze` iterates `Init` and the transition together, one round count
  with one round more than before (the seed round became the first round).
* `NIXIE_TLA_DEBUG_DROPS=1` names the sorts it refuses between
  (`Set(Str)` against `Str`), not their ids.

`CigaretteSmokers.tla --paranoid --length=1` now states `dealer`'s
obligation and discharges it at both steps; the module then ends where it
ended without the probe – `Unknown` on the 0-step successor query at the
budget, solver capacity.

## Tests

`nixie-tla-check::frames`: the universe of a set chosen from a set of
sets is its members' members; through unions, variables and filters; from
an unreadable member it is unframed; `UNION` reads one nesting further;
a violating member of such a set is found at step 0 (through the checker);
the probe states and discharges such a frame. `Init` reading another
variable: the universe carries the other's members, and the probe
discharges what the seeded universe had falsified.

## The corpus

Per-file A/B of the two binaries (`precompile/3b9505b7/bmccheck`, the
commit before the fix, against this commit's), depth 4, 20 000 conflicts,
907 modules, `.cfg` read by convention:

| class | before | after |
|---|---:|---:|
| no violation within the bound | 86 | 86 |
| violation | 21 | 21 |
| deadlock | 7 | 7 |
| solver undecided | 50 | 50 |
| blocked | 266 | 266 |
| skipped (no roles, or nothing to check) | 465 | 465 |
| timeout | 0 | 0 |

**Identical file for file – zero verdict changes.** The two shapes the fix
reads (a set chosen from a set of sets, an `Init` assignment read through
another variable) change no verdict on this corpus: the modules that have
them either have no quantifier over the variable or end at the budget
either way.

With the probe on (`NIXIE_BMC_PARANOID=1`): `CigaretteSmokers.tla` goes
from **blocked** ("frame for `dealer` at step 0 may miss members
(containment could not be stated)") to **undecided** – the obligation
stated and discharged at every step, the module ending where it does
without the probe; `Bug1682.tla` undecided in both arms. The three
universes that could not be stated are zero.

The three chunks of the corpus that hold its heaviest modules were run
with a per-file wall-clock limit of 120 s in both arms (no module reached
it); the other nine ran to completion per chunk.

[`frames::members_of_sets`]: ../../nixie-tla-check/src/frames.rs
