# The root of `vlsat3_c87` was a scan per `distinct`: Hall's condition read the atom table 192,000 times

Measured 2026-12-20 and -21. The candidate was begun on `main` at
`bf97a0ed` and landed on `189a6e38`: `main` moved seven times under it,
once changing the profile and twice more the release code (§5 says where).
Every
number and gate below is on the landed tree and `main` as it landed; the
candidate is this tree. It closes the first half of #264 – 4.39 trillion instructions before the tenth
conflict on `QF_IDL/vlsat3_c87` – and leaves its second (a budget of one
conflict that does not end) open. The landing bar is [`spec/system/verification.md`](../../../spec/system/verification.md)
§1.4 and [`spec/system/measurement.md`](../../../spec/system/measurement.md)
§2: the preprocessing is a solving path.

**What landed.** One function's caller. Hall's condition for an integer
`distinct` over bounded arguments (`nixie-solver/src/solver/distinct_hall.rs`,
issue #218) read the goal's whole comparison-atom table once per `distinct`;
it now reads it once per check. The same bounds, in the same order, so the
same tightest atom and the same clauses. **Nothing moves** – the verdict and
every counter identical to `main` on 913 cells of five logics under a
budget, on the project's probe corpus (28 cells), on the CNF gate corpus
(12 cells) and on the whole of `vlsat3_c87` itself – and the cost goes (pinned retired instructions, one decision, the root
phase unless said):

| | `main` → this tree |
|---|---|
| `QF_IDL/vlsat3_c87` (192,370 `distinct`s) | 4,388,767,101,325 → 19,027,209,843: **a 230th** |
| `vlsat3_c87`, whole | 4,653,426,232,314 (852 s) → **`unsat` in 283,688,991,712, about two minutes pinned**: a sixteenth; the same 54,908 conflicts and 259,168 decisions; z3 4.16.0 agrees and takes 595 s |
| `QF_IDL/vlsat3_c94` (134,940 `distinct`s) | 6,657,576,123,340 → 33,187,400,304: a 200th |
| `QF_UFIDL/vlsat3_l84` (69,885) | 1,490,288,951,939 → 19,760,998,699: a 75th |
| `QF_UFIDL/vlsat3_l36` (32,060) | 897,798,434,566 → 15,666,699,637: a 57th |
| the probe corpus's two `vlsat3` cells, `vlsat3_f30`, `vlsat3_c60` | 0.950, 0.939 |

The box ran at a load of 10 to 160 on 20 cores; every number is a retired
instruction count pinned to one P-core, a callgrind count, or a counter. No
wall is evidence.

## 1. What the prefix said

The issue had it as "a whole-root walk per decision": 4.39 T over 4,134
decisions, a billion a decision. The first measurement of the day corrects
that. With `--decision-limit 1` the goal costs **4,388,531,068,403
instructions for `conflicts=0 decisions=1 propagations=384743`**: the whole
sum is the root, before the first decision, across 384,743 root-level
propagations – 11.4 million a propagation.

A conflict budget cannot bound that, and a truncated goal is not a prefix of
it: the first 2,000 assertions alone are a different instance, satisfiable
in 1.6 T instructions of search. What does isolate it is the root of the
truncated goals, `--decision-limit 1` on the first N assertions (measured
on `bf97a0ed`'s profile, before `main` gained overflow checks; the
landing-profile roots of the whole goals are in the table above):

| N | 500 | 2,000 | 8,000 | 32,000 | 192,992 |
|---|---:|---:|---:|---:|---:|
| root, `main` | 389 M | 2,960 M | 18,624 M | 159,659 M | 4,388,531 M |
| root, this tree | 390 M | 613 M | 1,162 M | 3,273 M | 18,791 M |

Near-quadratic in N before, roughly linear after. A callgrind profile of the
2,000-assertion root (2.98 G) names it in one function: the first fourteen
lines of its flat profile are 76 % of the run, and every one of them is code
inlined into `Solver::check_core_solving` from `distinct_hall.rs`,
`num-bigint` and hashbrown.

## 2. The code

The goal is an enumeration problem declared QF_IDL: 622 variables over tiny
domains, 192,992 top-level assertions, 192,370 of them `(distinct u_i u_j)`.
Each numeric `distinct` registers its arguments; before the search
`add_distinct_hall_lemmas` looks, for each, for the bounds the goal states on
its arguments:

```rust
for (result, args) in specs {                       // every distinct
    let Some(intervals) = self.confined_intervals(&args, manager) …
…
for (&var, constraint) in &self.atoms.var_to_constraint {   // the whole table
    let (term, c, term_is_lhs) = match (numeral(lhs), numeral(rhs)) { … };  // two BigInt clones
    if !wanted.contains(&term) { continue; }                 // then discarded
```

`distinct`s times atoms: 192,370 walks of a table of about that many
entries, at about a hundred instructions a visit (two term lookups and two
`BigInt` clones before the discard). Of the
module's own lines in that profile: the loop head and its match 32 %, the
numeral lookups and clones 32 %, inlined code at unidentified lines 34 %,
and the bounds actually collected 2 %.

**The change.** `confined_ends` walks the table once, keeping the bounds on
the arguments of every numeric `distinct` together; `confined_intervals`
takes each `distinct`'s arguments from that. The same value:

1. Per argument, the bound lists come out in the table's own order, as
   before – the pushes happen on the same walk – so `max_by_key` and
   `min_by_key` break ties on the same atoms, and the clauses name the same
   bounds. (The existing test that names them in an unsat core is
   untouched and green.)
2. A numeral is now read only for an atom on an argument: which side is the
   numeral is tested without cloning (`is_numeral`), the clone comes after
   the `wanted` test. Same `(term, c, term_is_lhs)` for every atom.
3. The ends stay `BigInt`: exact at any size, as the module says.

## 3. Identity, and the gates

**Two binaries under a budget** (`ident2.py`, 500 conflicts, a 60 s cap a
run; a capped run is `wall` and never counts), on the landed tree and, with
the same result, on each earlier base:

| logic | cells | identical | different | wall |
|---|---:|---:|---:|---:|
| QF_UFLIA | 250 | 250 | **0** | 0 |
| QF_AUFLIA | 250 | 250 | **0** | 0 |
| QF_LIA | 150 | 145 | **0** | 5 |
| QF_UFIDL | 150 | 149 | **0** | 1 |
| QF_IDL | 150 | 136 | **0** | 14 |

930 identical, 0 different, 20 set aside (by a 300 s cap, the box being
busy; the earlier bases' sweeps, at 60 s, set aside 20 to 39 and differed
on none either).

**The cell itself.** `main`'s binary on the whole of `vlsat3_c87`,
4,653,426,232,314 instructions in 852 s: `unsat`, conflicts 54,908,
decisions 259,168, propagations 33,034,260, theory propagations 7,029,481 –
every counter the candidate's. The root of
the first 500, 2,000 and 8,000 assertions: identical lines; the first 500,
solved whole: identical (35 conflicts, 1,975 decisions).

**The gates**, on this tree:

| gate | result |
|---|---|
| `just verify` | green on the landed tree, the ledger and recursion gates included (after two of mine on the way: a doc comment on a macro, and the test-only counter wanting its `// stateless:` reason for `state-gate`) |
| `just test` | on the landed tree, **10,810 run, 10,810 passed (6 slow), 21 skipped**, with `NEXTEST_TEST_THREADS=10`, at a load of 25 falling to 12. At nextest's default twenty threads this tree lost `pete_5s_family_instance_is_unsat` at the 180 s cap even at a load of 10: alone it takes 127.6 s on this base, against 79.5 s before `main`'s dependency bump, whose own record has four tests past the cap in a full run; and once `nixie-spacer`'s `houdini_init_seeding_proves_jointly_inductive_system_safe` failed in 5 s in the full run and passes alone in 0.07 s. On the earlier bases, at loads of 36–47, the default run was green whole; runs at 50–60 lost one wall-bounded test each |
| `just test-doc` | green |
| `run_gate.sh`, the pinned baseline `750bab4b` | PASS; conflicts 0.729, decisions 0.825, n = 9 (no gate cell reaches the pass) |
| `run_gate.sh`, `main` | PASS; 1.000 / 1.000 on every cell |
| `smt_probe_ab.sh`, 28 cells | verdicts and counters identical; instructions geomean 0.9960 (`vlsat3_f30` 0.950, `vlsat3_c60` 0.939, the rest 0.9993 – 1.0027) |
| `paired_instructions.sh`, 12 CNF cells, `GATE_CAP=2400` | every conflict pair identical; 1.0000 |
| `bench_diff.py`, the 270-cell sample, z3 4.16.0, model validation | `main`: 191 solved, 191 agree, **0 disagreements**, 96 of 96 models valid. This tree: the same four numbers. Two verdicts differ, one each way, both cells sitting at the harness's 10 s cap (`QF_UFLIA/hash_sat_08_03`, `xs_30_50`); pinned and serial, both binaries answer `sat` on each with the same counters, in 10.1 – 10.7 s. (On the base before the dependency bump, a run under a load of 51 – 67 had lost eight cap-boundary cells in one arm: all identical in verdict and counters when pinned, one of them `bench_66`, QF_BV, which this change cannot reach.) |

The two fixes after the first gates were a doc comment made a comment and
a `// stateless:` line; the release build's `.text` is byte-identical
(sha256) before and after them. Of `main`'s seven moves, three changed the release code or its
profile – `0ddb853c` (overflow checks), `6cc44567` (the debug-only
ledger), `96c78034` (the version bump that moved 56 crates in the lock) –
and the solving-path gates and the measurements were redone after each;
four (`23a91fac`, `6818f928`, `531a1b76`, `189a6e38`) did not, and there
the landed tree's release build had the gated binary's `.text` (the last
one: sha256 `a79cc60a4069dc1c`). Every number and gate in §3 is on the
landed builds.

## 4. What this does not do

1. **It does not make the family easy.** `vlsat3_c94`, `c60` and the `l*`
   cells are still `unknown` under a 170 s cap: their searches are long
   (z3 needs ten minutes for `c87`). What is gone is a tax that none of them
   could pay before the search began.
2. **A budget of one conflict still does not end on `c87`.** With the root
   now six seconds, `--conflict-limit 1` ran 600 s with no verdict. That is
   the issue's second finding and its own question; the candidate is still
   the site that swallows a theory conflict once the round's ceiling is
   reached (`theory_manager.rs`, `resource_exhausted`), with the flag not
   honoured promptly on this search.
3. **The root is still heavy where it is big**: about 100 K instructions an
   assertion on `c87`, five times an ordinary root propagation elsewhere.
   The profile of the 32,000-assertion root after the change is flat –
   unnamed static helpers at 8 % and under, `memcpy` 4 %, interning – no
   second scan. A synthetic goal of 20,000 `distinct`s among 200,000 bound
   atoms takes 8 s on this tree where `main` did not finish in 60.
4. The `distinct`-heavy logics elsewhere are untouched by construction: the
   clauses are the same.

## 5. Method notes

* **`--decision-limit 1` isolates a root.** A conflict budget cannot bound a
  cost that is paid before the first conflict.
* **A truncated goal is a different instance.** Its *root* is a faithful
  prefix of the original's; its search is not. Profile the root.
* **A wall-time regression test cannot be both cheap and honest here.** On
  `main` the cost is `distinct`s × atoms; on this tree roughly their sum
  times a constant that is still large. A goal that times out there costs
  seconds here. The guard is a count instead: a test-only counter of
  atom-table visits, and a test that runs one bounded goal with ten
  `distinct`s and with two hundred. One walk serves both; a walk per
  `distinct` read twenty times as many (12,300 against 360,000, seen by
  putting the old call back).
* **A file restored by rename is older than the build that replaced it.**
  After the scratch that proved the test fails, cargo ran the stale binary
  and the test "still failed". `touch` the file.
* **Read a callgrind total against the native count**, as the previous study
  says; and check the path: one pass of this day measured a binary that was
  not there and read every cell as "capped".
* **`perf stat -x,` puts the count FIRST**; the fourth field is the elapsed
  time in nanoseconds. An hour of this day's "measured" roots were seconds,
  read from the fourth field, and looked three to seven times too small
  beside estimates that were right.
* **An `&` at the end of an `&&` chain backgrounds the whole chain**, so
  the assignments in it never reach the shell: two launch lines of this day
  built their paths from empty variables, and measured nothing.
* **`main` changed under the measurements, seven times.** `0ddb853c` made
  `release` check integer overflow (a binary from before and one from after
  are not comparable in instructions); `6cc44567` and `96c78034` changed
  the release code. Rebase first, then measure, and once more after each
  move: every count below the first page's fold is on `bf97a0ed`'s profile
  (§1's truncated roots, the synthetic goals), and everything else on the
  landed tree and `main` as it landed.
* **A full disk is a failing gate.** The box's disk went from 6 GB free to
  none while the gates ran: `verify` failed in the recursion audit's MIR
  emit, `just test` died "writing to output". My target directory was 44 GB,
  26 of them an incremental cache that the test build regrows; it is deleted
  and the gates are built with `CARGO_INCREMENTAL=0`.

## 6. Artifacts (dev box, gitignored, `outputs/s264/`)

* `c87_first{500,2000,8000,32000,10000,40000}.smt2` – the truncated goals;
  `c87_first{500,2000}_d1.cgout` (before), `c87_first32000_d1_after.cgout`.
* `hall_*.smt2` – the synthetic goals.
* `*_main0ddb_root.perf`, `vlsat3_c87_main0ddb_whole.perf` – `main` at
  `0ddb853c` on the family's roots and on the whole goal (landing profile);
  `c87_old.*`, `*_old_root.*` – `main` at `bf97a0ed` on the same.
* `ident/`, `ident0ddb/` – the identity sweep on both profiles (`ident2.py`,
  as the previous handoff).
* `gates_*.log`, `diff/` – §3.
* `../bin/nixie-hall-v041` (the candidate), `nixie-main-v041` (`main` at
  `96c78034`, the landed builds); `nixie-hall-{0ddb,6cc4,final}` and
  `nixie-main-{0ddb,6cc4,final}`, the same on the earlier bases;
  `nixie-hall`, and `../bin/nixie-dacc`, on `bf97a0ed`'s profile.
* `gates_v041_*.log`, `diffv041/`, `identv041/` – §3 on the landed builds;
  the earlier bases' beside them.
