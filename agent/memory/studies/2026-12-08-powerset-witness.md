# A positive `\E b \in SUBSET S` as one witness – where it pays, where the enumeration is the stronger form, and what the skolem pass got wrong on the way

Study – 2026-12-08, issue #185, on `main` @ `7db3a87e` (the measurements)
and @ `a5e61375` (the parity comparison), release binaries, a 20-core host
at load 35–55 from other work. Timings are wall clock under that load and
are good to a factor, not to a digit.

## The question

`PowBatch` – `\E b \in SUBSET p : Take(b)` over a seven-member set variable
– was `Unknown` at step 1 (the set-axiom budget fired: 400 set terms,
186,099 axioms; 1 GB), and before that budget 49 s and 2 GB for one step.
TLC exhausts the model in 1.4 s. The issue's direction: skolemize the
binder as Apalache does. Its first experiment (allow `Powerset` in the
pass's skolemizable domains, so the binder becomes a name `b` with `b \in
SUBSET p`) was fast and left the frames and the candidate lists with no
reading of `b`.

## The witness that needs no reading

`{b : b \subseteq S} = {S \cap f : f any set}`. So `\E b \in SUBSET S :
P(b)`, where the solver is asked to satisfy it, is `P(S \cap f)` for a
fresh `f` – a subset **by construction**. There is no membership conjunct,
and nothing new to teach: the frame analysis reads an intersection through
its left side (`done' = done \cup (p \cap f)` contributes `p`'s universe),
and so do the encoder's candidate lists (`p@k`'s frame members, each
guarded by membership in `f@k`). It also stays right at a step where the
quantifier's branch is not the one taken, which a constrained name does
not: `b@j` with its `b@j \subseteq p@j` unasserted is an arbitrary set, and
a candidate list borrowed from `p@j` would be incomplete for it.

| `PowBatch`, `--inv=InvNum` | `main` @ `7db3a87e` | with the witness |
|---|---|---|
| `--length=1` | `Unknown`, 5 s, 1 GB | `NoError`, 0.02–0.1 s, 17 MB |
| `--length=9` (TLC's diameter) | – | `NoError`, 4–6 s, 230 MB |
| `--length=9 --paranoid` | – | `NoError`, 5–6 s, 269 MB |

Violated controls beside it, each replayed: `3 \notin done` at step 2,
"1 and 2 done with nothing pending" at step 3 (two members in one batch;
one at a time is four), and an invariant's own `\A b \in SUBSET p : b #
{1, 2}` at step 2.

A private model of the same shape (a batch retry over `SUBSET pending`,
seven rows) that did not finish step 1 in 900 s: `NoError` at `--length=1`
in 0.3 s, at `--length=4` in 18 s; `--length=8` does not finish in 120 s.
What is left there is the unrolling's own growth, not the binder.

## Where the enumeration is the stronger form

Rewriting **every** positive powerset binder was the first version, and the
parity cells with a literal base answered it:

| cell | enumerated | witnessed |
|---|---|---|
| `Invariants.tla`, `Init`'s `\E S \in SUBSET (1..5) : Cardinality(S) > 2 /\ In = S`, `--length=10 --inv=TraceInv` | `NoError`, 54 s | `Unknown` on the 0-step successor query (`set.card`); with the witness kept as an arena cell, `NoError`, 126 s |
| the same at `--length=5` | 5.6 s | 14.3 s |
| `FoldSetInInit.tla` (`SUBSET (1..N)`) | declined (the powerset bound) | timeout |

The subsets of a literal are literals: the body folds over each as it is
encoded, and `Cardinality(S) > 2` leaves sixteen ground disjuncts. The
witness leaves five Booleans the solver must search. So the rule has a
boundary, and it is syntactic: a base that **names something** – a
variable, a symbolic constant, a binder – is witnessed; a closed base keeps
its enumeration. Verdict: not a uniform rule.

Two readings the witness needed to match what each enumerated subset had:

* Over a base with a candidate list of its own (`{x \in 1..4 : x \notin
  s}`), the witness is an arena cell: that list, one membership in `f` per
  member. On that specification the witnessed form is 10–28 times faster
  than `main` and decides `Cardinality(s) # 3`, which `main` leaves
  `Unknown`.
* `Cardinality` of the native `S@k \cap f@k` is counted over the base's
  candidates. Left to the theory's `set.card`, `Fix365_ExistsSubset.tla`
  went from `NoError` to `Unknown` (issue #195 has the solver's side).

## What the pass got wrong, found by widening it

Four positions where it rewrote an `\E` over `Nat` that one witness does
not serve – wrong verdicts on `main`, three of them replayed (the replay
evaluates the rewritten term with the model's witness). Issue #193 has the
table: under a universal binder, the operand of `=`, a filter's predicate,
an implication's antecedent. Two causes: every node the polarity walk did
not name passed its own polarity to its children, and the `Or` arm flipped
a `Not`-headed disjunct that `Not` then flipped back. The walk has a third
polarity now, "both"; the four decline, as they did under a plain negation.

The lesson is the session's standing one: the violated controls and the
"same claim, other position" controls were written to test the new rule,
and they tested the old one.

## The parity corpus

Per cell, `main` @ `a5e61375` against the branch rebased on it, pinned
oracle 0.63.0 (cached), both arms in four interleaved chunks on the same
host at the same time (eight runners, 300 s a cell):

| class | `main` | branch |
|---|---:|---:|
| Agree-Ok | 110 | 110 |
| Agree-Violation | 32 | 32 |
| Agree-Violation-Stuttering | 8 | 8 |
| OracleDefect-Stuttering | 12 | 12 |
| Agree-Refused | 9 | 9 |
| Declined | 11 | 11 |
| Inconclusive | 29 | 29 |
| OracleFailed | 44 | 44 |
| **MISMATCH** | **0** | **0** |

(255 rows: the corpus lists two of its 251 ids twice, and a chunk boundary
ran each of them in both.) Every cell is in the same class on both arms.
One row differed in the run itself: `Fix365_ExistsSubset3.tla --length=10`
timed out on the branch's arm. Its queries are byte-identical on the two
binaries (`NIXIE_TLA_DUMP_QUERY`), it is a 130 s cell on this host when
run alone, and re-run alone through the harness the branch's arm is
`Agree-Ok`; the table counts it so. A cell that close to the limit is the
cost of eight runners on a loaded host, and the reason the comparison is
per cell with the queries diffed, not by totals.

The cells whose specification has a positive powerset binder over state
are `Fix365_ExistsSubset.tla` (`NoError` on both) and
`Fix365_ExistsSubset2.tla` (`Unknown` on both: the successor query one step
later with the witness, 2-step against 1-step). `pr.tla`'s `SUBSET(Sinks)`
– a filter of `1..N` by the state – is witnessed too, and the cell is
`Unknown` on both arms at the 0-step successor query, 10 s either way:
what stops it comes before the binder.

## Found on the way, not fixed here

* #194 – `p = {}`, `done = {}` and `p \cap done # {}` together are `unknown`
  from a file and `sat` through the incremental API. The issue's "spurious
  counterexample to `p \cap done = {}`" was this, at step 0, not the
  experiment.
* #195 – `set.card` of a five-member literal intersected with a free set is
  `unknown` after 12 s once a transition reads the intersection.
* `just verify` is red on `main` @ `a5e61375` at two steps this change does
  not touch: `cargo doc` (an unresolved link to `cmd_executor` in
  `nixie-tla-check/src/server/mod.rs`) and `env-gate` (the generated
  `guides/environment.md` lacks `SolverKnobs.set_axiom_budget`).
