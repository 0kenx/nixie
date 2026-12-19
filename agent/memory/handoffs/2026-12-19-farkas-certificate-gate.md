# Handoff – the certified gate's arithmetic verdicts are decided by a Farkas checker

**Handoff** – 2026-12-19, on `main` @ `1515a2af` plus this change (the checkout was fast-forwarded under the session by merges that touch the TLA front end alone; the baseline binary is `d235b470`, which differs only by those commits). The design
it continues is
[`../studies/2026-09-03-lia-lemma-certificates-design.md`](../studies/2026-09-03-lia-lemma-certificates-design.md)
(its addendum 5 is this); the rule is
[`spec/system/proof-and-certification.md`](../../../spec/system/proof-and-certification.md)
§3.2 and §4.4(c).

## What landed

* **`nixie-proof/src/farkas.rs`** – the checker of a Farkas certificate for a
  conflict of linear arithmetic, and nothing else: a `Problem` (constraints
  `Σ aᵢ·xᵢ + b ⋈ 0`, and each variable's `Domain`), a `Certificate` (a fact
  and a positive integer multiplier per summand) and `verify`, which
  recomputes the sum in exact rationals and accepts it when every variable
  cancels and the constant claim is false (`0 ≤ c` with `c > 0`, or `0 < c`
  with `c ≥ 0` once a strict fact is among the summands). A strict fact
  tightens by one only where its expression is integer-valued (every
  variable `Integer`, coefficients and constant integral), and stays strict
  otherwise; a coefficient of `1/2` on an integer variable or a constant of
  `1/2` keeps it strict, since tightening either refutes a satisfiable
  conjunction. No search, no budget. 19 units. The form is AnTT's
  `solver/Linear` (`(k+1) × given i`, summed, must say `0 < 0`).
* **`nixie-solver/src/solver/certification/lia.rs`** – the search that
  proposes the multipliers, moved out of `certification.rs` and rewritten:
  the lemma's atoms decode into facts (an equality is two; a disequality
  splits into its integer branches, five at most), the equalities are
  substituted away and the rest eliminated by Fourier–Motzkin, every row
  carrying the multiples of the facts it was made from. The first constant
  row the facts forbid becomes a certificate, and `verify` decides: a
  refused proposal is a declined lemma and a `warn!` naming the refusal,
  never a verdict. Three things the old verifier did not do:
  * the elimination order is chosen (the variable whose bounds pair up
    the least, ties to the smallest term) instead of hash order, and the
    round budget is 1024 with the 4096-row cap as the real bound (it was
    64 rounds);
  * a strict fact over the reals keeps its strictness through the search
    (it was declined: "needs ε reasoning"), so `(< r 1.0) ∧ (> r 1.0)`
    with `r Real` certifies;
  * an application of `Int` or `Real` sort is a variable of the problem
    (it was declined), sound because the arithmetic constrains its value by
    the facts alone.
* `certification.rs` keeps the model-blocking loop and the EUF verifier;
  its LP section is gone. `record_lemma`'s doc said arithmetic comparisons
  poison the log; the code has accepted them since September – fixed.
* **Tests**: `lia/tests.rs` (16, the September LP units moved and renamed
  for what they pin, plus the reals, an application, a 300-variable cycle,
  the five-disequality split, a changed certificate refused, and a seeded
  sweep of 120 000 random conjunctions with one law: whatever the search
  proposes, the checker accepts); `certification/tests.rs` gains the gate
  on `x > 1 ∧ x < 1` over `Int` and over `Real`, and the parity boundary.
* **The spec and the guide had drifted**: `proof-and-certification.md` §4.4
  and `guides/certified-mode.md` said a theory conflict (`x > 1 ∧ x < 1`)
  was not certified; the tree has certified it since `ba14fe7`. Both say
  what the gate does now, with the boundaries.

## The checker caught the search

First measurement after the rewrite, on the QF_LIA sample: `mathsat/
FISCHER1-2-fair.smt2` went from certified `unsat` to `unknown`, and the
gate's log held four `[lia] the search's refutation was refused by the
Farkas checker: the combination leaves ±1 times variable 0`. No wrong
verdict escaped; the gate declined as it must. The seeded sweep found the
shape in a second: an equality row that an earlier equality had already
rewritten is no longer a unit vector, and substituting with it moved one
slot of the weight vector where the whole vector had to move. One loop,
fixed; the sweep is in the suite with that story in its doc.

That is the argument for the whole change in one instance: the September
verifier was a decision procedure in the checker's seat (two sign bugs were
caught in it mid-landing by its units), and its mistakes could only be
found by trusting it. Now the search can be wrong at no cost but a decline.

## Measured

Release binaries, `d235b470` against this change, instances under 40 KB,
at most six per family, 60 s cap, 16 in parallel (so a timeout near the cap
is load, not the gate). The script is `sample2.py` in the session's scratch
(`plain` and `--certified-mode` on each instance, `(get-info :reason-unknown)`
appended); the tables are the difference of the two runs, instance by
instance.

| logic | n | plain `unsat` | certified `unsat` before → after | plain-`unsat` left `unknown` |
|---|---|---|---|---|
| QF_LIA | 114 | 48 | 16 → 17 | 32 → 30 |
| QF_IDL | 82 | 39–40 | 25 → 32 | 10 → 2 |
| QF_UFLIA | 19 | 12 | 4 → 4 | 8 → 8 |

No instance lost a verdict it had. The gains: `convert/convert-jpg2gif-
query-2120.smt2` (QF_LIA; 2.9 s to `unknown` before, 0.04 s to `unsat`
now), `diamonds.10.10` and `diamonds.11.10`, and five `RTCL` cells
(QF_IDL) – strict difference bounds, which the old 64-round budget and
hash-order elimination did not close. `pidgeons/pigeon-hole-15`: 0.03 s
alone, before and after. `rings/ring_2exp10_4vars_2ite_unsat`: `unknown`
alone in both, 49 s → 55 s, of which 32 s is the plain search; the gate's
~20 s on it is the verification of ~2 000 recorded lemmas at the caps, as
before.

What is left `unknown` on QF_LIA is integer-only: `cut_lemmas` (6 of 6),
`tightrhombus` (6 of 6), `check/int_incompleteness` (3), `rings` (10, `mod`
atoms, declined as non-linear), `calypto` (2) and `coef-size` (3). That is
the 09-03 study's next mover (c): no rational certificate exists for them.

## Gates

On the tree with this change, 2026-12-19, under the machine's other load:

* `just verify` green: build, clippy with warnings denied on every target,
  rustfmt, rustdoc, the gates (`clock`, `env`, `doc`, `manifest`, `unsafe`,
  `state`, `cite`, `config`, `fields`, `dead-state`; the public-API ratchet
  at its 1200 ceiling – `farkas`'s items are named from the gate), the
  `no_std` configuration with warnings denied, both wasm profiles, and
  `member-check`.
* `just test`: 10 710 passed (9 slow), 21 skipped, on the tree with both
  steps. `just test-doc` green.
* The plain search is untouched (`record_lemma`, the theory solvers and the
  encoder are as they were): the plain verdicts of the two release binaries
  agree instance by instance on the three samples above, up to timeouts
  under load. No perf gate was run: nothing on a solving path changed.
* The first full run of the suite failed on the sweep's own control: I had
  set its floor of proposals at 10 000 without measuring, and 120 000 random
  conjunctions yield 3 489 refutable ones. The floor is 2 000.

## Second step (the same day): cuts

An integer-only conflict is invisible to a Farkas certificate, and that was
every QF_LIA `unknown` left above. The certificate language grew one
construct, the checker the matching rule, and the search one derivation:

* **`farkas::Cut`** – `(Σ multiplier·row) / denominator` over the
  constraints and the cuts before it. The checker accepts a cut when the
  combination has integral coefficients, names only `Domain::Integer`
  variables and no strict fact, and derives the row with its constant taken
  up to the next integer: an integer `a·x` that is at most `b` is at most
  `⌊b⌋`. That is the Gomory rounding in its smallest form; `x = 2y+1 ∧ x =
  2z` is two cuts and a sum (`−y + z ≤ 0`, `y − z ≤ −1`). A cut that is no
  integer consequence – a fractional coefficient, a real variable, a strict
  fact, a cut named before it is defined – is refused with its own
  `Rejection`. `Certificate { cuts, terms }`; a certificate with no cuts is
  what the first step checked. 26 units.
* **The search derives cuts** where a row admits one: `λ·row` with `λ` the
  least multiple making the coefficients integral and coprime (a `gcd`
  normalization, `2x < 2` → `x ≤ 0`), from each fact, from each equality's
  two halves as it is consumed, and from every fresh elimination row – the
  `tightrhombus` shape (`x/3 + 2y/5 ≤ −1/2` → `5x + 6y ≤ ⌈−15/2⌉`). At most
  64 cuts a search; a row whose denominators do not clear within a machine
  word is left alone. A cut joins the pool as a row of its own.
* **The sweep has a second law now**: whatever the gate verifies as a whole
  has no integer solution in `[−5, 5]⁴`, by an evaluation of the generated
  literals that shares no code with the gate. On 120 000 random
  conjunctions: 3 430 verified, 3 237 of them by cuts, none with a point in
  the box; 6 030 branch proposals, all accepted. (Before cuts, 193 of those
  3 430 were verifiable: random small-coefficient integer conjunctions are
  almost all integer-infeasible, not rationally.)

**Measured**, release binaries, the first step's against this one, under the
same caps as above (the plain verdicts are the same binary, so only
certified counts move):

| set | certified `unsat` before → after |
|---|---|
| QF_LIA sample (114) | 17 → 26 |
| QF_IDL sample (82) | 32 → 32 |
| QF_UFLIA sample (19) | 4 → 4 |
| `check/int_incompleteness` (3) | 0 → 3 |
| `cut_lemmas/10-vars` (7) | 0 → 6 |
| `cut_lemmas/15-vars` (35) | 0 → 4 |
| `cut_lemmas/20-vars` (51) | 0 → 0 |
| `tightrhombus` (22) | 0 → 0 |

No instance lost a verdict. Alone, `rings/ring_2exp10_4vars_1ite` went from
`unknown` in 50 s to `unknown` in 28 s (more lemmas verify, fewer blocks)
and `rings_preprocessed/ring_2exp10_4vars_1ite` from `unknown` in 23 s to
`unsat` in 45 s.

**What the cuts here do not reach.** A `15-vars` conflict is one recorded
lemma of 16 atoms with 5-digit coefficients over 15 variables, and its
refutation is a Gomory cut of the whole tableau – multipliers that come from
the simplex row at a fractional vertex, from every row at once. The
normalization of a single row or of an elimination pair is not it, and the
`20-vars` files are past the plain search itself (120 s and more
uncertified). `tightrhombus-273-245-0`'s relaxation leaves `y` in
`[−4.2, 5.3]`; the two cuts its elimination rows admit (`y ≤ 5`, `y ≥ −4`)
do not close it. The theory solver refutes all of these in milliseconds with
its own cuts: the multipliers exist, and the gate does not see them.

## Gates

On the tree with both steps, 2026-12-19, under the machine's other load:

* `just verify` green: build, clippy with warnings denied on every target,
  rustfmt, rustdoc, the gates (`clock`, `env`, `doc`, `manifest`, `unsafe`,
  `state`, `cite`, `config`, `fields`, `dead-state`; the public-API ratchet
  at its 1200 ceiling – `farkas`'s items are named from the gate), the
  `no_std` configuration with warnings denied, both wasm profiles, and
  `member-check`.
* `just test`: 10 710 passed (9 slow), 21 skipped, on the tree with both
  steps. `just test-doc` green.
* The plain search is untouched (`record_lemma`, the theory solvers and the
  encoder are as they were): the plain verdicts of the two release binaries
  agree instance by instance on the three samples above, up to timeouts
  under load. No perf gate was run: nothing on a solving path changed.
* The first full run of the suite failed on the sweep's own control: I had
  set its floor of proposals at 10 000 without measuring, and 120 000 random
  conjunctions yield 3 489 refutable ones. The floors are measured now.

Three pins of the old boundary moved with the second step, each to the new
one: `certified_mode_fails_closed_for_unsupported_theory_unsat` (the CLI),
`certified_mode_theory_unsat_fails_closed` (`context`) and
`certified_qflia_parity_boundary_stays_unknown` (`tests/certified_uf_sat.rs`)
took the parity conflict as what must stay `unknown`; each now takes a
`mod` conflict, and a sibling test pins that parity certifies. And one
expectation of mine was wrong on the first full run (the checker names a
fractional coefficient before a real variable – both refusals); the test
says so now.

## Next, in order

Tracked as #258; the practices read off AnTT the same day as #259.

1. **#247 – The deep cuts.** The arithmetic solver finds the 15-row Gomory
   cut in milliseconds; the gate cannot, and a Gomory row is a mixed-sign
   combination of the equality-form tableau, outside the certificate
   language. Two roads: the solver's multipliers plumbed to the recorder
   (the 09-03 design's option 1, for cuts), or a small exact simplex in the
   gate whose row at a fractional vertex gives them; with a branch split in
   the certificate language, `tightrhombus` too.
2. **#248 – An `ite` of `Int` sort in an arithmetic atom** declines the
   whole lemma: the reason the QF_UFLIA `EufLaArithmetic` family stays
   `unknown` (715 of 2 012 recorded lemmas skipped on `hard10`), and more
   of that family than mixing is. Read as its branch under a model; split
   on in a lemma.
3. **#249 – The Farkas witness from the solver's own conflict**
   (`explain_conflict` sits on the combination): plumbed to the recorder it
   replaces the gate's elimination for recorded lemmas and the tens of
   seconds on `rings`.
4. **#250 – Mixed lemmas** (an equality over uninterpreted terms beside
   arithmetic atoms): a Nelson–Oppen arrangement at the gate,
   `verify_euf_lemma` and `farkas::verify` deciding each side.
5. **#257 – A verdict reports what it took on trust**: the verified and
   skipped lemma counts, the fallbacks, and `internal` apart from
   `incomplete`.
