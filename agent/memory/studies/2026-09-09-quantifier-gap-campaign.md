# Quantifier-completeness campaign vs Z3 (2026-09, consolidated)

Nine sessions, one goal: close the decisive-answer gap to z3 4.16.0 on
quantified corpora without a single wrong answer.  All landed on `main`;
every step carried the full verification battery (workspace tests, z3
parity 174/175, QF differential 0 disagreements) and a regression test
next to the code it protects.

## Headline numbers

| corpus (stratified, 20 s, z3 4.16.0) | before | after |
|---|---|---|
| 717-file submission screen – WRONG | **19** | **0** |
| 717-file submission screen – agree | 33 | 78 |
| 717-file submission screen – fabricated `sat` (gap_nixie) | 80 | 14 (all honest) |
| 567-file classic LIA/UFLIA/AUFLIA – agree | ~131 | 169 |
| classic – WRONG / declared mismatches | 1 / 10 | 0 / 0 |
| parity suite | 174/175, 0 wrong | unchanged throughout |

## The fixes, in causal order

1. **Negated-quantifier ownership** – `¬∀`/`¬∃` spine conjuncts were free
   Booleans with no engine; `Satisfied`/`NoQuantifiers` certified only
   registered quantifiers (funcprobs/U48 false `sat` class).  NNF + spine
   Skolemization/registration, plus `unowned_quantifier_seen` gating sat
   exits on full-assertion certification.
2. **Big-`IntConst` abstraction** – `2^64` literals nuked whole goals
   (every Verus encoding pins `uHi 64`).  Shared opaque tableau columns,
   exact for refutation, certified-or-unknown for models; signed
   distinctness rows at the constraint level.  UFBVDTNIA 0→39/40.
3. **Finite-exhaustion coverage** (CLEARSY) – `Satisfied` trusted a
   truncated universe over a 2270-value model; coverage now recorded where
   the candidate lists are built, from the untruncated model harvest.
4. **Guarded boundary instantiation** – for `q = ∀x⃗.φ` the clause
   `(!q ∨ φ[t⃗])` is valid in every model; boundary universals (and the
   derived universal of boundary existentials) instantiate under their own
   propositional guard (Ultimate +22).
5. **Linear witness solving** – isolate the bound variable of a
   single-Int-variable universal from its body's linear atoms; emit the
   exact concrete quotient and the symbolic `div` form.
6. **Comparison reflexivity folds** – `t ≤ t`/`t ≥ t` constructors;
   tautological quantifiers no longer burn the round budget.
7. **Integral dive** – free nonbasic integers rest at crash-basis
   defaults, making half-integral vertices where cuts are inapplicable and
   B&B diverges; the dive pins fractional vars to floor/ceil equalities.
8. **Nullary `sk!N` candidates + spine-rewrite collection** – the witness
   of an asserted `∃` is the refuting instance for its sibling `¬∃`.
9. **k7 parity closure** – free-variable sign splits (Z3
   `constrain_free_vars`) with split-scoped Gomory cuts.

## What remains (ranked, with repros)

1. **k9 class** (`agent/memory/studies/2026-09-09-lia-parity-infeasibility.md`):
   four-plus free vars in a defining sum; the split leaves churn.  The
   fourth-session probe (remainder case enumeration) is
   necessary-but-insufficient – combine with the conditional
   divisibility lemma at the div-axiom site.  Blocks jain_2 + the
   compound Ultimate shapes.
2. **Rodin/EUF finite-model class (profiled, 2026-09 tenth session)** –
   shrunk repro committed as the analysis below; every MBQI round returns
   `Unknown` with *model completion succeeding* (all five fallible steps
   traced green) and the generate loop finding no counterexamples over
   non-ground evaluations.  Root shape: `∀x:B. resbl(x) → ∃x5:R.
   rsrtbl(x, x5)` with **no ground B-terms anywhere** – the ∃ is nested
   under an implies (not the skolemizable ∀∃ spine), and the B candidate
   domain is whatever `create_finite_universe` seeds.  Next: (a) check
   whether the completed B-universe actually reaches
   `build_candidate_lists` (universe overwrite in
   `collect_universes_from_model`), (b) whether the inline `ExistsState`
   evaluation resolves with R-candidates from the seeded universe, and
   (c) only then consider Ge–de-Moura macro expansion for the nested ∃.
   Repro: `AUFLIA/20170829-Rodin/smt1002232729905089644.smt2` (shrinker
   script preserved in this note's history: assert-level + conjunct-level
   delta, keeping `nixie=unknown ∧ z3=unsat`).
   **Update (eleventh session): (a) answered and fixed** – the completed
   universes were empty because `identify_uninterpreted_sorts` only read
   function *interpretations*, and with no ground applications there are
   none; it now also reads quantifier bound-variable sorts (seeding
   restricted to sorts the model is silent about).  The candidate lists
   went from 0 to 8/9 elements and the rounds now instantiate for real
   (assignments 7 → 1152 per round).  A CLEARSY-shape regression the
   seeding exposed (synthetic seeds alone must not certify exhaustion)
   is closed by the `pool_covered` guard: every injected pool term of
   the sort must also survive the truncation.  Verdicts: classic 567
   unchanged (178 / 0 wrong), QF differential *improved* (170 solved, 0
   disagreements, par2 2101), CLEARSY pin + new seeded-domain pin pass.
   Rodin itself still `unknown` – the remaining gap is (b): convergence
   (round budget/selection over the now-seeded domain), the next lever.
3. **psyco sat-class** – boundary `∃` witness exhibition for `sat`.
4. **NL zero-factor fold** – `sk·f(x)` with `f` pinned 0 (funcprobs).
5. **Duplicate-instantiation audit** – dedup persists within a check
   (cleared only at `pop`/blind, by design); cross-check re-emission via
   search-state restore costs clause re-adds, not soundness.  No live
   starvation repro found; revisit if round exhaustion shows up in
   profiles.
