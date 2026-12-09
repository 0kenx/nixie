# Study: an array equality a lemma introduces has to be stated both ways (the two differential cells `3bc51c12` lost)

**Study** – 2026-12-09, evening, `main` @ `e2616acb`, the two cells of the
z3 differential sample that answered `sat` at `20742b88` and `unknown` from
`3bc51c12` on: QF_AUFLIA `swap_invalid_t3_pp_sf_ai_00003_007.cvc` (26 ms,
`model not certified: assertion 7 is false`) and QF_ANIA
`avg20_true-unreach-call.i_3` (2.9 s, `incomplete`, 73 refinement rounds).
Branch `fix/array-lemma-equality-both-ways`.

## 1. What the `swap` cell showed

The search returned `Sat`; the Context's honesty net read the printed model
against the assertions and found `(= a_66 (store a_61 i2 e_62))` false; the
verdict became `unknown`. The model itself:

```
a_61 = ((as const 0) -2 -1 | 0 0 | -1 1)      a_66 = ((as const 0) -2 -1 | -1 0 | 0 0)
a_63 = ((as const 0) -2 -1 | 0 0 | -1 0)      a_67 = a_66
```

`a_66` is `store(a_61, i2 = 0, e_62 = 0)`, which is `a_61` itself (`e_62 =
select(a_61, i2)` is asserted) and so reads `1` at `-1`; the model reads
`0` there – `a_63`'s value, `store(a_61, i1 = -1, 0)`. The EUF classes said
why: `a_63`, `a_66`, `store(a_61 i1 e_62)` and `store(a_61 i2 e_62)` were
**one class**, the two stores decided equal by the core:

```
EQ-ATOM (= (store a_61 i1 e_62) (store a_61 i2 e_62)) = True
```

That atom exists only because the finite-disjunction extensionality clause
put it there: `a = b ∨ e_62 ≠ select(a_61, i1) ∨ e_62 ≠ select(a_61, i2)`.
The clause is valid and satisfied – by its second literal (`0 ≠ 1`) – and the
first was then free; the core chose it TRUE; a true array equality is a
congruence merge, and the lazy theory had no read at `i1` on either store to
refute it with. The model renderer drew `a_66` from the merged class, base
first: the store member `store(a_61, i1, e_62)`.

Before `3bc51c12` the class read-over-write family guarded every instance by
a fresh `A = store(..)` atom, per array, store and read; the lemma-borne
self-read `(= e_62 (select (store a_61 i1 e_62) i1))` against the class's
other store made the merge a conflict. That family is gone where the chains
are written over array variables (it spent the instance budget on a token
ring's deadlock query), and nothing else saw the merge.

## 2. The fix

Each clause that introduces `(= a b)` states the other direction too, so a
TRUE polarity carries its consequences and a spurious merge is a conflict:

* `finite_disjunction_extensionality`: per differ-condition `D`,
  `a = b ∧ guards → agreement ∨ coincidences`.  A shared index: `val_a =
  val_b`.  A one-sided index `k` of chain `a`: `val_a(k) = base[k]` unless
  `k` is one of `b`'s indices by value (the maps compare index terms, and
  two terms may name one cell).  Valid under the within-chain distinctness
  guards the forward clause already carries.  At most 16 coincidence
  literals a clause; a larger one is left out (a valid clause omitted, the
  pair as before).
* `adjacent_swap_equivalence`: `aliases ∧ a = b → i ≠ j ∨ u = v ∨ a suffix
  write hits the shared cell`.  With `i = j` the chains read `v` and `u`
  there; equal chains need `u = v` unless the common outer suffix rewrites
  that cell – the "further case of equality" the forward direction leaves to
  the ordinary path.

The index pairs the reverse clauses compare across the two chains get the
same trichotomy the store-congruence premises get.

**The reverse is demanded, not volunteered.** Asserted for every pair, the
clauses cost a search that never decides one of these equalities true its
atoms and splits: in the 266-cell differential `cs_dekker` (QF_ANIA,
`unsat`) went from 50 s to past 200 s and `floppy2_..c_7` from 4 s to 66 s
(`hash_sat_08_03` 8.5 s → 17 s), for no merge either ever made. The caller
now reads the `(= a b)` atom off the round's candidate and asserts the
reverse only when the core decided it TRUE – the merge is on the table and
the clause either refutes it or carries its cell agreements. With that:

| cell (one run each, load 55–70) | `main` | reverse on demand |
|---|---:|---:|
| `cs_dekker_true-unreach-call.i` | `unsat` 49.7 s | `unsat` 41.1 s |
| `floppy2_.._true-termination.i.cil.c_7` | `unknown` 3.2 s | `unknown` 2.6 s |
| `storecomm_invalid_t1_np_nf_ni_00040_002` | `sat` 58.7 s | `sat` 56.2 s |
| `gryzzles.39.lp` (QF_IDL) | `sat` 86.6 s | `sat` 79.9 s |
| `hash_sat_06_17` / `hash_sat_08_03` / `ex4300_2400_100` | 41.4 s / 10.1 s / 0.1 s | 44.8 s / 9.2 s / 0.1 s |

**Built on demand too.** With the clauses gated but still *built* every
round, four `floppy2` cells (QF_ANIA, `unknown`) lost a third to a half
again – 48 → 68 s, 47 → 59 s, 44 → 56 s, 3.1 → 7.3 s – the cost of the
coincidence terms alone (up to 16 per one-sided index, every pair, every
round). The candidate's TRUE equalities are now collected before the build
and a pair's reverse is built only for one of them:

| cell (one run each, load 39–47) | `main` | reverse built and asserted on demand |
|---|---:|---:|
| `floppy2.i.cil.c_4` (2023 corpus) | `unknown` 62.6 s | `unknown` 14.4 s |
| `floppy2.i.cil.c_3` (2023 corpus) | `unknown` 46.9 s | `unknown` 12.9 s |
| `floppy2_..c_3` / `..c_9` (2019) | `unknown` 49.5 s / 3.0 s | `unknown` 49.8 s / 3.2 s |
| `cs_dekker_true-unreach-call.i` | `unsat` 33.0 s | `unsat` 31.8 s |
| `GrandProduct/unsound/diff/4` | `sat` 14.9 s | `sat` 19.6 s |
| `queen54-1` (QF_IDL), `bench_3220` (BV) | 3.6 s / 0.1 s | 3.2 s / 0.1 s |

| cell | `main` | after |
|---|---:|---:|
| `swap_invalid_t3_pp_sf_ai_00003_007` | `unknown` (47 ms) | `sat`, model published (≈40 ms) |
| `avg20_true-unreach-call.i_3` | `unknown` (3.4 s, 73 rounds, a nonlinear budget) | `sat` (1.9 s) |

Tests: `nixie-solver/tests/array_lemma_equality_both_ways.rs` – the shape
of the `swap` cell reduced (two stores over one base writing one element at
two indices, the element the base's at one and not the other; `unknown`
without the fix), the `swap` cell, the `avg20` cell.

## 3. What was measured on the way

* The reduced shape is delicate: with the base's own write at the other
  index (`b = store(a, j, h)` instead of `store(a, i, h)`) the script is
  `unsat` for the right reason, and no smaller cut of the cell (`r2`–`r9`
  in the scratch directory) made the core pick the equality TRUE. The
  reproduction is kept at the size that does.
* Pins as one conjunction, one solver with a scope a step: see the walk
  study; unrelated, measured the same evening.
* A true `(= S1 S2)` the store-congruence instance introduces
  (`(= b1 b2) ∧ (= i1 i2) ∧ (= v1 v2) → (= S1 S2)`) is still free when a
  premise fails.  A reverse exists only with reads (`S1 = S2 ∧ i1 = i2 →
  v1 = v2` is valid; `S1 = S2 → b1 = b2` is not: two stores over different
  bases can agree); left as it is – no cell of the sample showed it.

## 4. Gates

Solver suites on the final code: `nixie-solver` 2 682 pass (the
`bv_odd_width_blast_differential` cell times out under the load, as on
`main`), `nixie-sat`/`nixie-theories`/`nixie-core` green with the one known
`order_network_random_differential` timeout. The z3 differential with
models validated and the 40-cell Apalache parity: see the handoff.
