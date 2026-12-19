# Store chains remeasured after #145 and #159 (#158)

Measured 2026-12-19. `main` at `ea7be8da` (solver identical to `7b254f27`),
frozen as `outputs/s215/bin/nixie-s145i`. "Then" is `precompile/750bab4b/nixie`,
the binary the issue was filed against. The box ran at load 50+, so nothing here
is a wall clock: conflicts, lemmas and rounds, which are deterministic. Every
verdict was compared with z3 4.16.0 (0 disagreements on 24 + 8 + 6 cells) and
the nine `sat` models of the new families were validated assertion by
assertion with z3 (`outputs/s215/check_model.py`).

Cells: `bench/store_chain/gen.py` (new; reproduces the measured files byte for
byte) and the issue's own ladder `outputs/perf-scan-2026-12-06/arr/gen/ax_N.smt2`.
Counter script `outputs/s158/measure.py`, raw tables `outputs/s158/*.tsv`.

## 1. The issue's ladder: the cascade is gone

`ax_N`: two chains of N stores over uninterpreted index and element sorts,
read at `sk(L, R)`, asserted different. All `sat`.

| N | conflicts then | conflicts now | lemmas then | lemmas now | rounds now |
|---:|---:|---:|---:|---:|---:|
| 8 | 45 | 22 | 159 | 68 | 9 |
| 12 | 65 | 33 | 303 | 117 | 13 |
| 16 | 328 | 84 | 515 | 154 | 17 |
| 20 | 1,188 | 114 | 788 | 227 | 21 |
| 24 | 297 | 135 | 1,091 | 258 | 25 |
| 28 | 195 | 177 | 1,517 | 314 | 31 |
| 32 | **99,856** | **102** | 1,922 | 434 | 33 |
| 40 | 9,572 | 558 | 3,121 | 559 | 43 |

Against the row's targets at 32 stores: conflicts under 1,000 **met** (and
through N = 40); lemmas at most 128 **not met**, 434, about 13.5 N. The pass
still instantiates one store pair per round (`ARRAY-STORE-PAIRS` reports
`visited` 1, 2, 3, … on successive rounds), so the N + 1 rounds the issue
described are unchanged; what changed is that each round is cheap now.

## 2. Repeated writes and aliased indices

`bench/store_chain/gen.py`, Int indices and elements with all-pairs
distinctness. `rep`: L's last write puts a different value (`eN`) on index 1.
`alias`: the same, and index N is declared equal to index 1. Each with an
`unsat` twin whose right chain has the same final content as the left.

| family | N | z3 | conflicts now | lemmas now | rounds |
|---|---:|---|---:|---:|---:|
| base sat | 8 / 16 / 24 / 32 | sat | 257 / 1,045 / 7,452 / 22,037 | 143 / 260 / 774 / 1,046 | 12 / 17 / 27 / 33 |
| rep sat | 8 / 16 / 24 / 32 | sat | 421 / 2,249 / 15,353 / 38,979 | 130 / 313 / 814 / 1,094 | 11 / 22 / 28 / 35 |
| alias sat | 8 / 16 / 24 / 32 | sat / unsat / unsat / unsat | 138 / 139 / 8,218 / 658 | 70 / 67 / 798 / 131 | 9 / 1 / 26 / 1 |
| alias unsat | 8 / 16 / 24 / 32 | unsat | 14 / 76 / 188 / 524 | 34 / 65 / 98 / 129 | 1 |
| base, rep unsat | 8 / 16 / 24 / 32 | unsat | 1 | 34 / 65 / 98 / 129 | 1 |

("Then": `base` sat 2,841 / 43,077 and a timeout at 300 s from N = 24; `rep`
sat 4,538 / 54,673 and timeouts. The `unsat` twins were the same then.)

Two readings.

- **The `unsat` twins meet both targets** at every size: one conflict, one
  round, 4N + 2 lemmas. A chain equality that holds is settled outright; the
  repeated write and the aliased index do not disturb it.
- **An `alias` twin flips with the seed.** With index N equal to index 1 the
  chains are equal exactly when R's `eN` write lands after its `e1` write, so
  the twin built to be `sat` is `unsat` at N = 16 and above. The twin names are
  construction intents; the verdict column is z3's.

## 3. What is left is the integer index

The `ax` ladder and `base` sat are the same two chains. The ladder has no
distinctness assertions and uninterpreted sorts; `base` has 120 of them and
`Int`. To separate the two, the same `base` and `rep` files with every
assertion kept and only the sorts changed (`--sorts uf`):

| N | `base` Int | `base` uf | `rep` Int | `rep` uf |
|---:|---:|---:|---:|---:|
| 16 | 1,045 | 84 | 2,249 | 103 |
| 24 | 7,452 | 135 | 15,353 | 228 |
| 32 | 22,037 | 102 | 38,979 | 286 |

The `uf` columns are the ladder's numbers exactly: the distinctness literals
cost nothing, and **arithmetic owning the index equalities costs 10–200×**.
The shape the issue was filed for is solved; the shape that remains is the
integer-index one, which is what the corpus's `_ai_` cells are:
`storecomm_invalid_t1_pp_nf_ai_00050_008` and `t3_pp_nf_ai_00060_002` still
answer `unknown` at 300 s (z3: `sat`).

**Two levers, measured and inert on the conflict count.**

- #145's deferral, widened by a one-line experiment to declared QF_AUFLIA
  (live: final checks logged proposals of 43, 9, 7, 6, 3 pairs): 1,045 → 1,051,
  7,452 → 9,836, 22,037 → 21,645, `rep` 2,249 → 2,778. The order literals of
  the distinctness equalities are not what the search wastes itself on.
- `NIXIE_SAT_RELEVANCY=1`: 1,045 → 1,183, 7,452 → 12,486, `rep` 2,249 → 2,827.

**Where the search is.** On `base` sat at N = 16, the first 6,000 decisions:
362 on assertion atoms (120 distinctness equalities, 242 order literals),
**5,638 on atoms the encoder never saw at assertion time**, which here can only
be lemma mint: interior chain equalities and reads at witness points. Round 0
alone mints 67 lemmas and costs 322 of the 1,045 conflicts; by round 4 it is
642; the last 13 rounds add about 30, and a further 375 are spent after the
last lemma is minted. At N = 24, 7.8 M of 8.1 M propagations are theory
propagations, for 4.6 M decisions.

**Lemma classes on `base` sat, N = 16** (260): 133 read a chain at the `sk`
point, `(t = i15 ∧ t ≠ i1) ⇒ select(L, t) = e15`, one per store level; 55 are
store-congruence instances under all the distinctness literals; 19 `ax1`; 16
store congruence as implications.

## 4. Not done

- The lemma count: 434 at N = 32 against 128, and one pair per round.
- The integer-index cost: not root-caused. Next is where the theory
  propagations come from on `base` sat (which atoms, which theory), with the
  `uf` twin as the control.
- The discipline of de Moura & Bjørner that the issue proposes: not started.
- Wall clocks and the 270-cell differential with model validation: the box was
  loaded; nothing here changes a solving path, so no gate was due.
