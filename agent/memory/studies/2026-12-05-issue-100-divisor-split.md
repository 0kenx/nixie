# Study · Issue #100: integer witnesses for fixed products, before the splits walk the divisors

**Study** – 2026-12-05, on `main` at `7ed9cb05` (issue #125's sixth block).
Issue #100 asked to construct integer witnesses for constant-product
equations `u·v = c` before branch-and-bound, which on the issue's
reproducer – 80 independent pairs – never found them.  What landed is not a
witness generator beside the search but a split inside it that covers the
equation's integer points exactly; the measurement, the differential and
the one finding are here.

## The reproducer

`x₂ᵢ · x₂ᵢ₊₁ = 2 + (i mod 9)` for `i < n`, QF_NIA, whole-process
instructions through the CLI (release, core 3):

| pairs | before | after | #75's positive-variable version, before → after |
|---:|---|---|---|
| 20 | sat, 92 M, 7.5 ms | sat, 12 M, 2.5 ms | 9.9 M → 9.9 M |
| 40 | sat, 5.94 G, 307 ms | sat, 33 M, 3.5 ms | 20.5 M → 18.5 M |
| 80 | **unknown**, 12.1 G, 599 ms | sat, 101 M, 6.7 ms | 10.8 G, 572 ms → 122 M, 7.7 ms |

The reported model is the engine's own: `NlaVerdict::Sat` carries a witness
re-verified against the input (`nl_eval::holds_under`), and the CLI's
`get-value` on the 80 pairs reads `x = 1`, `y = c` throughout.

## Why the search did not find it

When interval propagation and the cuts cannot move a violated monic, the
engine split on a factor: a sign split (`x <= -1 ∨ x = 0 ∨ x >= 1`), then
value splits at the model point.  For a product fixed to `c`, the divisors
of `c` are what those splits rediscover, one pair at a time and
combination by combination; eighty independent pairs never finish, and at
forty the search is already half a second.

## The divisor split

A violated monic of two genuine, unfixed factors whose product the bounds
fix to a nonzero integer `c` splits into `x = d ∧ y = c / d` for every
divisor `d` of `c`, both signs, ascending in magnitude.  Over `Z` every
solution of `x·y = c` has `x | c`, so the cases cover the equation's
integer points exactly and the refutation rule of `split` – every case
refuted, none cut short by the budget – applies unchanged.  Each case fixes
both factors and settles that monic; the first case, `x = 1`, is the
witness on the independent pairs and the search moves to the next.  A
factor the bounds already fix leaves one quotient (`x = f ∧ x·y = c` gives
`y = c / f`) or none (`f = 0`, `f ∤ c`); a product fixed to a nonzero
non-integer has no integer point and the empty case list refutes it; a
product fixed to zero stays with the zero lemmas.  Squared and derived
factors are left alone, and products past 10⁹ are not factorised (the
trial division would cost more than it finds).  The split runs before the
sign split; nothing else in the engine changed.

## Differential

`bench/nia_perf/`: `gen_products.py` seeds systems with signed edges, zero
edges, self-products, parallel edges, cycles of length 2–4 with random
parity, disconnected components, linear bounds, one linear equation and an
occasional product inequality (which the divisor split must leave alone);
`run_diff.py` compares Nixie with z3 under a timeout and validates every
reported `sat` model against the system's own predicates.  1 000 seeds, on
both builds: 922 unsat / unsat, 77 sat / sat (all models valid), 1 unknown
/ unsat, 0 disagreements.  Whole-process instructions over the 1 000 seeds:
20.38 G → 20.32 G (0.997); seven seeds 5–11 % slower by a few hundred
thousand instructions, the rest neutral or better.

## Finding on the way

`x·y = −5 ∧ y·z = −3 ∧ z·w = 4` with bounds on `y` and `z` is `unknown` on
both builds while the same chain without the bounds is `unsat`: the
balanced branch-and-bound inside `check_balanced` explores the bounded
relaxation to its depth limit and returns `Err` before the engine's splits
are reached (the divisor split would close it in four cases).  A
completeness gap in the layering, not in the split; recorded in the block's
handoff as the next finding.

## Pins (`nla/engine/tests.rs`)

Eighty independent products decided `Sat`; a signed three-cycle refuted
(2·3·(−5) is no square) and its square-valued sibling `Sat` (2·3·6); a
fixed factor leaving one quotient and none; a zero product left to the
zero lemmas.
