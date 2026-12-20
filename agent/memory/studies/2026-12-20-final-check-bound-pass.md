# The tableau bound pass at the final check: a quarter of the hard QF_UFLIA cells, two fifths of it one function

Measured 2026-12-20. `main` at `d09e5547`; the candidate is this tree. It
is the first "next" of
[`2026-12-20-bound-prop-tighten-never-stores.md`](2026-12-20-bound-prop-tighten-never-stores.md)
§5.1: with the assertion-time pass gone, does the pass still matter where it
runs, at every final-check round? The landing bar is [`spec/system/verification.md`](../../../spec/system/verification.md)
§1.4 and [`spec/system/measurement.md`](../../../spec/system/measurement.md)
§2: a theory is a solving path.

**What was measured.** In QF_LIA, nothing: the pass is 0.00 – 0.94 % of
ten cells and never runs on an eleventh. In the `xs_*` family of QF_UFLIA and the hard QF_AUFLIA cells, it is
the largest single cost the arithmetic has: 28 % of `wisas/xs_8_13`, 13 % of
two more `xs_*` cells, 3.6 – 8.6 % of two QF_AUFLIA cells. Two fifths of it is
one function, `Simplex::delta_acc`, and the arithmetic it calls.

**What landed.** That function, with an operation left out where its result
is fixed: a factor that is zero, a coefficient of one, a zero addend on an
integer sum. The same value and the same failure as before, by algebra and
by a property test against the trait's own operations. **Nothing moves** –
the verdict and every counter identical to `main` on 917 cells of five
logics under a budget, on the project's probe corpus (28 cells) and on the
CNF gate corpus (12 cells) – and the instructions fall where the pass runs
(ratio = `main` over this tree):

| cell (pinned, retired instructions) | `main` → this tree | ratio |
|---|---|---:|
| QF_UFLIA `wisas/xs_8_13` (solved, the probe corpus) | 10.484 G → 9.996 G | **1.049** |
| QF_UFLIA `mathsat/Wisa/xs-10-18-2-2-5-3` (solved, the probe corpus) | 15.352 G → 14.622 G | 1.050 |
| QF_UFLIA `wisas/xs_10_20` (solved, the probe corpus) | 99.559 G → 96.249 G | 1.034 |
| QF_AUFLIA `storecomm_invalid_t1_pp_nf_ai_00020_009` (solved) | 46.657 G → 45.736 G | 1.020 |
| QF_AUFLIA `cvc/dlx-pc` (2,000 conflicts, the probe corpus) | 17.275 G → 17.037 G | 1.014 |
| the three `xs_*` cells as budgeted prefixes: 2,000, 500, 300 conflicts | 3.971 G → 3.797 G, 795.6 M → 780.3 M, 412.5 M → 405.4 M | 1.046, 1.020, 1.017 |
| the QF_AUFLIA array cells of the probe corpus (`swap_*`, `storeinv_*`, `storecomm_invalid_t1_pp_nf_ai_00060_003`) | – | 1.011 – 1.034 |
| seven cells where the pass does not run or stores nothing | – | 0.9996 – 1.0004 |

Geomean 0.9903 over the probe corpus's 28 cells. A fifth of the pass: small,
exact, and the first cut of a cost that is now named. On a whole solve the
gain is larger than on a prefix, because the pass's share grows with the
search.

The box ran at a load of 10 to 42 on 20 cores; every number below is a
retired instruction count pinned to one P-core, a callgrind count, or a
counter. No wall is evidence.

## 1. Where the pass runs now

The previous study removed the atom-forcing channel's call. Two callers
remain: the final-check round (`nixie-theories/src/arithmetic/solver.rs:841`,
at every round) and the LIA row-propagation path (a knob, off). The census
of the instrumented binary (`calls_check`, `storing`) says what the final
check does with it:

| logic, cells | final checks | storing passes | the pass's share of the run (callgrind, toggle) |
|---|---:|---:|---|
| QF_LIA: `problem__001`, `problem__002`, `slacks/10-13`, `slacks/30-17`, `dillig/10-15`, `RC-07`, `RC-13`, `RC-15`, `v40_problem__007`, `cut_lemma_03_016` | 1 – 4 | 0 – 2 | 0.00 – 0.94 % |
| QF_LIA: `nec-smt/large/getoption_user/prp-46-47` (500 conflicts) | 0 | 0 | the pass never runs (13.7 G of search) |
| QF_AUFLIA: `smt101358492275879472`, `storecomm_t1_np_nf_ni_00050_001` | 0 | 0 | the pass never runs |
| QF_AUFLIA: `cvc/dlx-pc` (500 conflicts), `storecomm_invalid_t1_pp_nf_ai_00020_009` (500) | 99, 456 | 140, 565 | 3.6 %, 8.6 % |
| QF_UFLIA: `xs_10_20` (300 conflicts), `xs-10-18-2-2-5-3` (500), `xs_8_13` (2,000) | 91, 162, 1,338 | 172, 248, 2,435 | 13.5 %, 12.9 %, **28.4 %** |

In QF_LIA the easy cells are settled before the final check has anything to
derive. In the `xs_*` cells the fixpoint works for its living: on `xs_8_13`
1,338 calls run 3,773 passes (2.8 a call), 2,435 of them store, 296,715
stores in all, over a tableau of about 300 marked rows a pass.

## 2. Inside the pass on `xs_8_13`

1,127,814,349 instructions (the toggle's total). By source line and callee
(`callgrind_annotate --auto=yes`, read with the earlier study's
`cg/lines.py`; shares of the toggle's total):

| | instructions | share |
|---|---:|---:|
| `delta_acc` at its two call sites – the loop over a row's terms | 269,056,819 | 23.9 % |
| `delta_acc`'s body and the checked products and sums it calls | 205,008,879 | 18.2 % |
| a store: `set_lower_value` / `set_upper_value` and what they mark | 168,734,251 | 15.0 % |
| iterating a row's terms and looking up their bounds (`derive_bound_big_parts`) | 153,180,080 | 13.6 % |
| the store test (`cmp_value`) | 30,737,639 | 2.7 % |
| `row_lin_view`, `row_lin` | 32,593,352 | 2.9 % |
| the scan that finds the marked rows | 12,468,366 | 1.1 % |

The rest, 23 %, is spread over other lines of the pass. Two things follow.
The issue's proposal – a dense integer-variable marker, a direct index for
`tableau.get` – is the last two rows but one: about 3 %, and not worth a
solving-path landing. And the first cost is `sum += value × coef`, four
`Ratio<i64>` operations a term, each a checked multiply or add that reduces
by gcd when an operand is fractional.

## 3. The change, and why it is the same value

`delta_acc` was:

```rust
let pr = checked_eval_mul(&value.real, coef)?;
let pd = checked_eval_mul(&value.delta, coef)?;
sum.real = checked_eval_add(&sum.real, &pr)?;
sum.delta = checked_eval_add(&sum.delta, &pd)?;
```

and is now two helpers. `scaled(value, coef)` is the product, except that a
coefficient of one gives `value` and a zero factor gives zero. Both are what
`checked_eval_mul` returns, and neither can fail where the checked product
would: zero times anything is zero over a denominator of one, and `v × 1`
is `v` already reduced. `accumulate(sum, addend)` is the sum, except that a
zero addend on an INTEGER sum is skipped: `n + 0` is the helper's own integer
path and cannot fail.

**The zero addend on a fractional sum is not skipped.** It could be – the
trait's `checked_add` with a zero of denominator one is the other addend –
but that is a property of the crate's internals, not of the code here, and
the failure of a sum is part of what the pass decides (a declined
derivation). So it still runs the addition, and the value and the failure
stay the trait's.

**Minus one was tried and left out.** The same argument gives `-value` for a
coefficient of minus one, failing exactly on `i64::MIN`. Measured on the
same cells: ×1.042 against ×1.046 on `xs_8_13`, and likewise a tenth of a
point worse on the two others – an extra branch on every call, for a product
that an integer coefficient had already taken the integer path. The test
keeps its minus-one cases through the general path.

**The net.** The property test
(`delta_evaluation_keeps_overflow_and_partial_accumulation_contract`)
compares the function with the trait's operations written out, over values
from zero to `i64::MIN` and now over fractional coefficients too;
`delta_accumulation_skips_only_what_is_fixed` pins each skipped operation
and each kept failure.

## 4. Identity, and the gates

**Two binaries under a budget** (`ident2.py`, the candidate against `main` at
`d09e5547`, 500 conflicts, a 60 s cap a run; a capped run is `wall` and never
counts):

| logic | cells | identical | different | wall |
|---|---:|---:|---:|---:|
| QF_UFLIA | 250 | 250 | **0** | 0 |
| QF_AUFLIA | 250 | 250 | **0** | 0 |
| QF_LIA | 150 | 143 | **0** | 7 |
| QF_UFIDL | 150 | 140 | **0** | 10 |
| QF_IDL | 150 | 134 | **0** | 16 |

(The first twelve QF_UFLIA cells ran first at 2,000 and 5,000 conflicts:
identical too.)

**The gates**, on this tree:

| gate | result |
|---|---|
| `just verify` | green (after one clippy error of mine: `clone()` on a `Copy` type) |
| `just test` | 10,762 run, 10,762 passed (6 slow), 21 skipped, at a load of 26–35 |
| `just test-doc` | green |
| `run_gate.sh`, the pinned baseline `750bab4b` | PASS; conflicts 0.729, decisions 0.825, n = 9 (no gate cell reaches the pass) |
| `run_gate.sh`, `main` | PASS; 1.000 / 1.000 on every cell |
| `smt_probe_ab.sh`, 28 cells | verdicts and counters identical; instructions geomean 0.9903 |
| `paired_instructions.sh`, 12 CNF cells, `GATE_CAP=600` | every conflict pair identical; 1.0000 |
| `bench_diff.py`, the 270-cell sample, z3 4.16.0, model validation | `main`: 190 solved, 190 agree, 0 disagreements, 95 of 95 models valid. This tree: the same four numbers |

The fix after the clippy error was a `clone()` made a copy on a `Copy`
type; the release build's `.text` is byte-identical (sha256) before and
after it, so the gates ran on exactly the landed code.

## 5. What this leaves

1. **The stores (15 %) and the term iteration (14 %)** are the next two
   cuts of the pass on the `xs_*` cells, and neither is as cheap as this
   one: a store marks rows for four consumers, and the marks are what the
   next pass reads; coalescing them is a change in order.
2. **#260** is re-aimed at this pass and this path: 28 % of `xs_8_13`, with
   the hash probes dropped from its proposal.
3. **QF_LIA has nothing to find here.**
4. The pass is the slice-6 machinery's; its bounds are what lets QF_LIA and
   QF_AUFLIA close at all. The 28 % is a price, not a waste – the cuts are
   in how it computes, never in what it derives.

## 6. Method notes

* **A toggle total of zero is a result too.** Three cells never reach the
  pass; `callgrind_annotate` prints `.` for their total and the script's
  first parser failed on it. Read `I refs` from the toggle's log when the
  annotate output is empty.
* **Check a callgrind total against the native count before reading a
  share.** The first run of this profile read 4.56 G for a cell that costs
  10 M natively: `xargs -L 1` had handed all eight cells to one invocation,
  and one callgrind run had processed eight files with their names as
  inputs. `prof.sh` now refuses a run whose log does not say `Processing 1
  file`.
* **`cg/lines.py`'s percentages are the file's first total**, which in an
  `--auto=yes` output is not `PROGRAM TOTALS`; read its counts against the
  toggle's total by hand.
* **A nested test is not a test.** The new test was first appended inside
  the body of the one above it and silently did not run; `cargo test
  <name>` printing `running 0 tests` is the sign.

## 7. Artifacts (dev box, gitignored, `outputs/s246/fc/`)

* `prof.sh NAME PATH [args]` – the census, the run, the toggle, one row;
  `cells.txt`, `cells2.txt`, `results{,2}.tsv` – §1's table.
* `s260b_xs813_self.txt` – the toggle's auto-annotated listing (§2).
* `ab/` – the paired cells of §"What landed" (`abargs.py`).
* `ident/` – the identity sweep: `ident2.py` is `ident.py` with `WALL`
  (seconds a run; a capped run is `wall`, never `DIFF`).
* `gates_*.log`, `diff/` – the gates and the differential of §4.
* `../bin/nixie-dacc` (the candidate), `nixie-main-d09e` (`main` at
  `d09e5547`).
