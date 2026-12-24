# The 25 QF_NIA cells: four ways the nonlinear stack says `unknown`, and one of them was a loop

Measured 2026-12-24, `main` at `22ec8646` (nixie 0.4.9) and the tree
that lands with this record.

## 0. What yesterday's study said, and what was wrong with it

[The 76 cells at 60 s](2026-12-24-the-76-cells-at-60s-under-ten-seeds.md)
found that of the 66 cells no arm decided, 338 of 726 runs are the solver's
own `unknown` at a median of 0.7 s, and wrote: "the arithmetic declines
bilinear integer products at the door with `(:reason-unknown incomplete)`.
A completeness gap, not a cap issue." The last sentence is right. The
mechanism is not: nothing is declined at the door. Every one of these cells
runs a four-stage nonlinear pipeline - a model-based search, a DPLL case
splitter over the Boolean structure, a symbol gate, and a Tseitin dispatch
into the real engine, each stage falling through to the next on `None` -
and `(:reason-unknown incomplete)` is the context's default text for any
`unknown` that no stage explained (`published.rs`, `reason_unknown_info`).
The stages explain themselves under
`RUST_LOG=nixie_theories::nlsat=debug` (`nl_trace!`); nobody had looked.

## 1. The 22 that answer `unknown`, by the stage that had them last

At a 20 s cap, 22 of the 25 answer `unknown` in 0.02-5.5 s and 3 run to the
cap. The 22, by the last stage to touch the goal:

| class | cells | last stage | the trace |
|---|---|---|---|
| A | 9 | splitter finishes, some leaves undecided | `dpll: done after N frames: all_refuted=false undecided_leaves=K` |
| B | 3 | splitter's 2,000-frame budget exhausted | `dpll: budget exhausted after 2000 frames (undecided_leaves=0)` |
| C | 7 | symbol gate | `bail: N arith symbols > CAD_MAX_SYMBOLS`, N from 224 to 2,976 |
| D | 3 | Tseitin dispatch's engine | `cnf dispatch: solve -> Unknown (decisions=9 conflicts=0 ... bb nodes=0)` |

(A: Stroeder_15__ChenFlur…, LinkedList.jar-obl-10, the four
`From_T2__ex36` cells, polyrank2, slayer-3-new, juHashMapCreateIsEmpty. B:
aproveSMT642326…, aproveSMT8614527…, From_T2__n-12. C: the two
juLinkedListCreateAddAllAt cells, Test6.jar-obl-13, apchild-accepted, n-5,
geo1-ll, ps4-ll. D: aproveSMT6898324571769686213, Round3.jar-obl-8, and
Stroeder_15__NO_23 after its splitter fell through.) After every one of
these the CDCL(T) fallback is handed the goal and answers `unknown` at once
with zero conflicts and no enqueue above level 0 - it starts no search at
all (§6).

**A, the leaves.** Each undecided leaf is a conjunction of 28-92 atoms the
real engine (`NiaSolver` over `NlsatSolver`) cannot close. With the engine's
counters printed at the leaf (a scratch build), two failures that look
alike in the verdict:

- Stroeder_15__NO_23, every undecided leaf: `Unknown atoms=28
  resample_left=365 greedy=36 bb(nodes=0 depth=0)`. The engine is a
  *sampling* search: it picks a rational value for a variable from its
  feasible region, and when a later constraint fails it resamples a variable
  from the blame set (`resample_previous_arith`, at most six retries per
  frame). Here it escaped greedily 36 times, the trail of blamable frames
  ran dry, and it stopped - **with 365 of its 400 resamples unspent**. A
  schedule that stops, not a budget.
- LinkedList.jar-obl-10, every undecided leaf: `Unknown atoms=54
  resample_left=0 greedy=401`. The same search, spending all 400.

In both, `bb nodes=0`: the integer branch-and-bound never runs, because the
real relaxation's own model search gives up before producing a model to
branch on. The splitter refuted 30 of 31 leaves on the Stroeder cell and
lost the goal to the 31st.

**B, the budget.** Three cells exhaust the splitter's 2,000 frames with
*every explored leaf refuted* - the shape of a goal one frame short of
`unsat`. It was not. See §2: a loop.

**C, the gate.** Seven are pure conjunctions (no Boolean structure, so the
splitter is never entered) of 224-2,976 arithmetic symbols - AProVE and
T2 termination goals with up to 5,746 products over 3,036 variables. The
gate (`CAD_MAX_SYMBOLS = 150`, measured on the parity corpus) is the last
stage before the conjunction core, and they never reach it.

**D, the Tseitin dispatch.** Goals within the gate, handed to the engine
whole once the splitter (if they had structure) fell through. Where the splitter's leaves carry 28-92 atoms, the dispatch
hands it 227 at once, every template's atoms at their polarities, with no
Gaussian simplification; the engine picks nine values, cannot repair the
tenth, and returns `Unknown` with no conflict and no branch-and-bound node.

## 2. Class B was a loop, and every goal with a disequality paid it

`aproveSMT6423264120294870431.smt2` (`:status sat`) is one conjunction of
474 atoms whose last conjunct is `(not (and (= (* a₃ a₂) 0) … ))` - a
35-way disjunction of disequalities. The splitter takes the `not`, then the
`and`, and pushes 35 alternatives, each with a disequality `(not (= p 0))`
in it. There `has_boolean_structure` (`nlsat.rs`) counted `not` over an
`Eq` as structure **whatever the sort of its sides** - against its own
comment, which says a `not` over an arithmetic comparison is a native leaf -
so the splitter chose the disequality as the next thing to split, and
`split_assertion`'s arm for a negated arithmetic equality returned **the
same term as its only alternative**. The frame was re-pushed unchanged. Two
thousand times. Then the budget ran out, the driver returned `None`, and
the goal fell through to the Tseitin dispatch - about 2.6 ms a frame, five
seconds, and not one real case explored.

With the budget lifted to 200,000 in a scratch build the same goal burns
all 200,000 frames in 65 s. `¬(distinct a b c)` over integers had the same
two defects: counted as structure, split into itself.

**The fix.** The classifier follows the sort under the `not` - `¬(a = b)`
over Booleans and a `distinct` of more than two terms are splits; `¬(a = b)`
and `¬(distinct a b)` over arithmetic are leaves - and `split_assertion`
splits `¬(distinct a₁ … aₙ)` over arithmetic into its n(n−1)/2 pairwise
equalities. The arm that repeated a negated comparison is gone, and a debug
assertion in the loop holds every arm to it: an alternative that holds the
split term itself is a frame that re-pushes itself.

**Measured with it.** The pinned sample, both arms today, 10 s cap: 189
solved, 189 agreeing with z3, 0 disagreeing, 81 at the cap - on both. One
verdict moves, `unknown` to `timeout` on the 35-way cell, undecided either
way. Of the 25, none is decided that was not; the cells that reached the
loop now reach the conjunction core instead: `From_T2__n-12` from 0.08 s to
8.7 s of real search on its 21 disjunctions, `aproveSMT642326…` from 5.5 s
to 13.9 s, both still `unknown`. A toy shows the shape at two variables:
`x·y = 6 ∧ x, y ≥ 2 ∧ x ≠ y ∧ x + y ≠ 5` (unsat) span 2,000 frames in
0.87 s and is `unknown` before and after.

**Tests.** The classifier on eight terms, four leaves and four splits. The
driver on a case whose disequality rides through every branch: `None`
before, `Some(Unsat)` in four frames now. The driver on `¬(distinct x y z)`
against three inequalities: `None` before (and the guard fires under the
mutation), `Some(Unsat)` in three alternatives now. Two through the solver
(`nixie-solver/tests/nia_disjunctive_dispatch.rs`). Two mutations, each
caught by exactly the tests written for it.

## 3. The levers, and why none of them is the answer

A scratch build reading the three constants from the environment, each
lever alone and all three together, on the 25 cells at 60 s:

| arm | decided | unknown | timeout |
|---|---|---|---|
| defaults | 0 | 23 | 2 |
| `DPLL_CASE_BUDGET = 200,000` | 0 | 22 | 3 |
| `DPLL_LEAF_RESAMPLE_BUDGET = 20,000` | 0 | 22 | 3 |
| `CAD_MAX_SYMBOLS = 5,000` | 0 | 23 | 2 |
| frames + resamples | 0 | 21 | 4 |
| all three | 0 | 21 | 4 |

No budget decides a cell. The frames lever only lengthens the loop (§2);
the resample lever is spent on leaves whose trail runs dry with budget in
hand; the gate lever admits conjunctions the core cannot search. z3 decides
all 25 within the sample's cap.

## 4. What is actually missing

Not time, not a budget, not the gate: a complete decision procedure for
small nonlinear-integer conjunctions. The core is a sampler with
blame-directed resampling and an integer branch-and-bound that only runs once
the sampler produces a model. Two variables suffice to stop it:

- `x·y = 9 ∧ x ≥ 2 ∧ y ≥ 2 ∧ x ≠ 3` - `unsat` (x is 3 or 9, and 9 leaves
  y = 1) - `unknown`, both builds.
- `x·y = 6 ∧ x ≥ 2 ∧ y ≥ 2 ∧ x ≠ y ∧ x + y ≠ 5` - `unsat` - `unknown`.

Neither reaches the finite-domain stage, which wants bounds on every
variable; `x·y = 9 ∧ x, y ≥ 2` bounds both implicitly (x ≤ 9/2). The
stage's boxes (`GroundProblem::boxes`) come from direct bound atoms alone,
with no propagation, and nothing in the pipeline derives a bound from a
product.

The CDCL(T) fallback's instant `unknown` is not a defect but a rule:
`encode.rs` leaves a product it cannot linearize as a free Boolean, and the
honesty gate (`check.rs`, `arith_atoms_need_theory`) answers `unknown` at
the root rather than let the SAT layer guess the atom's truth - a spurious
`sat` or `unsat` otherwise (upstream v0.3.3's rule). CDCL(T) has no
nonlinear theory. The path that has one is the relaxation engine behind
`NIXIE_NIA_CDCL`, off by default, which decided none of the 25 (§1) and,
switched on, none of the three toys of this section either.

## 5. What this does not do

- It decides none of the 25. It stops a loop that every goal with an
  arithmetic disequality at its top level was paying.
- Why the relaxation engine (`NIXIE_NIA_CDCL`, `nla_relax.rs` over
  `arithmetic/nla`) cannot close the toys, and why it is off by default: it
  is the only CDCL path with a nonlinear theory, and it was measured only by
  its verdicts here.
- The conjunction core's model of a leaf is a greedy sample with six
  retries per frame; whether a different retry schedule or a bound from the
  product would close the Stroeder leaves is untested.
- The time figures in §2 are single runs on a box at load 70-80, and the
  sample's two arms overlapped my own test builds: `DTP_k2_n35_c210_s14`
  read 0.10 s to 7.27 s there and is a QF_IDL cell (0.19 s against 0.12 s
  alone). Verdicts are the differential's word; times are for the shape.
