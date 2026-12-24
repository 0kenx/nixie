# The explicit search: names by rank, records by index, and a lasso search that stops copying

**Date:** 2026-12-24
**Branch:** `perf/tla-search-next`, on `main` at `6ceee477` (0.4.9)
**Engine:** `--engine=explicit`

## The question

After the applications (#327), a profile by instructions is flat: on the
whole of `Syscall.ends` no symbol is above 5 %, and the groups are the
checks kept by their reads (a quarter), values (a quarter), the evaluator
(a sixth). The largest model run whole, `Kernel` (1,297,622 states, 10.7
million edges), is 1.1 T instructions on eight threads, and by a profile
sampled by instructions its last third – the searches for its properties'
lassos, on one thread – is two fifths environments: `Value::clone`,
`drop_glue::<Value>`, `HashMap<Name, Value>::insert` and the table's clone.
The lasso search built an environment for each edge's target and copied
both environments for every leaf it evaluated.

## What landed

- **Names by rank** (`nixie_tla::freeze_order`): once the explicit engine's
  specification is prepared, the names interned so far are ranked by their
  text, and `Name::cmp` compares ranks. The order is the text's before and
  after; a name interned later is compared by its text with every name; under
  `--compat=tlc` the order set for the run stands. `Name::cmp` was 3.7 % of
  `Syscall.ends` whole.
- **A record's fields by index** (`value::Fields`): a flat record keeps the
  place of one field per bucket of its name's hash and finds a field by it
  before a scan; the record's reads are loops over the overlays, two deep at
  most, without the stack budget each read paid. Two overlays of one base are
  compared by their changes alone, and an overlay against its own base –
  `x' = x` after an `EXCEPT` on `x` – by whether each change wrote what was
  there; neither gathers the record.
- **A function read by its key** (`Pairs::get_str`, `Pairs::get_int`): a
  string or an integer key is compared by name or by number as a scan of the
  pairs' keys, not as a value.
- **The lasso search** (`lasso.rs`): the variables a property reads are a
  few names found by a scan, not a set of strings hashed at every
  environment; the product's leaves are evaluated with the two states'
  environments lent to the evaluator and brought back (`Pair`), the last
  eight states' kept; the components' buffers are kept from one
  restriction to the next, their index, low and stack mark told apart by an
  epoch (`Scratch`), and a restriction's allowed states are read off each
  state's mask of the strong-fairness instances it enables.

Spec: `spec/system/tla.md` §3 items 8 and 10, and §4.14.

## A defect on the way

The first Tarjan over the states a restriction allows walked the states it
excluded as well, each a component of its own: the pruned search
disagreed with the restriction search it prunes, and a candidate lasso
that was not fair came out (`unbounded::the_pruned_search_agrees…`,
`tlc_io::a_run_is_reported…`). A profile by instructions did not show it;
the tests did. The walk takes the allowed states now.

## The numbers

Release builds, `perf stat` over the process on the P-cores, one run each;
the outputs the same without their timings.

| | `main` | this | |
|---|---:|---:|---|
| `Kernel`, whole: 1,297,622 states, 8 threads | 1,114 G, 1,028 MB | **920 G**, 1,041 MB | −17.4 % |
| `Syscall.ends`, whole: 41,323 states, 16 properties | 147.6 G | **137.9 G** | −6.6 % |
| `Product.custody`, whole | 41.2 G | **39.7 G** | −3.7 % |
| `Sleeps`, whole | 16.66 G | **16.1 G** | −3.3 % |
| `Tokens`, whole | 0.271 G | 0.269 G | −0.9 % |
| `Product.cfg`, 1 state (the preparation) | 12.80 G | **11.83 G** | −7.6 % |
| `Syscall.ends`, 1 state | 9.77 G | 9.77 G | 0 |

A count varies by two in a thousand from run to run of one binary (the
order of a hashed set of the lasso search, mimalloc's placement): the
differences above are ten to a hundred times that.

On `Kernel` the peak moved from 1,028 to 1,041–1,079 MB over three runs:
the components' buffers are kept for the search where an allocation per
walk was freed after it.

The corpus, 734 configurations at 2,000 states on one thread: **2,748 G →
2,676 G, −2.6 %**; median 0.964, a tenth of the cells under 0.923; the most
any cell loses is 0.08 G (`Syscall.asks`, +4 % of a 2 G cell); every exit
code the same.

Against TLC 2.19 on `Syscall.ends`, whole, one worker each: 2,654 G and
8,353 MB against **138 G and 122 MB**; the study before has the table.

## What was tried and is not there

- **`Reply` for `Asked`** in the reads' lookups: twelve bytes in registers
  for forty-eight on the stack. No difference measured on four cells.
- **A flat table for the positions reached** (`Reach`): 256 MB of positions
  at most, a load for a probe. No gain in instructions; 47 MB more on
  `Kernel`.
- **The product's environments without the constants**, read by the
  evaluator: every constant then cost a miss in the environment and a hit in
  the table, and the small cells lost a percent. The constants are copied
  into each environment, once per state kept.

## What is left

- **The checks kept by their reads** are a quarter of a search: 160 asks for
  16 properties on every step of `Syscall.ends`, ten tests a lookup, each
  asked of the state through a 196 KB table of answers; and 30 misses a step
  that navigate and hash.
- **`Value`'s reference counts**: a ninth of a search in clone and drop.
- **The lasso search** is still a quarter of `Kernel` by instructions; its
  passes are one per temporal assignment and mask, each a walk of the whole
  graph.

## How it was checked

The 161 cells of the corpus over 5 G, outputs identical before and after;
all 734 exit codes the same. The three TLA crates' tests (1,008), four new:
names ordered by rank once frozen; two overlays of one base compared by
their changes; a flat record finding its fields after insertions; a function
read by its key. Clippy, rustfmt, rustdoc, the gates that read sources.
