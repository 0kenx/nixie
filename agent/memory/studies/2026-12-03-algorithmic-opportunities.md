# Study · Four algorithmic performance opportunities

On 2026-12-03 the tracker had 31 open issues. I compared their titles and bodies with the source at `09e7adb5`. The results below come from temporary Rust prototypes built against that revision. The SMT probes used `Context::execute_script` with default settings. The CP probe called the public proof checker. The counts and verdicts cover the specified families. A production corpus comparison is still open. [Issue tracker](https://github.com/0kenx/nixie/issues)

## 1. Use existing exact bounds for wide integer literals

For each new integer literal outside `i64`, the encoder creates strict order rows against previously seen literals, up to a 256-literal cap. The arithmetic manager already pins each such column to its exact value when asserting its row and when replaying it into the simplex. With those pins in place, removing the pairwise emitter takes the number of auxiliary order rows from quadratic to zero. Removing its now-unused literal list would also eliminate a linear membership scan per registration. [Pair emission](../../../nixie-solver/src/solver/arith_axioms.rs) · [Exact pinning](../../../nixie-solver/src/solver/theory_manager/combine.rs) · [Column registration](../../../nixie-solver/src/solver/encode/arith.rs)

Declare one integer `x`, assert `x < 2^64 + i` separately for each `i = 0 … n−1` using decimal literals, then check satisfiability. Both variants returned `sat` with zero decisions and conflicts.

| Distinct literals | Current propagations | Without pair rows |
|---:|---:|---:|
| 8 | 36 | 8 |
| 16 | 136 | 16 |
| 32 | 528 | 32 |

A second comparison used positive and negative wide literals, related integer variables and push/pop. Both builds agreed with Z3 on all 96 check results. Before removing the emitter, exercise mixed arithmetic and proof replay, where a consumer might have relied on the explicit unit rows. Issue #118 concerns equalities inferred between interface terms from difference constraints.

## 2. Verify deficient value sets in all-different proofs

The independent CP lemma checker enumerates tuples from the remaining domains. For an all-different constraint on eight variables with the same seven values, it can try all 7⁸ tuples. A short certificate names a subset of variables. The checker reads their domains under the premises and negated conclusion, forms their value union, and verifies that the union has fewer elements than the subset has variables. This is Hall's condition. Issue #108 improves the propagator's matching algorithm and explicitly preserves the independent checker. [Proof checker](../../../nixie-theories/src/cp/proof.rs) · [Issue #108](https://github.com/0kenx/nixie/issues/108)

The prototype tries the whole all-different constraint as the subset, then falls through to the existing checker if the count proves nothing. With seven variables and six values, checking a conflict used **337 work units**, down from **1,991,383**. With eight variables and seven values, it used **505** and the current checker exhausted the supplied **5,000,000**. Both agreed with independent distinct-assignment enumeration on 512 seeded small cases. For a general subset certificate, verify membership in the original constraint and charge its work against the proof budget. For E surviving domain entries and D distinct values, the prototype's ordered-set union costs O(E log(D+1)) after domain restriction. The checker's existing domain-restriction cost still applies.

## 3. Count distinct integer literals directly in set cardinality

For each element, the cardinality encoder compares it with every earlier element to prevent counting aliases twice. When the list contains only integer literals, hash-consed literal IDs identify equal values. De-duplicate those IDs and sum one membership indicator per distinct literal. This changes guard construction from O(n²) to expected O(n) per set. Preserve the original element-list identity for the slack variable and retain the generic path for symbolic elements. [Cap and counting equation](../../../nixie-solver/src/solver/set_theory/cardinality.rs)

Declare an opaque `s : (Set Int)` and assert, in one conjunction, that `0 … n−1` belong to `s` and `(set.card s) < n`. At n = 24 both builds returned `unsat` with identical search counters. At **25 and 32**, the current build returned **`unknown`** and the literal-only prototype returned **`unsat`**. Raising only the existing count cap to 64 also recovered both refutations. A symbolic control with two equal members and cardinality one remained `sat`. The satisfiable sibling with exactly n elements exceeded the 28-second development-build limit on the prototype at 24, 25 and 32. The measured gain is in constructing the count and recovering refutations.

## 4. Index FSM product edges by the symbol they consume

For a word of length L and T declared transitions, both the product builder and its independent statement checker scan every transition at every position for epsilon and symbol matches. The builder can bucket transitions by label in declaration order. The checker can independently bucket word positions by symbol and iterate the original transitions. Each side then spends expected O(T + L + M) on candidate edge visits, where M includes the matching transition occurrences and all epsilon occurrences. Vertex creation, edge deduplication and the checker's final sort retain their costs. Issue #107 concerns cut explanations after construction. [Builder and checker](../../../nixie-theories/src/fsm/mod.rs) · [Issue #107](https://github.com/0kenx/nixie/issues/107)

Use two states, one transition from state 0 to state 1 per alphabet symbol, no epsilons, and a word consisting entirely of symbol zero. With L = T = 2,048, the two current loops together make **16,781,312 label tests**, derived from the source, for **2,048 product edges**. Median end-to-end development-build time over three paired runs pinned to one CPU fell from **76.4 ms to 20.6 ms**. Both versions used zero decisions and three propagations. Eight controls covered empty words, epsilon steps, duplicate edges, constant-false guards and both query polarities. The opportunity is largest when few transitions match each position.
