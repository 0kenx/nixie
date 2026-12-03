# Study – the Dutertre derive after a disequality

**Study** – 2026-12-03.  The inputs are the `QF_UFIDL` family of the
in-repo SMT-LIB extract (a 42-cell stride sample, 20 s cap, 3 jobs, one
P-core per job), `QF_IDL` as the control (41 cells: the channel is armed
for `QF_UFIDL` alone), the 25 SMT probe cells of
`bench/perf_gate/smt_probe_ab.sh`, the `nixie-solver` and `nixie-theories`
test suites.  Measured at `ac84e1f6` (`main`) and at the candidate, both
`cargo build --profile perf -p nixie-cli`; user-mode instructions under
`perf stat` on one core.

## Question

The #120 study left one measured, unlanded step: skip
`derive_arith_bound_propagations` after a *negative* equality – which
changes no arithmetic state – instead of re-deriving what the last
derivation did.  On the base that was bit-identical in counters and 5 %
cheaper on `QF_UFIDL/pete2/vlsat3_f30`.  Does it hold on a wider
`QF_UFIDL` gate?

## What landed

`TheoryManager::on_assignment` runs the derive after an arithmetic
assertion only when the assertion could have moved arithmetic state: a
positive assertion of any comparison, or a negative one of an order atom.
A negative equality is taken by the EUF solver (`assert_diseq`) and
nothing else – no bound, no row – so the bounds the derive reads are those
it read at the last call, and the derivation would repeat it.

## The measurements

* `QF_UFIDL` 42 cells: no verdict mismatch, instruction geomean
  **0.9669**; one cell won (`c8n_i`: a 20 s timeout before, `unsat` at
  201 G now).  `QF_IDL` control: 1.0003.
* Probe cells: 25 of 25 counter-identical, geomean 0.9983;
  `vlsat3_f30` 3.17 G → 2.99 G (0.945), `vlsat3_c60` 1.0002.
* 4 800 tests of both suites green (the known load timeouts aside);
  `just verify` green.

## Artifacts

* None kept.
