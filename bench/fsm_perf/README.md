# `bench/fsm_perf` – FSM synthesis, Nixie against Z3

Paired finite-state-machine synthesis instances (`gen.py`: Nixie's `fsm`
commands against Z3's eager layered encoding) run at deterministic
instruction counts by `run.sh [instance-dir] [nixie-binary]`. Measures the
explained user propagator's FSM constraints (`spec/system/theories.md`
§14) against the reference encoding; verdicts must agree. Needs the `nixie`
binary and `z3` on `PATH`; no external corpus.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
