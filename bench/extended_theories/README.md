# `bench/extended_theories` – a small in-repo corpus for the extended theories

Nine logic directories (`AUFLIA`, `AUFLIRA`, `QF_ABV`, `QF_ALIA`,
`QF_AUFBV`, `QF_NIA_ext`, `QF_NIRA`, `UFLIA`, `UFLRA`) of a few `.smt2`
files each: hand-written goals for the theories the SMT-LIB sample covers
thinly (arrays with arithmetic and uninterpreted functions, nonlinear
integer and real arithmetic). No harness of its own: run the solver over a
directory (`cargo run -p nixie-cli -- bench/extended_theories/QF_NIA_ext`)
and read the verdicts; a wrong one is a finding under
`spec/system/verification.md` §2.1. No external corpus is needed.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
