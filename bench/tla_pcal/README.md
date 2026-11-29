# `bench/tla_pcal` – PlusCal translation parity

`run_parity.sh` compares `nixie_tla_syntax::pcal`, the PlusCal translator,
with `pcal.trans` of tla2tools, on the modules of `models.txt`, in four
comparisons of increasing strength. The method is in
[`METHODOLOGY.md`](METHODOLOGY.md). Needs `tla2tools.jar`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
