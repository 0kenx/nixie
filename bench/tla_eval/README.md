# `bench/tla_eval` – TLA+ semantic parity against TLC

`run_eval_parity.sh` evaluates lowered KerA terms and compares the values
with TLC's (`compare.py`, structurally; `tlc_probe.sh` runs TLC in a private
working directory). Everything else on the front end is checked
structurally; this is the semantic check. The method is in
[`METHODOLOGY.md`](METHODOLOGY.md). Needs `tla2tools.jar` (TLC) and the
sibling checkouts of `agent/memory/guides/corpora.md`.

The benchmarking rules are in [`agent/memory/guides/benchmarking.md`](../../agent/memory/guides/benchmarking.md).
