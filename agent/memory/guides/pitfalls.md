> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Pitfalls

Each entry: the symptom, the cause, the fix. Run the examples as written.

## Results

**`unknown` right away.** The cause is almost never "no logic declared":
`ALL` is a valid setting. Ask the solver – `(get-info :reason-unknown)`
after the check – and read the answer: `incomplete` for a fragment the
solver does not decide (a sequence with a symbolic length, many `QF_S`,
`QF_FP` and `QF_NRA` goals today), a budget for a limit. Set the logic when
you know it: it lets the solver reject a formula outside it and select the
engines from what the formula needs.

**`(error "unsupported: asserted formula violates the declared logic …")`.**
A closed logic is a contract: `(set-logic QF_LIA)` with a `sin` atom is an
error at `assert`, not a problem solved in a wider language. Use the logic
the formula needs, or `ALL`.

**`delta-sat` instead of `sat`.** The transcendental engine answers
δ-satisfiability; `delta-sat` is its spelling of a witness within δ of the
formula, and `unsat` is exact. `(set-option :delta d)` sets δ.

**A model you cannot read back.** The model, core and proof belong to the
check that produced them: `assert`, `push`, `pop`, `reset` and every
settings change invalidate them. Read what you need before changing
anything, or `check` again (an unchanged goal is a cached verdict).

**`(error "No unsat core available")` / `unsat assumptions are only
available after an unsat check-sat-assuming`.** These results exist only
after the refutation that produced them; `get-model` only after `sat`.

**`unsupported (command minimize)`.** `minimize`, `maximize`, `assert-soft`
and `get-objectives` are not SMT-LIB commands the solver executes.
Optimization over SMT formulas is `nixie_solver::optimization::Optimizer`
from Rust, the REST server's `/optimize` and the wasm `optimize` module;
MaxSAT is `nixie --maxsat file.wcnf`.

**A parse error on `implies`.** The Boolean connective is `=>` (or `=>`'s
ASCII spelling); `implies` is not a function symbol.

**A parse error on a datatype declaration.** Every constructor, a nullary
one included, goes in its own parentheses:
`(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))`.
Parametric datatypes (`par`) are not accepted.

**A parse error on `:pattern`.** Trigger annotations do not parse at the
moment (`unknown constant or symbol` for the bound variable); quantified
formulas are handled by the solver's own trigger inference and by MBQI.
See [`quantifiers.md`](quantifiers.md).

## The Rust API

**"cannot borrow `tm` as mutable more than once at a time".** `mk_*` takes
`&mut self`; `tm.mk_gt(x, tm.mk_int(5))` is two mutable borrows. Bind the
arguments first: `let five = tm.mk_int(5); tm.mk_gt(x, five)`.

**A term from another `TermManager`.** A `TermId` is a handle into the
manager that made it. One manager per session; never mix.

**`Solver::check` takes `&mut TermManager`.** The solver interns the terms
it needs (definitions, instantiations, model values) in the same manager.

**Environment variables read too late.** `NIXIE_*` knobs are read from a
snapshot taken at the first lookup; set them before the first solve of the
process. The registry is [`environment.md`](environment.md).

## Limits and time

**`:timeout` never fires on wasm.** The wasm target has no clock and
`nixie-time` is frozen there; bound the search with `(set-option
:max-conflicts N)` or terminate the worker. Reported durations read zero
on that target.

**A wall-clock timeout is not reproducible.** A run cut by the clock is a
different run from one cut by a conflict budget; use the budget when you
need the same answer twice.

## Performance

**A wide bit-vector multiplication.** The circuit is quadratic in the
width; a 64-bit `bvmul` chained through equalities is a hard goal. Give
the solver what it can rewrite with (`bvand` with constants, equalities to
constants) and measure before assuming.

**`distinct` over very many terms.** The encoding is quadratic in the term
count; a `distinct` over thousands of terms is a memory problem before it
is a search problem.

**Quantifiers without a finite range.** A universal quantifier over the
integers is instantiated from the model's ground terms; a body with no
ground instance to anchor on converges slowly or not at all (`unknown`).

**Measuring a change by wall-clock.** A change to the search cannot be
judged by one timed run; follow [`benchmarking.md`](benchmarking.md) and
[`spec/system/measurement.md`](../../../spec/system/measurement.md).
