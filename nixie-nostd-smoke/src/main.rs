//! Runs the solver core as compiled without `std`.
//!
//! ```sh
//! cargo run -p nixie-nostd-smoke
//! ```
//!
//! This binary links `std` (it prints the verdict); the solver underneath is
//! compiled without it: nothing in this crate's dependency graph turns the
//! library crates' `std` feature on, so `nixie-core`, `nixie-math`,
//! `nixie-sat` and `nixie-theories` build as `no_std` + `alloc` too. Without
//! the feature there is no SMT-LIB parser and no environment (`NIXIE_*` knobs
//! all read as unset), so the formula is built through `TermManager`.
//!
//! What must not change is the solving. Linear integer arithmetic with
//! push/pop and uninterpreted functions with congruence closure answer what
//! they answer under `std`; `just verify` runs this so that a `no_std`
//! configuration that merely compiles never passes for one that works.
//!
//! The binary also states the arithmetic of the profile it is built with.
//! An integer that overflows is a panic in every build that ships, the
//! competition binaries alone excepted, and this binary is never one of
//! them (`spec/system/engineering.md` §1.4, ADR 0032).  A debug build
//! unwinds, so the panic is caught and asserted here; a `release` build
//! aborts on the same addition instead, which is the same decision, and
//! `just overflow-gate` reads that setting from the compiler.

use nixie_core::ast::TermManager;
use nixie_solver::{Solver, SolverResult};

fn main() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new();

    // 5 <= x <= 10 is satisfiable; adding x < 5 is not; popping restores.
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let five = tm.mk_int(5);
    let ten = tm.mk_int(10);
    solver.assert(tm.mk_ge(x, five), &mut tm);
    solver.assert(tm.mk_le(x, ten), &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Sat);
    solver.push();
    solver.assert(tm.mk_lt(x, five), &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
    solver.pop();
    assert_eq!(solver.check(&mut tm), SolverResult::Sat);

    // f(f(x)) = x and f(f(f(x))) = x force f(x) = x: f(f(f(x))) is f(x) by
    // the first equation applied to f(x), hence x by the second.
    let int_sort = tm.sorts.int_sort;
    let fx = tm.mk_apply("f", [x], int_sort);
    let ffx = tm.mk_apply("f", [fx], int_sort);
    let fffx = tm.mk_apply("f", [ffx], int_sort);
    solver.push();
    solver.assert(tm.mk_eq(ffx, x), &mut tm);
    solver.assert(tm.mk_eq(fffx, x), &mut tm);
    solver.assert(tm.mk_distinct([fx, x]), &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
    solver.pop();

    // A knob's unset default is the same without an operating system as
    // under it (spec/system/configuration.md §4.3): the lookup answers
    // *unset* here, so `from_env` is the typed default, and the knobs the
    // `no_std` build once answered differently (gate subsumption, the SSR
    // cascade and the pre-search ELS round, all on) are the measured ones.
    let config = nixie_solver::SolverConfig::from_env();
    assert_eq!(config, nixie_solver::SolverConfig::default());
    let knobs = nixie_sat::SatKnobs::from_env();
    assert_eq!(knobs, config.sat_knobs);
    assert!(knobs.gate_subsume && knobs.ssr_binaries && knobs.els_presearch);

    // Where a panic unwinds, the profile's arithmetic is demonstrated rather
    // than stated: an overflowing addition panics, and the panic is caught.
    if cfg!(debug_assertions) {
        let hook = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let max = std::hint::black_box(i64::MAX);
        let wrapped = std::panic::catch_unwind(move || max + 1).is_ok();
        std::panic::set_hook(hook);
        assert!(
            !wrapped,
            "an integer that overflows must panic in this build, never wrap (ADR 0032)"
        );
    }

    println!(
        "no_std solver: LIA push/pop and EUF congruence answer as under std; \
         integer overflow is a panic in every build that ships (ADR 0032)"
    );
}
