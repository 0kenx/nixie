//! Order cycles through an application-valued read point are found by the
//! difference engine at assignment time under `NIXIE_DL_ANY_ENDPOINT`
//! (#147, #158): two store chains over `Int` indices, read at `sk(L, R)`
//! and asserted different (`bench/store_chain/gen.py 16 base sat`).  On the
//! default path each `i_a ≠ i_b` becomes `<` or `>`, the search commits
//! orders freely, and a cycle through `sk(L, R)` is found only by the LP
//! solve at the final check: 1,045 conflicts for 290,135 decisions.  Under
//! the knob the sparse engine takes the application as an endpoint and
//! refutes the cycle when it closes.

use nixie_solver::{Context, SolverConfig, SolverKnobs};

const GOAL: &str = include_str!("fixtures/store-chain-base-sat-16.smt2");

fn solve(knob: bool) -> (Vec<String>, u64, u64) {
    let mut context = Context::with_config(SolverConfig {
        knobs: SolverKnobs {
            dl_any_endpoint: knob,
            ..Default::default()
        },
        ..SolverConfig::default()
    });
    let out = context
        .execute_script(GOAL)
        .expect("the store chain should parse and run");
    let stats = context.stats();
    (out, stats.conflicts, stats.decisions)
}

#[test]
fn an_order_cycle_through_the_read_point_is_refuted_when_it_closes() {
    let (out, conflicts, decisions) = solve(true);
    assert!(out.iter().any(|l| l.trim() == "sat"), "{out:?}");
    assert!(
        decisions < 150_000,
        "decisions {decisions}, conflicts {conflicts}"
    );
    assert!(conflicts < 900, "conflicts {conflicts}");
}

#[test]
fn the_default_path_is_unchanged() {
    let (out, conflicts, decisions) = solve(false);
    assert!(out.iter().any(|l| l.trim() == "sat"), "{out:?}");
    assert_eq!(conflicts, 1_045, "the knob is off by default");
    assert_eq!(decisions, 290_135);
}
