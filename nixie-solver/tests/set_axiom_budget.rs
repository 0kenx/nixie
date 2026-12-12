//! `set_axiom_budget` (`NIXIE_CAPS`): a reduction that would mint more
//! axioms than the budget stops and reports itself incomplete, and the
//! solver mints no more set axioms from then on. The verdict is `Unknown`
//! where it would have been decided on the full reduction – and never a
//! run out of memory, which is what the full reduction did on
//! `MC_LamportMutexTyped.tla` (550 000 axioms a pass, re-minted onto every
//! assertion).
use nixie_solver::{Context, SolverConfig};

fn context_with_budget(budget: usize) -> Context {
    let mut config = SolverConfig::default();
    config.knobs.set_axiom_budget = budget;
    Context::with_config(config)
}

/// The low budget stops before defining both sets. With enough axioms the
/// solver can prove equality. Both contexts must keep their own budget.
#[test]
fn set_axiom_budgets_are_per_context() {
    let script = "(set-logic ALL)\n\
         (declare-fun s () (Set Int))\n\
         (declare-fun t () (Set Int))\n\
         (assert (= s (set.union (set.singleton 1) (set.singleton 2))))\n\
         (assert (= t (set.union (set.singleton 2) (set.singleton 1))))\n\
         (assert (not (= s t)))\n\
         (check-sat)\n";
    let mut low = context_with_budget(10);
    let mut high = context_with_budget(100_000);
    assert_eq!(low.execute_script(script).expect("low budget"), ["unknown"]);
    assert_eq!(high.execute_script(script).expect("high budget"), ["unsat"]);
}
