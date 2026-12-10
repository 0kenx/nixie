//! Relevancy in the search (`SolverConfig::relevancy`): the decision filter,
//! the trichotomy family's recognition, the completion of the assignment and
//! the epoch a memo is dated by.

use super::decide::TrichotomyFamily;
use super::*;

/// The no-op callback `Solver::solve` searches under.
struct Noop;

impl TheoryCallback for Noop {
    fn on_assignment(&mut self, _lit: Lit) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn on_backtrack(&mut self, _level: u32) {}
}

/// A solver under VSIDS in both modes, as the CDCL(T) loop runs it (the
/// default's VMTF bursts are not where relevancy is read).
fn relevancy_solver(mode: u8) -> Solver {
    Solver::with_config(SolverConfig {
        relevancy: mode,
        use_vmtf: false,
        focused_vmtf: false,
        use_chb_branching: false,
        use_lrb_branching: false,
        ..SolverConfig::default()
    })
}

fn lit(v: Var) -> Lit {
    Lit::pos(v)
}

#[test]
fn a_trichotomy_clause_lends_relevance_only_through_its_equality() {
    let mut s = relevancy_solver(2);
    let eq = s.new_var();
    let lt = s.new_var();
    let gt = s.new_var();
    let x = s.new_var();
    s.note_trichotomy(lit(eq), [lit(lt), lit(gt)]);
    // The watchers may reorder a clause: the equality is not first here.
    s.add_clause([lit(lt), lit(gt), lit(eq)]);
    s.add_clause([lit(eq).negate(), lit(x)]);
    s.propagate();
    assert!(
        s.relevant(eq),
        "the second clause is unsatisfied and names it"
    );
    assert!(
        !s.relevant(lt),
        "the equality is unassigned: the trichotomy is a tautology so far"
    );
    assert!(!s.relevant(gt));
    s.trail.new_decision_level();
    s.trail.assign_decision(lit(eq).negate());
    // A clause's two watches are its first candidates; the third literal
    // becomes one when a watch is falsified.  So one strict atom at least
    // is relevant once the equality is false.
    assert!(
        s.relevant(lt) || s.relevant(gt),
        "the equality is false: a strict atom must be decided"
    );
    assert!(s.relevant(lt) && !s.relevant(gt) || s.relevant(gt) && !s.relevant(lt));
    assert!(s.trichotomy_family(&[lit(lt), lit(gt), lit(eq)]).is_some());
    assert_eq!(
        s.trichotomy_family(&[lit(lt), lit(gt), lit(eq)])
            .map(|(_, e)| e),
        Some(lit(eq))
    );
}

#[test]
fn an_exclusion_clause_is_recognized_by_its_two_noted_atoms() {
    let mut s = relevancy_solver(2);
    let eq = s.new_var();
    let lt = s.new_var();
    let gt = s.new_var();
    s.note_trichotomy(lit(eq), [lit(lt), lit(gt)]);
    assert_eq!(
        s.trichotomy_family(&[lit(lt).negate(), lit(eq).negate()]),
        Some((TrichotomyFamily::Exclusion, lit(eq)))
    );
    assert_eq!(
        s.trichotomy_family(&[lit(gt).negate(), lit(eq).negate()])
            .map(|(_, e)| e),
        Some(lit(eq))
    );
}

#[test]
fn a_clause_that_merely_holds_a_noted_equality_is_any_other_clause() {
    let mut s = relevancy_solver(2);
    let eq = s.new_var();
    let lt = s.new_var();
    let gt = s.new_var();
    let y = s.new_var();
    s.note_trichotomy(lit(eq), [lit(lt), lit(gt)]);
    // Three positive literals, one of them the noted equality, but not the
    // two strict atoms: a learned clause, relevant as any other.
    assert!(s.trichotomy_family(&[lit(eq), lit(lt), lit(y)]).is_none());
    // Two negative literals over the noted equality and a stranger.
    assert!(
        s.trichotomy_family(&[lit(eq).negate(), lit(y).negate()])
            .is_none()
    );
    // The strict atoms without the equality.
    assert!(s.trichotomy_family(&[lit(lt), lit(gt), lit(y)]).is_none());
    // Mixed signs.
    assert!(
        s.trichotomy_family(&[lit(eq), lit(lt).negate(), lit(gt)])
            .is_none()
    );
}

#[test]
fn a_variable_whose_clauses_are_satisfied_is_left_to_the_model() {
    // `(a ∨ b) ∧ (¬a ∨ c)`: with `a` decided true, `b` and `c` occur in
    // satisfied clauses only.  Under relevancy they are never decided; the
    // pure-SAT solve completes them (one level each) so the model handed
    // out is total and satisfies every clause.
    for mode in [1u8, 2] {
        let mut s = relevancy_solver(mode);
        let a = s.new_var();
        let b = s.new_var();
        let c = s.new_var();
        s.add_clause([lit(a), lit(b)]);
        s.add_clause([lit(a).negate(), lit(c)]);
        assert_eq!(s.solve(), SolverResult::Sat);
        let m = |v: Var| s.model_value(v) == LBool::True;
        assert!(m(a) || m(b));
        assert!(!m(a) || m(c));
        assert!(!s.phases.relevancy_deferred.is_empty() || m(b) || m(c));
    }
}

#[test]
fn the_completion_gives_each_variable_its_own_level() {
    let mut s = relevancy_solver(1);
    let a = s.new_var();
    let b = s.new_var();
    let c = s.new_var();
    s.trail.new_decision_level();
    s.trail.assign_decision(lit(a));
    assert!(s.complete_assignment(&mut Noop));
    assert_eq!(s.trail.decision_level(), 3);
    assert_eq!(s.trail.level(b), 2);
    assert_eq!(s.trail.level(c), 3);
    assert!(s.trail.is_assigned(b) && s.trail.is_assigned(c));
    assert!(!s.complete_assignment(&mut Noop));
}

#[test]
fn the_epoch_moves_on_a_backtrack_and_on_a_clause() {
    let mut s = relevancy_solver(2);
    let a = s.new_var();
    let b = s.new_var();
    let e0 = s.relevancy_epoch();
    s.add_clause([lit(a), lit(b)]);
    let e1 = s.relevancy_epoch();
    assert!(e1 > e0, "a clause added");
    s.trail.new_decision_level();
    s.trail.assign_decision(lit(a));
    let e2 = s.relevancy_epoch();
    assert_eq!(e2, e1, "an assignment changes nothing");
    s.trail.backtrack_to(0);
    assert!(s.relevancy_epoch() > e2, "a backtrack");
}

#[test]
fn a_deferred_variable_comes_back_when_its_clause_is_unsatisfied_again() {
    let mut s = relevancy_solver(2);
    let a = s.new_var();
    let b = s.new_var();
    s.add_clause([lit(a), lit(b)]);
    s.trail.new_decision_level();
    s.trail.assign_decision(lit(a));
    s.propagate();
    assert!(!s.relevant(b), "the clause is satisfied");
    assert!(!s.relevant_or_defer(b));
    assert!(s.phases.relevancy_deferred.contains(&b));
    assert!(s.pick_among_deferred().is_none());
    s.trail.backtrack_to(0);
    assert_eq!(
        s.pick_among_deferred(),
        Some(b),
        "the clause is unsatisfied again"
    );
    assert!(s.phases.relevancy_deferred.is_empty());
}

#[test]
fn the_search_offers_a_free_variable_only_once_its_clauses_need_it() {
    // Four free variables before a core of four clauses over two.  Their
    // activities start level with the core's, so VSIDS offers them first:
    // relevancy parks each – its clauses, if any, are all satisfied – and
    // the core's variables are what the search decides on.
    let mut s = relevancy_solver(2);
    let free: Vec<Var> = (0..4).map(|_| s.new_var()).collect();
    let a = s.new_var();
    let b = s.new_var();
    s.add_clause([lit(a), lit(b)]);
    s.add_clause([lit(a).negate(), lit(b)]);
    s.add_clause([lit(a), lit(b).negate()]);
    s.add_clause([lit(a).negate(), lit(b).negate()]);
    s.propagate();
    // Offered first: the highest activities.
    for v in &free {
        s.vsids.bump(*v);
    }
    let first = s
        .pick_branch_var()
        .expect("the core has variables to decide");
    assert!(first == a || first == b, "decided {first:?}");
    for v in &free {
        assert!(
            s.phases.relevancy_deferred.contains(v),
            "free variable {v:?} parked"
        );
    }
    // Once the core is decided and propagated the parked variables are all
    // that is left, and a parked variable with no unsatisfied clause stays
    // parked: the heap is dry and nothing is decided.
    s.trail.new_decision_level();
    s.trail.assign_decision(lit(a));
    s.propagate();
    assert!(s.pick_among_deferred().is_none());
}
