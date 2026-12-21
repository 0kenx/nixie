//! `tests`: tests for `conflict_clause`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::array_theory::ArrayTheory;
use crate::solver::theory_manager::DerivedReasons;
use crate::solver::theory_manager::{Accounting, AtomTables, Round, TheoryHandles};
use crate::solver::types::{Constraint, ParsedArithConstraint, Statistics, TheoryMode};
use nixie_core::ast::TermManager;
use nixie_sat::Var;
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;

/// Every borrow a [`TheoryManager`] needs, owned by the test so the manager
/// can be built inline.
struct Fixture {
    terms: TermManager,
    euf: EufSolver,
    arith: ArithSolver,
    bv: BvSolver,
    diff: nixie_theories::DiffLogicSolver,
    registered_theories: Vec<Box<dyn nixie_theories::Theory>>,
    array_theory: ArrayTheory,
    bv_terms: FxHashSet<TermId>,
    ite_result_terms: FxHashSet<TermId>,
    var_to_constraint: FxHashMap<Var, Constraint>,
    var_to_parsed_arith: FxHashMap<Var, ParsedArithConstraint>,
    aprop_reason_to_var: std::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
    term_to_var: FxHashMap<TermId, Var>,
    var_to_term: Vec<TermId>,
    numarg_proxies: FxHashMap<TermId, TermId>,
    interface_const_pins: FxHashMap<TermId, num_rational::Rational64>,
    derived_reasons: DerivedReasons,
    statistics: Statistics,
}

impl Fixture {
    fn new() -> Self {
        Self {
            terms: TermManager::new(),
            euf: EufSolver::new(),
            arith: ArithSolver::lra(),
            bv: BvSolver::new(),
            diff: nixie_theories::DiffLogicSolver::new(true),
            registered_theories: Vec::new(),
            array_theory: ArrayTheory::new(),
            bv_terms: FxHashSet::default(),
            ite_result_terms: FxHashSet::default(),
            var_to_constraint: FxHashMap::default(),
            var_to_parsed_arith: FxHashMap::default(),
            aprop_reason_to_var: std::cell::RefCell::new((usize::MAX, FxHashMap::default())),
            term_to_var: FxHashMap::default(),
            var_to_term: Vec::new(),
            numarg_proxies: FxHashMap::default(),
            interface_const_pins: FxHashMap::default(),
            derived_reasons: DerivedReasons::default(),
            statistics: Statistics::new(),
        }
    }

    fn manager(&mut self) -> TheoryManager<'_> {
        let zero_term = self.terms.mk_int(0);
        TheoryManager::new(
            &self.terms,
            TheoryHandles {
                euf: &mut self.euf,
                arith: &mut self.arith,
                bv: &mut self.bv,
                diff: &mut self.diff,
                registered_theories: &mut self.registered_theories,
                array_theory: &mut self.array_theory,
            },
            AtomTables {
                bv_terms: &self.bv_terms,
                var_to_constraint: &self.var_to_constraint,
                var_to_parsed_arith: &self.var_to_parsed_arith,
                aprop_reason_to_var: &self.aprop_reason_to_var,
                term_to_var: &self.term_to_var,
                var_to_term: &self.var_to_term,
                numarg_proxies: &self.numarg_proxies,
                interface_const_pins: &self.interface_const_pins,
                zero_term,
                ite_result_terms: &self.ite_result_terms,
                boolean_encodings: None,
                has_injective_distinct: false,
                injective_specs: &[],
            },
            Round {
                theory_mode: TheoryMode::Eager,
                knobs: crate::knobs::SolverKnobs::default(),
                max_conflicts: 0,
                max_bv_embedded_checks: 0,
                has_array_ops: false,
                limits: None,
                logic: Some("QF_UFIDL"),
                pure_dl: false,
                sparse_dl: true,
                // No set or bag terms: the issue-#50 propagations unarmed.
                has_set_or_bag_terms: false,
                record_lemmas: false,
            },
            Accounting {
                statistics: &mut self.statistics,
                derived_reasons: &mut self.derived_reasons,
            },
        )
    }
}

/// With nothing assigned there is no literal to blame, so the "negate the
/// whole assignment" fallback has no clause to offer.  It must say so
/// (`None`) rather than hand back the empty clause.
#[test]
fn full_assignment_fallback_is_none_when_nothing_is_assigned() {
    let mut fixture = Fixture::new();
    let manager = fixture.manager();

    assert!(
        manager.sat.assigned_level.iter().all(|&l| l == 0),
        "fixture precondition: a fresh manager has seen no assignment"
    );
    assert_eq!(
        manager.full_assignment_conflict_clause(),
        None,
        "the negation of an empty assignment is the empty clause, which \
             claims an unconditional refutation; the fallback must decline"
    );
}

/// Control for the test above: with an assignment on the table the fallback
/// is a real (if maximally imprecise) lemma, and every literal in it is
/// false under that assignment.
#[test]
fn full_assignment_fallback_negates_the_assignment_when_there_is_one() {
    let mut fixture = Fixture::new();
    let mut manager = fixture.manager();

    let true_var = Var::new(0);
    let false_var = Var::new(1);
    manager.set_assigned_level(true_var, 0);
    manager.set_assigned_polarity(true_var, true);
    manager.set_assigned_level(false_var, 0);
    manager.set_assigned_polarity(false_var, false);

    let clause = manager
        .full_assignment_conflict_clause()
        .expect("a non-empty assignment always yields a clause");
    // Ordered by variable index, and each literal is the *false* one.
    assert_eq!(
        clause.as_slice(),
        &[Lit::neg(true_var), Lit::pos(false_var)]
    );
}

/// A reason term that names no SAT variable, no recorded explanation and no
/// registered tautology cannot be justified.  In a debug build the net fires
/// before anything can be emitted – that is what the `debug_assert!`s are
/// for, and this pins that they are still armed.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "has no SAT variable")]
fn an_unjustifiable_reason_trips_the_debug_net() {
    let mut fixture = Fixture::new();
    let orphan = fixture
        .terms
        .mk_var("orphan", fixture.terms.sorts.bool_sort);
    let mut manager = fixture.manager();
    let _ = manager.conflict_from_terms(&[orphan]);
}

/// The release-build half of the test above, and the one that matters for
/// soundness: with the `debug_assert!`s compiled out, an unjustifiable
/// conflict must **abort** – flagging `unjustified_conflict` so the owning
/// solver answers `Unknown` – and must never reach the SAT core as a clause,
/// least of all as the empty one.
#[cfg(not(debug_assertions))]
#[test]
fn an_unjustifiable_conflict_aborts_instead_of_refuting() {
    use nixie_sat::TheoryCheckResult;

    let mut fixture = Fixture::new();
    let orphan = fixture
        .terms
        .mk_var("orphan", fixture.terms.sorts.bool_sort);
    let mut manager = fixture.manager();

    let result = manager.conflict_from_terms(&[orphan]);
    assert!(
        matches!(result, TheoryCheckResult::Sat),
        "an unjustifiable conflict must be dropped, not turned into a lemma"
    );
    assert!(
        manager.unjustified_conflict(),
        "dropping the conflict must be recorded, or the solver would trust \
             the resulting `Sat`"
    );
}

/// A theory that reports a refutation blaming *nothing* is the same defect
/// arriving from the other side: the clause built from an empty reason set
/// is the empty clause.  It must be declined, not emitted.
#[cfg(not(debug_assertions))]
#[test]
fn an_empty_reason_set_is_declined() {
    let mut fixture = Fixture::new();
    let manager = fixture.manager();
    assert_eq!(manager.terms_to_conflict_clause(&[]), None);
}

/// Debug-build counterpart of the test above.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "empty reason set")]
fn an_empty_reason_set_trips_the_debug_net() {
    let mut fixture = Fixture::new();
    let manager = fixture.manager();
    let _ = manager.terms_to_conflict_clause(&[]);
}
