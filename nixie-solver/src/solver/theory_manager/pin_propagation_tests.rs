//! The conflict an already-assigned arrangement atom meets when a bound
//! decides it the other way (the parent module's
//! `derive_bound_propagations`): its clause carries every atom the decision
//! rests on, the other witness's bound included.

use super::super::array_theory::ArrayTheory;
use super::*;
use crate::solver::types::{ArithConstraintType, Constraint, ParsedArithConstraint, Statistics};
use nixie_core::ast::{TermId, TermManager};
use nixie_sat::{Lit, TheoryCallback, TheoryCheckResult, Var};
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;

/// Scratch state a bare [`TheoryManager`] borrows, over a set-bearing
/// problem: the issue-#50 order-atom propagations are armed.
#[derive(Default)]
struct Scratch {
    euf: EufSolver,
    arith: ArithSolver,
    bv: BvSolver,
    diff: nixie_theories::DiffLogicSolver,
    registered: Vec<Box<dyn nixie_theories::Theory>>,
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

impl Scratch {
    fn manager<'a>(&'a mut self, tm: &'a TermManager, zero_term: TermId) -> TheoryManager<'a> {
        TheoryManager::new(
            tm,
            TheoryHandles {
                euf: &mut self.euf,
                arith: &mut self.arith,
                bv: &mut self.bv,
                diff: &mut self.diff,
                registered_theories: &mut self.registered,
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
                theory_mode: TheoryMode::Lazy,
                knobs: crate::knobs::SolverKnobs::default(),
                max_conflicts: 0,
                max_bv_embedded_checks: 0,
                has_array_ops: false,
                limits: None,
                logic: Some("ALL"),
                pure_dl: false,
                sparse_dl: false,
                has_set_or_bag_terms: true,
                record_lemmas: false,
            },
            Accounting {
                statistics: &mut self.statistics,
                derived_reasons: &mut self.derived_reasons,
            },
        )
    }
}

fn parsed(
    terms: Vec<(TermId, Rational64)>,
    constant: i64,
    constraint_type: ArithConstraintType,
    reason_term: TermId,
) -> ParsedArithConstraint {
    ParsedArithConstraint {
        terms: SmallVec::from_vec(terms),
        constant: Rational64::from_integer(constant),
        constraint_type,
        reason_term,
        eq_placeholder: false,
    }
}

/// Two extensionality witnesses `w` and `w'`; the arrangement atom
/// `(< w w')` assigned at a decision level, then `(< w' 1)` (so `w' ≤ 0`),
/// then `(< w 1)` the other way (so `w ≥ 1`). The last bound decides the
/// arrangement atom false while it is assigned true: a conflict whose clause
/// is the tautology `(< w 1) ∨ ¬(< w' 1) ∨ ¬(< w w')`. Without the other
/// witness's bound the clause is `(< w 1) ∨ ¬(< w w')`, which nothing
/// entails – the clause a storm of witnesses taught the solver on
/// `FunExcept1.tla` until it refuted a reachable state.
#[test]
fn an_arrangement_atom_refuted_by_a_bound_cites_the_other_witnesss_bound() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let w = tm.mk_var(
        &nixie_core::reserved::reserved_name("set-ext", "39!131"),
        int,
    );
    let w2 = tm.mk_var(&nixie_core::reserved::reserved_name("set-ext", "3!26"), int);
    let one = tm.mk_int(1);
    let w_lt_w2 = tm.mk_lt(w, w2);
    let w_lt_1 = tm.mk_lt(w, one);
    let w2_lt_1 = tm.mk_lt(w2, one);
    let (v_w_lt_1, v_arr, v_w2_lt_1) = (Var::new(1), Var::new(2), Var::new(3));

    let mut scratch = Scratch {
        arith: ArithSolver::lia(),
        ..Scratch::default()
    };
    for (var, atom) in [(v_w_lt_1, w_lt_1), (v_arr, w_lt_w2), (v_w2_lt_1, w2_lt_1)] {
        scratch.term_to_var.insert(atom, var);
    }
    scratch.var_to_term = vec![tm.mk_true(); 4];
    scratch.var_to_term[1] = w_lt_1;
    scratch.var_to_term[2] = w_lt_w2;
    scratch.var_to_term[3] = w2_lt_1;
    for (var, (lhs, rhs)) in [
        (v_w_lt_1, (w, one)),
        (v_arr, (w, w2)),
        (v_w2_lt_1, (w2, one)),
    ] {
        scratch
            .var_to_constraint
            .insert(var, Constraint::Lt(lhs, rhs));
    }
    let one_r = Rational64::from_integer(1);
    scratch.var_to_parsed_arith.insert(
        v_w_lt_1,
        parsed(vec![(w, one_r)], 1, ArithConstraintType::Lt, w_lt_1),
    );
    scratch.var_to_parsed_arith.insert(
        v_arr,
        parsed(
            vec![(w, one_r), (w2, -one_r)],
            0,
            ArithConstraintType::Lt,
            w_lt_w2,
        ),
    );
    scratch.var_to_parsed_arith.insert(
        v_w2_lt_1,
        parsed(vec![(w2, one_r)], 1, ArithConstraintType::Lt, w2_lt_1),
    );

    let zero = tm.mk_int(0);
    let mut manager = scratch.manager(&tm, zero);
    manager.on_new_level(1);
    for lit in [Lit::pos(v_arr), Lit::pos(v_w2_lt_1), Lit::neg(v_w_lt_1)] {
        assert!(
            matches!(manager.on_assignment(lit), TheoryCheckResult::Sat),
            "lazy mode defers the atoms to the final check"
        );
    }
    let sorted = match manager.final_check() {
        TheoryCheckResult::Conflict(clause) => {
            let mut lits: Vec<i32> = clause.iter().map(|l| l.to_dimacs()).collect();
            lits.sort_unstable();
            Some(lits)
        }
        _ => None,
    };
    assert_eq!(
        sorted,
        Some(vec![-4, -3, 2]),
        "the bounds refute the assigned arrangement atom, and the clause cites the trigger's bound, the other witness's bound and the atom"
    );
}

/// The same atoms with the other witness unbounded: the box no longer
/// decides the arrangement atom, and nothing is learned.
#[test]
fn an_arrangement_atom_over_an_unbounded_witness_is_left_to_the_search() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let w = tm.mk_var(
        &nixie_core::reserved::reserved_name("set-ext", "39!131"),
        int,
    );
    let w2 = tm.mk_var(&nixie_core::reserved::reserved_name("set-ext", "3!26"), int);
    let one = tm.mk_int(1);
    let w_lt_w2 = tm.mk_lt(w, w2);
    let w_lt_1 = tm.mk_lt(w, one);
    let (v_w_lt_1, v_arr) = (Var::new(1), Var::new(2));
    let mut scratch = Scratch {
        arith: ArithSolver::lia(),
        ..Scratch::default()
    };
    for (var, atom) in [(v_w_lt_1, w_lt_1), (v_arr, w_lt_w2)] {
        scratch.term_to_var.insert(atom, var);
    }
    scratch.var_to_term = vec![tm.mk_true(); 3];
    scratch.var_to_term[1] = w_lt_1;
    scratch.var_to_term[2] = w_lt_w2;
    scratch
        .var_to_constraint
        .insert(v_w_lt_1, Constraint::Lt(w, one));
    scratch
        .var_to_constraint
        .insert(v_arr, Constraint::Lt(w, w2));
    let one_r = Rational64::from_integer(1);
    scratch.var_to_parsed_arith.insert(
        v_w_lt_1,
        parsed(vec![(w, one_r)], 1, ArithConstraintType::Lt, w_lt_1),
    );
    scratch.var_to_parsed_arith.insert(
        v_arr,
        parsed(
            vec![(w, one_r), (w2, -one_r)],
            0,
            ArithConstraintType::Lt,
            w_lt_w2,
        ),
    );
    let zero = tm.mk_int(0);
    let mut manager = scratch.manager(&tm, zero);
    manager.on_new_level(1);
    manager.on_assignment(Lit::pos(v_arr));
    manager.on_assignment(Lit::neg(v_w_lt_1));
    assert!(matches!(manager.final_check(), TheoryCheckResult::Sat));
}
