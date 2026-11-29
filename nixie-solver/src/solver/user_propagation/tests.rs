//! `tests`: tests for `user_propagation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_theories::user_propagator::PropagatorContext;

struct FalseReason(TermId, TermId);
impl UserPropagator for FalseReason {
    fn final_check(&mut self, ctx: &mut PropagatorContext) -> PropagatorResult {
        ctx.propagate(Consequence::new(self.0, vec![self.1]));
        PropagatorResult::Sat
    }
}

#[test]
fn model_gate_checks_reasons_independently_of_search() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new();
    assert!(
        solver
            .register_user_propagator(
                Box::new(FalseReason(tm.mk_bool(true), tm.mk_bool(false))),
                &[],
                &mut tm
            )
            .is_ok()
    );
    solver.outcome.model = Some(Model::new());
    assert!(!solver.validate_user_model(&tm));
}

struct UnregisteredCertificate(Consequence);
impl UserPropagator for UnregisteredCertificate {
    fn final_check(&mut self, ctx: &mut PropagatorContext) -> PropagatorResult {
        ctx.propagate(self.0.clone());
        PropagatorResult::Sat
    }
}

#[test]
fn model_replay_evaluates_formulas_and_drops_values_between_models() {
    let mut tm = TermManager::new();
    let p = tm.mk_var("replay_p", tm.sorts.bool_sort);
    let q = tm.mk_var("replay_q", tm.sorts.bool_sort);
    let not_p = tm.mk_not(p);
    let condition = tm.mk_and(vec![not_p, q]);
    let mut solver = Solver::new();
    assert!(
        solver
            .register_user_propagator(
                Box::new(UnregisteredCertificate(Consequence::new(
                    condition,
                    vec![condition; 32],
                ))),
                &[p, not_p, condition],
                &mut tm,
            )
            .is_ok()
    );
    for (pv, qv, expected) in [
        (false, Some(true), true),
        (true, Some(true), false),
        (false, Some(false), false),
        (false, None, false),
        (false, Some(true), true),
    ] {
        let mut model = Model::new();
        model.set(p, tm.mk_bool(pv));
        if let Some(qv) = qv {
            model.set(q, tm.mk_bool(qv));
        }
        solver.outcome.model = Some(model);
        assert_eq!(solver.validate_user_model(&tm), expected);
    }
}

#[test]
fn model_replay_checks_unwatched_negations_and_rejects_foreign_vocabulary() {
    for foreign in [false, true] {
        let mut tm = TermManager::new();
        let p = tm.mk_var("replay_p", tm.sorts.bool_sort);
        let q = tm.mk_var("replay_foreign", tm.sorts.bool_sort);
        let not_p = tm.mk_not(p);
        let premise = if foreign { q } else { not_p };
        let mut solver = Solver::new();
        assert!(
            solver
                .register_user_propagator(
                    Box::new(UnregisteredCertificate(Consequence::new(
                        tm.mk_true(),
                        vec![premise; 32],
                    ))),
                    &[p],
                    &mut tm,
                )
                .is_ok()
        );
        for pv in [false, true, false] {
            let mut model = Model::new();
            model.set(p, tm.mk_bool(pv));
            model.set(q, tm.mk_true());
            solver.outcome.model = Some(model);
            assert_eq!(solver.validate_user_model(&tm), !foreign && !pv);
        }
    }
}

#[test]
fn model_gate_checks_certificates_independently_of_search() {
    use nixie_theories::cp::{CpModel, table_proof::TableCertificate};
    let mut tm = TermManager::new();
    let mut fake = CpModel::new(&tm);
    assert!(fake.table(vec![], vec![]).is_ok());
    let Some(statement) = fake.table_statements().pop() else {
        panic!("missing original table");
    };
    let mut step = Consequence::new(tm.mk_bool(true), vec![]);
    step.table_certificate = Some(TableCertificate::new(statement, vec![]));
    let mut solver = Solver::new();
    assert!(
        solver
            .register_user_propagator(Box::new(UnregisteredCertificate(step)), &[], &mut tm)
            .is_ok()
    );
    solver.outcome.model = Some(Model::new());
    assert!(!solver.validate_user_model(&tm));
}
#[test]
fn model_gate_checks_domain_certificates_independently_of_search() {
    use nixie_theories::cp::{
        CpModel,
        domain_proof::{DomainCertificate, DomainRule},
    };
    let mut tm = TermManager::new();
    let mut fake = CpModel::new(&tm);
    assert!(fake.variable(vec![], &mut tm).is_ok());
    let Some(statement) = fake.domain_statements().pop() else {
        panic!("missing original domain");
    };
    let mut step = Consequence::new(tm.mk_true(), vec![]);
    step.domain_certificate = Some(DomainCertificate::new(
        statement,
        DomainRule::Exhausted(vec![]),
    ));
    let mut solver = Solver::new();
    assert!(
        solver
            .register_user_propagator(Box::new(UnregisteredCertificate(step)), &[], &mut tm)
            .is_ok()
    );
    solver.outcome.model = Some(Model::new());
    assert!(!solver.validate_user_model(&tm));
}
