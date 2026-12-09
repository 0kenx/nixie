//! The dense difference-logic core's model is its potential **relative to
//! the zero node** (issue #201).
//!
//! The closure's assignment (`DenseDlCore::value`) is one feasible potential
//! among the many that differ by a single shift: published raw, the shift is
//! whatever puts the least reachable node at zero, and a model checker that
//! reads its variables from it and its constants from themselves gets a
//! trace that satisfies neither. `(= x 0) /\ (= y (+ x 1)) /\ z < 0` has
//! `zero = 1, x = 1, y = 2, z = 0` as its raw potential; the solver published
//! `y = 2`, the CLI's certificate refused the model (`sat` answered
//! `unknown` under `get-model`), and `nixie-tla` – which has no gate – read
//! a counterexample that did not replay. Of 200 random satisfiable
//! difference-logic instances with a model asked for, 59 were refused; with
//! a variable declared after a first check (the shape an incremental model
//! checker writes), 83.

use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_solver::{Context, Solver, SolverResult};

/// A solver over the integers, with its term manager.
struct Q {
    tm: TermManager,
    solver: Solver,
}

impl Q {
    fn new(logic: Option<&str>) -> Self {
        let mut solver = Solver::new();
        if let Some(logic) = logic {
            solver.set_logic(logic);
        }
        Self {
            tm: TermManager::new(),
            solver,
        }
    }

    fn var(&mut self, name: &str) -> TermId {
        let int = self.tm.sorts.int_sort;
        self.tm.mk_var(name, int)
    }

    fn int(&mut self, n: i64) -> TermId {
        self.tm.mk_int(n)
    }

    fn plus(&mut self, a: TermId, b: TermId) -> TermId {
        self.tm.mk_add([a, b])
    }

    fn eq(&mut self, a: TermId, b: TermId) -> TermId {
        self.tm.mk_eq(a, b)
    }

    fn lt(&mut self, a: TermId, b: TermId) -> TermId {
        self.tm.mk_lt(a, b)
    }

    fn gt(&mut self, a: TermId, b: TermId) -> TermId {
        self.tm.mk_gt(a, b)
    }

    fn assert(&mut self, t: TermId) {
        self.solver.assert(t, &mut self.tm);
    }

    fn check(&mut self) -> SolverResult {
        self.solver.check(&mut self.tm)
    }

    /// The model's value of a variable, when it is an integer.
    fn value(&self, v: TermId) -> Option<i128> {
        let model = self.solver.model()?;
        let value = model.get(v)?;
        match &self.tm.get(value)?.kind {
            TermKind::IntConst(n) => n.to_string().parse().ok(),
            _ => None,
        }
    }
}

/// The issue's query, both polarities of the strict atom: the constant
/// where its atom says, and the chain and the strict bound honoured.
#[test]
fn the_potential_is_read_relative_to_the_zero() {
    for strict in ["below", "above"] {
        let mut q = Q::new(Some("QF_IDL"));
        let x0 = q.var("x0");
        let x1 = q.var("x1");
        let y1 = q.var("y1");
        let zero = q.int(0);
        let one = q.int(1);
        let x0_plus_1 = q.plus(x0, one);
        let a1 = q.eq(x0, zero);
        let a2 = q.eq(x1, x0_plus_1);
        let a3 = if strict == "below" {
            q.lt(y1, zero)
        } else {
            q.gt(y1, zero)
        };
        for a in [a1, a2, a3] {
            q.assert(a);
        }
        assert_eq!(q.check(), SolverResult::Sat, "{strict}");
        let (x, y, z) = (q.value(x0), q.value(x1), q.value(y1));
        assert_eq!(x, Some(0), "{strict}: x0 = {x:?}");
        assert_eq!(y, Some(1), "{strict}: x1 = {y:?}");
        assert_eq!(
            z,
            Some(if strict == "below" { -1 } else { 1 }),
            "{strict}: y1 = {z:?}"
        );
    }
}

/// A strict atom between two variables pins one below the other and the
/// zero with it: the same anchoring, no constant in the atom.
#[test]
fn a_strict_atom_between_variables_keeps_the_constant() {
    let mut q = Q::new(Some("QF_IDL"));
    let x0 = q.var("x0");
    let x1 = q.var("x1");
    let y1 = q.var("y1");
    let zero = q.int(0);
    let one = q.int(1);
    let x0_plus_1 = q.plus(x0, one);
    let a1 = q.eq(x0, zero);
    let a2 = q.eq(x1, x0_plus_1);
    let a3 = q.gt(x0, y1);
    for a in [a1, a2, a3] {
        q.assert(a);
    }
    assert_eq!(q.check(), SolverResult::Sat);
    assert_eq!(q.value(x0), Some(0));
    assert_eq!(q.value(x1), Some(1));
    assert!(q.value(y1).is_some_and(|z| z < 0), "y1 < x0 = 0");
}

/// A variable the solver first meets after a check – the shape an
/// incremental model checker writes, a state variable created at the step
/// it is first read – gets the same anchor as the ones it grew up with.
#[test]
fn a_variable_declared_after_a_check_gets_the_same_anchor() {
    let mut q = Q::new(Some("QF_IDL"));
    let x0 = q.var("x0");
    let zero = q.int(0);
    let one = q.int(1);
    let x0_plus_1 = q.plus(x0, one);
    let x1 = q.var("x1");
    let a1 = q.eq(x0, zero);
    let a2 = q.eq(x1, x0_plus_1);
    q.assert(a1);
    q.assert(a2);
    assert_eq!(q.check(), SolverResult::Sat);
    q.solver.push();
    let y1 = q.var("y1");
    let a3 = q.lt(y1, zero);
    q.assert(a3);
    assert_eq!(q.check(), SolverResult::Sat);
    assert_eq!(q.value(x0), Some(0));
    assert_eq!(q.value(x1), Some(1));
    assert!(q.value(y1).is_some_and(|z| z < 0), "y1 < 0");
    q.solver.pop();
}

/// An atom too wide for the dense envelope is the simplex's: the core,
/// which never saw it, is then no model provider at all, and the simplex's
/// model honours every assertion.
#[test]
fn an_atom_beyond_the_dense_envelope_leaves_the_model_to_the_simplex() {
    const WIDE: i64 = 1 << 42;
    let mut q = Q::new(Some("QF_IDL"));
    let a = q.var("a");
    let b = q.var("b");
    let c = q.var("c");
    let zero = q.int(0);
    let wide = q.int(WIDE);
    let a1 = q.eq(a, zero);
    let a2 = q.lt(b, zero);
    let a3 = q.eq(c, wide);
    for t in [a1, a2, a3] {
        q.assert(t);
    }
    assert_eq!(q.check(), SolverResult::Sat);
    assert_eq!(q.value(a), Some(0));
    assert!(q.value(b).is_some_and(|v| v < 0), "b < 0");
    assert_eq!(q.value(c), Some(i128::from(WIDE)));
}

/// The same through the SMT-LIB front end, where the published-model
/// certificate is what refused the model before.
#[test]
fn a_published_model_of_the_dense_route_is_certified() {
    for logic in ["QF_IDL", "QF_LIA"] {
        let script = format!(
            "(set-logic {logic})\n\
             (declare-fun x0 () Int)\n\
             (declare-fun x1 () Int)\n\
             (declare-fun y1 () Int)\n\
             (assert (= x0 0))\n\
             (assert (= x1 (+ x0 1)))\n\
             (assert (< y1 0))\n\
             (check-sat)\n\
             (get-model)\n"
        );
        let mut ctx = Context::new();
        let out = ctx.execute_script(&script).expect("executes");
        let text = out.join("\n");
        assert!(text.contains("sat"), "{logic}: {text}");
        assert!(text.contains("(define-fun x1 () Int 1)"), "{logic}: {text}");
        assert!(text.contains("(define-fun x0 () Int 0)"), "{logic}: {text}");
        assert!(!text.contains("not certified"), "{logic}: {text}");
    }
}
