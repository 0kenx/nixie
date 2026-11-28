//! `tests`: tests for `conflict`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Directly register a propagation-justified trail entry for `var`,
/// bypassing the solver's real unit-propagation machinery so tests can
/// construct specific (including deliberately cyclic) reason-clause
/// shapes that a real run of the solver would not produce.
fn assign_propagated(solver: &mut NlsatSolver, var: BoolVar, reason: ClauseId) {
    solver
        .assignment
        .assign(Literal::positive(var), Justification::Propagation(reason));
}

/// Add a clause directly to the clause database, bypassing
/// `add_clause`'s tautology/dedup/unit-assignment side effects, purely
/// for use as an `is_redundant_literal` reason clause.
fn add_reason_clause(solver: &mut NlsatSolver, literals: Vec<Literal>) -> ClauseId {
    solver.clauses.add(literals, 0, false)
}

// ========  ========
// Behaviour-preservation: pin the exact redundancy verdict for concrete,
// hand-verifiable reason-clause shapes (audit: item 4 asked specifically
// that dedup/memoization must not change which literals are judged
// redundant).
// ========  ========

#[test]
fn test_is_redundant_literal_dependency_already_in_clause() {
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let z = solver.new_bool_var();
    solver.assignment.push_level();

    // a's reason is (a, b); b is at level 1 and IS already present in
    // the clause being minimized, so a is redundant without needing to
    // examine b's own justification at all.
    solver
        .assignment
        .assign(Literal::positive(b), Justification::Decision);
    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    assign_propagated(&mut solver, a, reason_a);

    let clause = [
        Literal::positive(z),
        Literal::positive(a),
        Literal::positive(b),
    ];
    assert!(
        solver.is_redundant_literal(a, &clause),
        "a's only non-trivial dependency (b) is already explicit in the clause"
    );
}

#[test]
fn test_is_redundant_literal_dependency_not_covered_is_not_redundant() {
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let c = solver.new_bool_var();
    let z = solver.new_bool_var();
    solver.assignment.push_level();

    // c is a decision (terminal, never redundant); b's reason cites c;
    // a's reason cites b. Neither b nor c is present in the clause
    // being minimized, so a must transitively fail through b and c.
    solver
        .assignment
        .assign(Literal::positive(c), Justification::Decision);
    let reason_b = add_reason_clause(
        &mut solver,
        vec![Literal::positive(b), Literal::positive(c)],
    );
    assign_propagated(&mut solver, b, reason_b);
    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    assign_propagated(&mut solver, a, reason_a);

    let clause = [Literal::positive(z), Literal::positive(a)];
    assert!(
        !solver.is_redundant_literal(a, &clause),
        "a depends on b depends on c, a Decision literal absent from the clause"
    );
}

#[test]
fn test_is_redundant_literal_level_zero_dependency_always_fine() {
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    // No push_level(): both variables are assigned at level 0.
    solver
        .assignment
        .assign(Literal::positive(b), Justification::Decision);
    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    assign_propagated(&mut solver, a, reason_a);

    // b is absent from the clause, but its level-0 assignment is always
    // fine regardless -- no recursion into b's own justification needed.
    let clause = [Literal::positive(a)];
    assert!(solver.is_redundant_literal(a, &clause));
}

#[test]
fn test_minimize_clause_removes_exactly_the_redundant_literal() {
    // End-to-end pin through the actual consumer: learned clause
    // (z, a, b) where a is redundant (its only dependency, b, is
    // explicit in the clause) and b is not (its dependency c is a
    // Decision literal absent from the clause). Only `a` must be
    // dropped; z (the asserting literal, index 0) is never examined.
    let mut solver = NlsatSolver::new();
    let z = solver.new_bool_var();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let c = solver.new_bool_var();
    solver.assignment.push_level();

    solver
        .assignment
        .assign(Literal::positive(c), Justification::Decision);
    let reason_b = add_reason_clause(
        &mut solver,
        vec![Literal::positive(b), Literal::positive(c)],
    );
    assign_propagated(&mut solver, b, reason_b);
    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    assign_propagated(&mut solver, a, reason_a);

    let clause = vec![
        Literal::positive(z),
        Literal::positive(a),
        Literal::positive(b),
    ];
    let minimized = solver.minimize_clause(clause);

    assert_eq!(
        minimized,
        vec![Literal::positive(z), Literal::positive(b)],
        "a must be dropped (redundant) and b, z must be kept"
    );
}

// ========  ========
// Cycle-safety: a reason-clause cycle can never arise from a sound
// trail (see the doc comment on `is_redundant_literal`), but the
// function itself had no way to detect one; construct one directly
// against the trail/clause database to prove termination.
// ========  ========

#[test]
fn test_is_redundant_literal_cycle_terminates_conservatively_false() {
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let z = solver.new_bool_var();
    solver.assignment.push_level();

    // a's reason cites b; b's reason cites a right back.
    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    let reason_b = add_reason_clause(
        &mut solver,
        vec![Literal::positive(b), Literal::positive(a)],
    );
    assign_propagated(&mut solver, a, reason_a);
    assign_propagated(&mut solver, b, reason_b);

    let clause = [Literal::positive(z)];
    // The primary assertion is that this returns at all.
    let result = solver.is_redundant_literal(a, &clause);
    assert!(
        !result,
        "an unresolvable (cyclic) dependency must resolve to NOT redundant, \
             never to redundant -- the latter could drop a literal the clause needs"
    );
}

#[test]
fn test_is_redundant_literal_reason_citing_only_itself_is_vacuously_redundant() {
    // A degenerate reason clause containing nothing but (repeats of)
    // the propagated literal itself is not a self-cycle: the
    // propagated literal is always skipped (it is not one of the
    // "other" literals a reason must justify), so there is nothing
    // left to check and the loop completes vacuously. This pins that
    // the self-skip is unaffected by the iterative rewrite.
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let z = solver.new_bool_var();
    solver.assignment.push_level();

    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(a)],
    );
    assign_propagated(&mut solver, a, reason_a);

    let clause = [Literal::positive(z)];
    assert!(solver.is_redundant_literal(a, &clause));
}

#[test]
fn test_is_redundant_literal_three_cycle_terminates_conservatively_false() {
    // a's reason cites b, b's reason cites c, c's reason cites a: a
    // longer cycle than the direct 2-cycle case above, to confirm the
    // `on_stack` back-edge check catches a cycle at any length.
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let c = solver.new_bool_var();
    let z = solver.new_bool_var();
    solver.assignment.push_level();

    let reason_a = add_reason_clause(
        &mut solver,
        vec![Literal::positive(a), Literal::positive(b)],
    );
    let reason_b = add_reason_clause(
        &mut solver,
        vec![Literal::positive(b), Literal::positive(c)],
    );
    let reason_c = add_reason_clause(
        &mut solver,
        vec![Literal::positive(c), Literal::positive(a)],
    );
    assign_propagated(&mut solver, a, reason_a);
    assign_propagated(&mut solver, b, reason_b);
    assign_propagated(&mut solver, c, reason_c);

    let clause = [Literal::positive(z)];
    let result = solver.is_redundant_literal(a, &clause);
    assert!(
        !result,
        "a 3-cycle must resolve to NOT redundant, never to redundant"
    );
}

#[test]
fn test_is_redundant_literal_deep_chain_small_stack() {
    // Build (iteratively) a long propagation chain v_0 <- v_1 <- ... <-
    // v_depth (each v_i's reason cites v_{i-1}), with v_0 a Decision,
    // and check v_depth's redundancy from inside a thread with a
    // deliberately small (128 KiB) stack. A stack overflow aborts the
    // whole process, so "the thread returned at all" is itself part of
    // the assertion.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut solver = NlsatSolver::new();
            let depth: usize = 6_250;
            let vars: Vec<BoolVar> = (0..=depth).map(|_| solver.new_bool_var()).collect();
            solver.assignment.push_level();
            solver
                .assignment
                .assign(Literal::positive(vars[0]), Justification::Decision);
            for i in 1..=depth {
                let reason = add_reason_clause(
                    &mut solver,
                    vec![Literal::positive(vars[i]), Literal::positive(vars[i - 1])],
                );
                assign_propagated(&mut solver, vars[i], reason);
            }
            let clause: Vec<Literal> = Vec::new();
            let result = solver.is_redundant_literal(vars[depth], &clause);
            assert!(
                !result,
                "the chain bottoms out at a Decision literal, so it is not redundant"
            );
        })
        .expect("spawning a thread with an explicit stack size must succeed");
    handle
        .join()
        .expect("a deep propagation chain must not overflow a 128 KiB stack");
}
