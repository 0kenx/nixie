//! `tests`: tests for `typescript`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_dts_contains_solver_result() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("SolverResult"),
        "missing SolverResult interface"
    );
    assert!(
        dts.contains(r#"status: "sat" | "unsat" | "unknown""#),
        "missing status union type"
    );
}

#[test]
fn test_dts_contains_model_value() {
    let dts = generate_typescript_dts();
    assert!(dts.contains("ModelValue"), "missing ModelValue type alias");
}

#[test]
fn test_dts_contains_solver_config() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("SolverConfig"),
        "missing SolverConfig interface"
    );
    assert!(dts.contains("logic?"), "missing logic field");
    assert!(dts.contains("timeoutMs?"), "missing timeoutMs field");
}

#[test]
fn test_dts_contains_nixie_solver_class() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("export class NixieSolver"),
        "missing NixieSolver class"
    );
    assert!(
        dts.contains("assert(smtlib2: string): void"),
        "missing assert method"
    );
    assert!(
        dts.contains("check(): SolverResult"),
        "missing check method"
    );
    assert!(dts.contains("push(): void"), "missing push method");
    assert!(dts.contains("pop(): void"), "missing pop method");
    assert!(dts.contains("reset(): void"), "missing reset method");
    assert!(
        dts.contains("setTimeout(ms: number): void"),
        "missing setTimeout method"
    );
    assert!(
        dts.contains("execute(script: string): string"),
        "missing execute method"
    );
}

#[test]
fn test_dts_contains_solve_function() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("export function solve(smtlib2Script: string): SolverResult"),
        "missing solve() function"
    );
}

#[test]
fn test_dts_contains_version_function() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("export function version(): string"),
        "missing version() function"
    );
}

#[test]
fn test_dts_is_non_empty() {
    let dts = generate_typescript_dts();
    assert!(dts.len() > 1024, "generated .d.ts is suspiciously short");
}

#[test]
fn test_dts_header_present() {
    let dts = generate_typescript_dts();
    assert!(
        dts.starts_with("// Nixie WASM"),
        "generated .d.ts does not start with expected header"
    );
}

#[test]
fn test_dts_contains_cancellation_token_class() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("export class CancellationToken"),
        "missing CancellationToken class"
    );
    assert!(dts.contains("isCancelled(): boolean"));
    assert!(dts.contains("sharedArrayBufferSupported(): boolean"));
}

#[test]
fn test_dts_contains_preemptible_solver_class() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("export class PreemptibleSolver"),
        "missing PreemptibleSolver class"
    );
    assert!(dts.contains("solveWithTimeout(script: string, timeoutMs: number)"));
}

/// This is the exact requirement the P2 finding calls out: the
/// generated docs must state, in terms a consumer cannot miss, which
/// timeout mechanism is HARD (actually preempts) and which is
/// COOPERATIVE (best-effort, never preempts mid-`check_sat`) --
/// there must be no false "timeout" claim for a path that cannot
/// actually preempt.
#[test]
fn test_dts_states_hard_vs_cooperative_timeout_explicitly() {
    let dts = generate_typescript_dts();
    assert!(
        dts.contains("timeout is HARD"),
        "must explicitly label PreemptibleSolver's timeout as hard"
    );
    assert!(
        dts.contains("COOPERATIVE mechanism"),
        "must explicitly label CancellationToken's mechanism as cooperative"
    );
    assert!(
        dts.contains("Worker.terminate()"),
        "must name the actual hard-preemption mechanism"
    );
    assert!(
        dts.contains("it cannot run,") && dts.contains("let alone preempt anything"),
        "must explain why the setTimeout-race approach cannot preempt a blocking solve"
    );
}
