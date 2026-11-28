//! `tests`: tests for `cube_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::{Lit, Var};

fn make_lit(var: usize, sign: bool) -> Lit {
    let v = Var::new(var as u32);
    if sign { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_cube_solver_config() {
    let config = CubeSolverConfig::default();

    assert!(config.cube_timeout.as_secs() > 0);
    assert!(config.num_workers > 0);
    assert!(config.early_termination);
}

#[test]
fn test_parallel_cube_solver_creation() {
    let config = CubeSolverConfig::default();
    let solver = ParallelCubeSolver::new(config);

    assert_eq!(solver.cubes_solved.load(Ordering::Relaxed), 0);
    assert_eq!(solver.sat_count.load(Ordering::Relaxed), 0);
    assert_eq!(solver.unsat_count.load(Ordering::Relaxed), 0);
}

#[test]
fn test_solve_empty_cubes() {
    let config = CubeSolverConfig {
        verbose: false,
        ..Default::default()
    };
    let mut solver = ParallelCubeSolver::new(config);

    let cubes = vec![];
    let clauses = vec![];

    let (result, results) = solver.solve(cubes, &clauses);

    // An empty cube set examines nothing, so the honest verdict is Unknown
    // (not a fabricated UNSAT).
    assert_eq!(result, CubeResult::Unknown);
    assert_eq!(results.len(), 0);
}

#[test]
fn test_solve_single_cube() {
    let config = CubeSolverConfig {
        verbose: false,
        early_termination: false,
        ..Default::default()
    };
    let mut solver = ParallelCubeSolver::new(config);

    let lit1 = make_lit(0, false);
    let cube = Cube::new(vec![lit1]);
    let cubes = vec![cube];
    let clauses = vec![];

    let (result, results) = solver.solve(cubes, &clauses);

    assert_eq!(results.len(), 1);
    // No clauses + a consistent cube: the formula is satisfiable, so the
    // real solver returns SAT for the cube (the old stub could never do so).
    assert_eq!(result, CubeResult::Sat);
    assert_eq!(results[0].result, CubeResult::Sat);
}

#[test]
fn test_solve_inconsistent_cube() {
    let config = CubeSolverConfig {
        verbose: false,
        ..Default::default()
    };
    let mut solver = ParallelCubeSolver::new(config);

    let lit1 = make_lit(0, false);
    let lit2 = make_lit(0, true);
    let cube = Cube::new(vec![lit1, lit2]);
    let cubes = vec![cube];
    let clauses = vec![];

    let (result, results) = solver.solve(cubes, &clauses);

    assert_eq!(results.len(), 1);
    assert_eq!(results[0].result, CubeResult::Unsat);
    assert_eq!(result, CubeResult::Unsat);
}

#[test]
fn test_solve_multiple_cubes() {
    let config = CubeSolverConfig {
        verbose: false,
        early_termination: false,
        num_workers: 2,
        ..Default::default()
    };
    let mut solver = ParallelCubeSolver::new(config);

    let cube1 = Cube::new(vec![make_lit(0, false)]);
    let cube2 = Cube::new(vec![make_lit(1, false)]);
    let cube3 = Cube::new(vec![make_lit(2, false)]);

    let cubes = vec![cube1, cube2, cube3];
    let clauses = vec![];

    let (result, results) = solver.solve(cubes, &clauses);

    assert_eq!(results.len(), 3);
    // No clauses: every consistent cube is SAT, so the aggregate is SAT.
    assert_eq!(result, CubeResult::Sat);
}

#[test]
fn test_cube_solver_stats() {
    let config = CubeSolverConfig {
        verbose: false,
        ..Default::default()
    };
    let mut solver = ParallelCubeSolver::new(config);

    let cube = Cube::new(vec![make_lit(0, false)]);
    let cubes = vec![cube];
    let clauses = vec![];

    solver.solve(cubes, &clauses);

    let stats = solver.stats();
    assert_eq!(stats.cubes_solved, 1);
    assert!(stats.num_workers > 0);
}

#[test]
fn test_cube_and_conquer() {
    let config = CubeSolverConfig {
        verbose: false,
        ..Default::default()
    };
    let mut cac = CubeAndConquer::new(config);

    let cube1 = Cube::new(vec![make_lit(0, false)]);
    let cube2 = Cube::new(vec![make_lit(1, false)]);

    let cubes = vec![cube1, cube2];
    let clauses = vec![];

    let (result, cube_stats, solve_results) = cac.solve(cubes, &clauses);

    assert_eq!(cube_stats.total_cubes, 2);
    assert_eq!(solve_results.len(), 2);
    // No clauses: consistent cubes are SAT, so Cube-and-Conquer reports SAT.
    assert_eq!(result, CubeResult::Sat);
}

#[test]
fn test_early_termination() {
    let config = CubeSolverConfig {
        verbose: false,
        early_termination: true,
        ..Default::default()
    };
    let solver = ParallelCubeSolver::new(config);

    assert!(!solver.terminate.load(Ordering::Relaxed));
}

#[test]
fn test_solver_stats_display() {
    let stats = CubeSolverStats {
        cubes_solved: 10,
        sat_count: 3,
        unsat_count: 7,
        num_workers: 4,
    };

    let display = stats.display();
    assert!(display.contains("10"));
    assert!(display.contains("3"));
    assert!(display.contains("7"));
    assert!(display.contains("4"));
}
