use crate::clause::Clause;
use crate::cube::{Cube, CubeResult, CubeStats};
/// Parallel cube solving using the Cube-and-Conquer technique.
///
/// This module implements the "Conquer" phase of Cube-and-Conquer, distributing
/// cubes to parallel workers and aggregating results.
use crate::prelude::*;
use crate::solver::{Solver, SolverResult};
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use nixie_time::{Duration, Instant};
use std::sync::Arc;

/// Configuration for parallel cube solving.
#[derive(Debug, Clone)]
pub struct CubeSolverConfig {
    /// Maximum time per cube (in seconds)
    pub cube_timeout: Duration,
    /// Number of parallel workers
    pub num_workers: usize,
    /// Stop on first SAT cube found
    pub early_termination: bool,
    /// Enable progress reporting
    pub verbose: bool,
}

impl Default for CubeSolverConfig {
    fn default() -> Self {
        Self {
            cube_timeout: Duration::from_secs(60),
            num_workers: std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1),
            early_termination: true,
            verbose: false,
        }
    }
}

/// Result of solving a single cube.
#[derive(Debug, Clone)]
pub struct CubeSolveResult {
    /// The cube that was solved
    pub cube: Cube,
    /// Result (SAT/UNSAT/Unknown)
    pub result: CubeResult,
    /// Time taken to solve
    pub time: Duration,
    /// Number of conflicts during solving
    pub conflicts: u64,
    /// Number of decisions made
    pub decisions: u64,
}

/// Parallel cube solver.
pub struct ParallelCubeSolver {
    /// Configuration
    config: CubeSolverConfig,
    /// Number of cubes solved
    cubes_solved: Arc<AtomicUsize>,
    /// Number of SAT cubes found
    sat_count: Arc<AtomicUsize>,
    /// Number of UNSAT cubes found
    unsat_count: Arc<AtomicUsize>,
    /// Flag for early termination
    terminate: Arc<AtomicBool>,
}

impl ParallelCubeSolver {
    /// Creates a new parallel cube solver.
    pub fn new(config: CubeSolverConfig) -> Self {
        Self {
            config,
            cubes_solved: Arc::new(AtomicUsize::new(0)),
            sat_count: Arc::new(AtomicUsize::new(0)),
            unsat_count: Arc::new(AtomicUsize::new(0)),
            terminate: Arc::new(AtomicBool::new(false)),
        }
    }

    /// Solves a set of cubes in parallel.
    ///
    /// Returns the overall result and individual cube results.
    pub fn solve(
        &mut self,
        cubes: Vec<Cube>,
        clauses: &[Clause],
    ) -> (CubeResult, Vec<CubeSolveResult>) {
        let start_time = Instant::now();

        // Reset counters
        self.cubes_solved.store(0, Ordering::Relaxed);
        self.sat_count.store(0, Ordering::Relaxed);
        self.unsat_count.store(0, Ordering::Relaxed);
        self.terminate.store(false, Ordering::Relaxed);

        if self.config.verbose {
            tracing::info!(
                "Solving {} cubes with {} workers...",
                cubes.len(),
                self.config.num_workers
            );
        }

        // Solve cubes sequentially (use rayon for true parallelism)
        let results: Vec<CubeSolveResult> = cubes
            .iter()
            .map(|cube| {
                // Check for early termination
                if self.terminate.load(Ordering::Relaxed) {
                    return CubeSolveResult {
                        cube: cube.clone(),
                        result: CubeResult::Unknown,
                        time: Duration::ZERO,
                        conflicts: 0,
                        decisions: 0,
                    };
                }

                let result = self.solve_cube(cube, clauses);

                // Update counters
                self.cubes_solved.fetch_add(1, Ordering::Relaxed);
                match result.result {
                    CubeResult::Sat => {
                        self.sat_count.fetch_add(1, Ordering::Relaxed);
                        if self.config.early_termination {
                            self.terminate.store(true, Ordering::Relaxed);
                        }
                    }
                    CubeResult::Unsat => {
                        self.unsat_count.fetch_add(1, Ordering::Relaxed);
                    }
                    CubeResult::Unknown => {}
                }

                result
            })
            .collect();

        let total_time = start_time.elapsed();

        // Determine overall result.
        //
        // Cube-and-Conquer only proves UNSAT when EVERY cube in a covering set
        // was examined and found UNSAT. An empty cube list examines nothing, so
        // it must report Unknown rather than a fabricated UNSAT (the previous
        // `unsat_count == cubes.len()` check was `0 == 0` for the empty case).
        let num_cubes = cubes.len();
        let overall_result = if num_cubes == 0 {
            CubeResult::Unknown
        } else if self.sat_count.load(Ordering::Relaxed) > 0 {
            CubeResult::Sat
        } else if self.unsat_count.load(Ordering::Relaxed) == num_cubes {
            CubeResult::Unsat
        } else {
            CubeResult::Unknown
        };

        if self.config.verbose {
            tracing::info!(
                "Cube solving complete: {:?} in {:.2}s",
                overall_result,
                total_time.as_secs_f64()
            );
            tracing::info!(
                "  SAT: {}, UNSAT: {}, Unknown: {}",
                self.sat_count.load(Ordering::Relaxed),
                self.unsat_count.load(Ordering::Relaxed),
                cubes.len() - self.cubes_solved.load(Ordering::Relaxed)
            );
        }

        (overall_result, results)
    }

    /// Solves a single cube by running a full CDCL solver over `clauses` with the
    /// cube literals fixed as assumptions.
    ///
    /// This is the actual "conquer" step of Cube-and-Conquer: the cube pins a
    /// partial assignment and the solver decides the remaining variables. The
    /// result maps directly onto [`CubeResult`] (Sat / Unsat / Unknown).
    fn solve_cube(&self, cube: &Cube, clauses: &[Clause]) -> CubeSolveResult {
        let start = Instant::now();

        // An internally inconsistent cube (a literal and its negation) is
        // unsatisfiable regardless of the clause set – short-circuit it.
        if !cube.is_consistent() {
            return CubeSolveResult {
                cube: cube.clone(),
                result: CubeResult::Unsat,
                time: start.elapsed(),
                conflicts: 0,
                decisions: cube.len() as u64,
            };
        }

        // Build a CDCL solver over the clause set and solve under the cube
        // literals as assumptions. `add_clause`/`solve_with_assumptions` grow the
        // variable set on demand, so no explicit `ensure_vars` is required.
        let mut solver = Solver::new();
        for clause in clauses {
            solver.add_clause(clause.lits.iter().copied());
        }

        let (result, _core) = solver.solve_with_assumptions(&cube.literals);
        let stats = solver.stats();
        let conflicts = stats.conflicts;
        let decisions = stats.decisions;

        let result = match result {
            SolverResult::Sat => CubeResult::Sat,
            SolverResult::Unsat => CubeResult::Unsat,
            SolverResult::Unknown => CubeResult::Unknown,
        };

        CubeSolveResult {
            cube: cube.clone(),
            result,
            time: start.elapsed(),
            conflicts,
            decisions,
        }
    }

    /// Returns statistics about the current solving session.
    pub fn stats(&self) -> CubeSolverStats {
        CubeSolverStats {
            cubes_solved: self.cubes_solved.load(Ordering::Relaxed),
            sat_count: self.sat_count.load(Ordering::Relaxed),
            unsat_count: self.unsat_count.load(Ordering::Relaxed),
            num_workers: self.config.num_workers,
        }
    }
}

/// Statistics for cube solving.
#[derive(Debug, Clone)]
pub struct CubeSolverStats {
    /// Number of cubes solved
    pub cubes_solved: usize,
    /// Number of SAT cubes
    pub sat_count: usize,
    /// Number of UNSAT cubes
    pub unsat_count: usize,
    /// Number of workers used
    pub num_workers: usize,
}

impl CubeSolverStats {
    /// Displays the statistics.
    pub fn display(&self) -> String {
        format!(
            "Cube Solver Statistics:\n\
             - Cubes Solved: {}\n\
             - SAT: {}\n\
             - UNSAT: {}\n\
             - Workers: {}",
            self.cubes_solved, self.sat_count, self.unsat_count, self.num_workers
        )
    }
}

/// Cube-and-Conquer orchestrator that combines cube generation and solving.
pub struct CubeAndConquer {
    /// Cube solver configuration
    solver_config: CubeSolverConfig,
}

impl CubeAndConquer {
    /// Creates a new Cube-and-Conquer orchestrator.
    pub fn new(solver_config: CubeSolverConfig) -> Self {
        Self { solver_config }
    }

    /// Runs the full Cube-and-Conquer algorithm.
    ///
    /// Returns the overall result, cube generation stats, and solve results.
    pub fn solve(
        &mut self,
        cubes: Vec<Cube>,
        clauses: &[Clause],
    ) -> (CubeResult, CubeStats, Vec<CubeSolveResult>) {
        // Generate statistics for cubes
        let cube_stats = CubeStats::from_cubes(&cubes);

        // Solve cubes in parallel
        let mut solver = ParallelCubeSolver::new(self.solver_config.clone());
        let (result, solve_results) = solver.solve(cubes, clauses);

        (result, cube_stats, solve_results)
    }
}

#[cfg(test)]
mod tests;
