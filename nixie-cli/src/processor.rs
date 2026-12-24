//! File processing and execution logic for Nixie CLI
//!
//! This module handles the core file processing functionality including:
//! - Sequential and parallel file processing
//! - File collection with glob pattern support
//! - Stdin input processing
//! - Watch mode for automatic reprocessing on file changes

use std::fs;
use std::io::{self, BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::sync::mpsc::channel;
use std::time::Instant;

use globset::{Glob, GlobSetBuilder};
use indicatif::{ProgressBar, ProgressStyle};
use notify::{RecursiveMode, Watcher};
use rayon::prelude::*;
use walkdir::WalkDir;

use nixie_solver::Context;

// Import from crate
use crate::{Args, InputFormat, Verbosity, apply_solver_options, execute_and_format};

// Import from crate modules
use crate::cache;
use crate::cicd;
use crate::dashboard;
use crate::dimacs;
use crate::memory;
#[cfg(feature = "tptp")]
use crate::tptp;

// Import from crate::format
use crate::format::{
    ProfilingData, SolverResult, SolverStats, eprintln_colored, export_statistics,
    format_dimacs_output, output_results, print_statistics, println_colored,
};

/// The outcome of a file a dashboard cancel kept from being solved: an
/// error on stderr, never a verdict the solver did not reach. A cancel ends
/// a one-shot run.
fn not_solved_after_cancel(file: &Path) -> SolverResult {
    SolverResult {
        file: Some(file.display().to_string()),
        result: String::new(),
        error: Some("cancelled from the dashboard: not solved".to_string()),
        time_ms: 0,
    }
}

/// Process multiple files based on command-line arguments
pub(crate) fn run_files(ctx: &mut Context, args: &Args, verbosity: Verbosity) {
    let files = collect_files(&args.input, args.recursive);

    if files.is_empty() {
        eprintln_colored(args, "No files found matching the input patterns");
        std::process::exit(1);
    }

    if verbosity >= Verbosity::Normal && !args.output.smtcomp {
        eprintln!("Processing {} file(s)...", files.len());
    }

    // Initialize cache if enabled
    let mut result_cache = if args.solve.cache {
        Some(cache::ResultCache::new(args.solve.cache_dir.clone()))
    } else {
        None
    };

    // Initialize benchmark tracker if enabled
    let mut benchmark_tracker = args
        .solve
        .benchmark_file
        .as_ref()
        .map(|path| cache::BenchmarkTracker::new(path.clone()));

    let start_time = Instant::now();
    let track_memory = args.output.memory;

    let (results, aggregated_sat_stats) = if args.portfolio.parallel && files.len() > 1 {
        process_files_parallel(&files, ctx, args, verbosity, &mut result_cache)
    } else {
        process_files_sequential(&files, ctx, args, verbosity, &mut result_cache)
    };

    let total_time = start_time.elapsed();

    // Calculate per-file statistics
    let mut times: Vec<u128> = results.iter().map(|r| r.time_ms).collect();
    times.sort_unstable();
    let min_time = times.first().copied().unwrap_or(0);
    let max_time = times.last().copied().unwrap_or(0);
    let avg_time = if !times.is_empty() {
        times.iter().sum::<u128>() / times.len() as u128
    } else {
        0
    };

    // Collect memory statistics – current RSS plus the OS-level peak (VmHWM on Linux).
    let (memory_bytes, peak_memory) = if track_memory {
        memory::rss_and_peak()
    } else {
        (0, 0)
    };

    // Profiling data (if enabled)
    let profiling_data = if args.output.profile {
        let mut prof_data = vec![];

        prof_data.push(ProfilingData {
            operation: "Total Execution".to_string(),
            duration_us: total_time.as_micros(),
            memory_delta_bytes: memory_bytes as i64,
        });

        for (idx, result) in results.iter().enumerate() {
            prof_data.push(ProfilingData {
                operation: format!(
                    "File {}: {}",
                    idx + 1,
                    result.file.as_ref().unwrap_or(&"stdin".to_string())
                ),
                duration_us: result.time_ms * 1000,
                memory_delta_bytes: 0,
            });
        }

        Some(prof_data)
    } else {
        None
    };

    // Collect SAT solver statistics. Each file is solved on its own freshly
    // constructed `Context` (see `process_files_sequential`/
    // `process_files_parallel`) so that state never leaks between files; the
    // outer `ctx` handed to `run_files` is therefore never actually solved
    // against and would always report all-zero counters. Use the stats
    // aggregated across every per-file context instead, so `--stats` reflects
    // what was really searched.
    let sat_stats = &aggregated_sat_stats;

    // Collect statistics
    let stats = SolverStats {
        execution_time_ms: total_time.as_millis(),
        files_processed: files.len(),
        memory_bytes,
        peak_memory_bytes: peak_memory,
        success_count: results.iter().filter(|r| r.error.is_none()).count(),
        error_count: results.iter().filter(|r| r.error.is_some()).count(),
        profiling_data,
        avg_time_per_file_ms: avg_time,
        min_time_ms: min_time,
        max_time_ms: max_time,
        decisions: sat_stats.decisions,
        propagations: sat_stats.propagations,
        propagations_inprocessing: sat_stats.propagations_inprocessing,
        inprocessing_ns: sat_stats.inprocessing_ns,
        conflicts: sat_stats.conflicts,
        restarts: sat_stats.restarts,
        embedded_conflicts: sat_stats.embedded_conflicts,
        embedded_decisions: sat_stats.embedded_decisions,
        embedded_propagations: sat_stats.embedded_propagations,
        embedded_restarts: sat_stats.embedded_restarts,
    };

    // Save benchmark data if requested
    if let Some(ref mut tracker) = benchmark_tracker {
        for result in results.iter() {
            if let Some(file_path) = result.file.as_ref() {
                let entry = cache::BenchmarkEntry {
                    problem: file_path.clone(),
                    result: if result.error.is_some() {
                        "error".to_string()
                    } else if result.result.contains("unsat") {
                        "unsat".to_string()
                    } else if result.result.contains("sat") {
                        "sat".to_string()
                    } else {
                        "unknown".to_string()
                    },
                    time_ms: result.time_ms,
                    memory_bytes,
                    decisions: stats.decisions,
                    conflicts: stats.conflicts,
                    timestamp: match cache::unix_time_secs() {
                        Ok(secs) => secs,
                        Err(e) => {
                            eprintln_colored(
                                args,
                                &format!("Error: cannot record benchmarks: {e}"),
                            );
                            std::process::exit(1);
                        }
                    },
                    solver_version: env!("CARGO_PKG_VERSION").to_string(),
                };
                tracker.add_entry(entry);
            }
        }
        if let Err(e) = tracker.save()
            && verbosity >= Verbosity::Normal
        {
            eprintln_colored(args, &format!("Warning: Failed to save benchmarks: {}", e));
        }
    }

    // Generate CI/CD report if requested
    if args.analysis.cicd {
        let mut report = cicd::CicdReport::new();
        for result in results.iter() {
            let file_name = result.file.clone().unwrap_or_else(|| "stdin".to_string());
            report.add_result(
                file_name,
                result.result.clone(),
                result.time_ms,
                result.error.clone(),
            );
        }
        report.finalize();

        if verbosity >= Verbosity::Normal {
            report.print_summary();
        }

        // Print CI platform annotations
        for annotation in report.generate_annotations() {
            eprintln!("{}", annotation);
        }

        // Write report file if requested
        if let Some(ref report_path) = args.analysis.cicd_report {
            if let Err(e) = cicd::write_report(&report, report_path) {
                eprintln_colored(args, &format!("Warning: {}", e));
            } else if verbosity >= Verbosity::Normal {
                println_colored(
                    args,
                    &format!("CI/CD report written to {}", report_path.display()),
                    Some(owo_colors::AnsiColors::Green),
                );
            }
        }

        // Exit with appropriate code if strict mode
        if args.analysis.cicd_strict && report.exit_code() != 0 {
            std::process::exit(report.exit_code());
        }
    }

    // Output results
    output_results(&results, args, &stats);

    // Show statistics if requested
    if (args.output.stats || args.output.time || args.output.memory) && !args.output.smtcomp {
        print_statistics(&stats, args);
    }

    // Export statistics if requested
    if let Some(ref export_path) = args.output.export_stats {
        if let Err(e) = export_statistics(&stats, export_path, args) {
            if verbosity >= Verbosity::Normal {
                eprintln_colored(
                    args,
                    &format!("Warning: Failed to export statistics: {}", e),
                );
            }
        } else if verbosity >= Verbosity::Normal {
            println_colored(
                args,
                &format!("Statistics exported to {}", export_path.display()),
                Some(owo_colors::AnsiColors::Green),
            );
        }
    }

    // Signal failure via the process exit code when any file produced a
    // genuine solver/parse error. Previously the only way to get a non-zero
    // exit code on error was `--cicd-strict`; every other invocation
    // (including the plain default one a shell script or Makefile would
    // use) always exited 0 regardless of `stats.error_count`, so callers
    // checking `$?` could not detect failure at all. `--cicd` (without
    // `--cicd-strict`) keeps its own documented, already-handled exit-code
    // contract above and is left untouched here.
    if !args.analysis.cicd && stats.error_count > 0 {
        std::process::exit(1);
    }
}

/// Collect files from input paths, supporting glob patterns and recursive traversal
/// The SAT core's configuration for a CNF / DIMACS run: the preset's – the
/// CaDiCaL preset by default (folded 2026-09-16 by the powered experiment:
/// 0.842x conflicts geomean, 190/192 vs 189/192 solved, bootstrap sign
/// stable 200/200 at k>=10 – see the study addendum and
/// `precompile/../fold-power/power.tsv`; also the configuration the
/// SATCOMP standing table has always measured through `cnf_bench
/// PRESET=cadical`) – with the config-decomposition knobs on top, so
/// individual heuristic components can be isolated from the CLI exactly
/// like `BVE=` / `RESTART=` isolate them in cnf_bench.  (No
/// `cfg(feature = "std")` on the knobs: nixie-cli declares no `std`
/// feature, and such a gate once compiled the block out silently.)
///
/// `Err` carries the message for a preset that is not a SAT preset or does
/// not parse.  `main` rejects both for DIMACS files at the argument gate,
/// so the callers that see it are non-CLI ones reusing this path: they get
/// the report, never a guess.
fn sat_config_for(preset: Option<&str>) -> Result<nixie_sat::SolverConfig, String> {
    let mut sat_config = match preset.map(crate::parse_preset) {
        Some(Ok(crate::CliPreset::Sat(p))) => p.config(),
        Some(Ok(crate::CliPreset::Smt(_))) => {
            return Err(format!(
                "preset `{}` configures the SMT solver layer and has no effect on \
                 DIMACS/CNF input; use a SAT preset (default, industrial, random, \
                 cryptographic, hardware, aggressive, conservative, glucose, minisat, \
                 cadical)",
                preset.unwrap_or_default()
            ));
        }
        Some(Err(e)) => return Err(e),
        None => nixie_sat::ConfigPreset::CaDiCaL.config(),
    };
    if let Ok(v) = std::env::var("NIXIE_SAT_BVE") {
        sat_config.enable_bve = v != "0";
    }
    if let Ok(v) = std::env::var("NIXIE_SAT_RESTART") {
        sat_config.restart_strategy = match v.as_str() {
            "glucose" => nixie_sat::RestartStrategy::Glucose,
            "luby" => nixie_sat::RestartStrategy::Luby,
            "geometric" => nixie_sat::RestartStrategy::Geometric,
            "locallbd" => nixie_sat::RestartStrategy::LocalLbd,
            _ => sat_config.restart_strategy,
        };
    }
    if std::env::var("NIXIE_SAT_STABLE_POLARITY").as_deref() == Ok("0") {
        sat_config.random_polarity_prob_stable = Some(0.0);
    }
    if let Ok(v) = std::env::var("NIXIE_SAT_DELETION")
        && let Ok(n) = v.parse::<u64>()
    {
        sat_config.clause_deletion_threshold = n as usize;
    }
    Ok(sat_config)
}

fn collect_files(inputs: &[PathBuf], recursive: bool) -> Vec<PathBuf> {
    let mut files = Vec::new();

    for input in inputs {
        if input
            .to_str()
            .is_some_and(|s| s.contains('*') || s.contains('?'))
        {
            // Glob pattern
            if let Ok(glob) = Glob::new(input.to_str().unwrap_or("")) {
                let mut builder = GlobSetBuilder::new();
                builder.add(glob);
                if let Ok(set) = builder.build() {
                    let base_dir = input
                        .parent()
                        .filter(|&p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."));

                    let walker = if recursive {
                        WalkDir::new(base_dir)
                    } else {
                        WalkDir::new(base_dir).max_depth(1)
                    };

                    for entry in walker.into_iter().filter_map(Result::ok) {
                        if entry.file_type().is_file() {
                            let path = entry.path();
                            if set.is_match(path) {
                                files.push(path.to_path_buf());
                            }
                        }
                    }
                }
            }
        } else if input.is_dir() && recursive {
            // Recursive directory processing
            for entry in WalkDir::new(input)
                .into_iter()
                .filter_map(Result::ok)
                .filter(|e| e.file_type().is_file())
            {
                let path = entry.path();
                let ext = path.extension().and_then(|s| s.to_str());
                // Support SMT-LIB2, DIMACS, QDIMACS, and TPTP file extensions
                if matches!(
                    ext,
                    Some("smt2")
                        | Some("cnf")
                        | Some("qdimacs")
                        | Some("qcnf")
                        | Some("p")
                        | Some("tptp")
                ) {
                    files.push(path.to_path_buf());
                }
            }
        } else if input.is_file() {
            files.push(input.clone());
        }
    }

    files
}

/// Add another file-context's SAT solver counters into a running total.
///
/// Only the counters the CLI actually surfaces via `--stats`
/// (decisions/propagations/conflicts/restarts) are aggregated; the rest of
/// `nixie_solver::SolverStats` is left at its default value on the accumulator.
fn accumulate_sat_stats(
    total: &mut nixie_solver::SolverStats,
    file_stats: &nixie_solver::SolverStats,
) {
    total.decisions += file_stats.decisions;
    total.propagations += file_stats.propagations;
    total.propagations_inprocessing += file_stats.propagations_inprocessing;
    total.inprocessing_ns += file_stats.inprocessing_ns;
    total.conflicts += file_stats.conflicts;
    total.restarts += file_stats.restarts;
    total.embedded_conflicts += file_stats.embedded_conflicts;
    total.embedded_decisions += file_stats.embedded_decisions;
    total.embedded_propagations += file_stats.embedded_propagations;
    total.embedded_restarts += file_stats.embedded_restarts;
}

/// Process files sequentially with optional progress bar
///
/// Returns the per-file results together with the SAT solver counters
/// (decisions/propagations/conflicts/restarts) summed across every file,
/// since each file solves against its own freshly constructed `Context`
/// (see the loop below) rather than the caller's `_ctx`.
fn process_files_sequential(
    files: &[PathBuf],
    _ctx: &mut Context,
    args: &Args,
    verbosity: Verbosity,
    cache: &mut Option<cache::ResultCache>,
) -> (Vec<SolverResult>, nixie_solver::SolverStats) {
    // Show progress bar with ETA if requested
    let progress = if args.output.progress && verbosity >= Verbosity::Normal {
        let pb = ProgressBar::new(files.len() as u64);
        pb.set_style(
            ProgressStyle::default_bar()
                .template(
                    "[{elapsed_precise}] {bar:40.cyan/blue} {pos}/{len} [ETA: {eta_precise}] {msg}",
                )
                .unwrap_or_else(|_| ProgressStyle::default_bar())
                .progress_chars("=>-"),
        );
        Some(pb)
    } else {
        None
    };

    let mut results = Vec::new();
    let mut aggregated_sat_stats = nixie_solver::SolverStats::default();
    let start_time = Instant::now();

    for (idx, file) in files.iter().enumerate() {
        if let Some(ref pb) = progress {
            let avg_time_per_file = if idx > 0 {
                start_time.elapsed().as_secs() / idx as u64
            } else {
                0
            };
            let msg = if avg_time_per_file > 0 {
                format!("{} (~{}s/file)", file.display(), avg_time_per_file)
            } else {
                format!("{}", file.display())
            };
            pb.set_message(msg);
        }

        // Each file gets a completely fresh solver context to prevent state
        // from the previous file leaking into the next (issue #5 follow-up).
        let mut file_ctx = Context::new();
        if let Some(ref logic) = args.solve.logic
            && logic != "HORN"
            && let Err(e) = file_ctx.set_logic(logic)
        {
            eprintln!("error: {e}");
            std::process::exit(1);
        }
        // A domain-mismatched preset (e.g. `--preset cadical` on an SMT-LIB2
        // file) is a per-file outcome, not a batch abort: a mixed-format
        // invocation still solves every file the preset *does* apply to.
        if let Err(e) = apply_solver_options(&mut file_ctx, args) {
            results.push(SolverResult {
                file: Some(file.display().to_string()),
                result: String::new(),
                error: Some(e),
                time_ms: 0,
            });
            if let Some(ref pb) = progress {
                pb.inc(1);
            }
            continue;
        }
        // Under `--dashboard`, this file's search is the one on the page.
        dashboard::attach(&mut file_ctx);

        let result = process_single_file(file, &mut file_ctx, args, cache);
        accumulate_sat_stats(&mut aggregated_sat_stats, &file_ctx.stats());
        results.push(result);

        if let Some(ref pb) = progress {
            pb.inc(1);
        }
    }

    if let Some(pb) = progress {
        let total_time = start_time.elapsed();
        pb.finish_with_message(format!(
            "Completed {} files in {:.2}s (avg: {:.2}s/file)",
            files.len(),
            total_time.as_secs_f64(),
            total_time.as_secs_f64() / files.len() as f64
        ));
    }

    (results, aggregated_sat_stats)
}

/// Process files in parallel using rayon
///
/// Returns the per-file results together with the SAT solver counters
/// (decisions/propagations/conflicts/restarts) summed across every file, for
/// the same reason `process_files_sequential` does: each file solves against
/// its own freshly constructed `Context`, not the caller's `_ctx`.
fn process_files_parallel(
    files: &[PathBuf],
    _ctx: &Context,
    args: &Args,
    verbosity: Verbosity,
    _cache: &mut Option<cache::ResultCache>,
) -> (Vec<SolverResult>, nixie_solver::SolverStats) {
    let progress = if args.output.progress && verbosity >= Verbosity::Normal {
        let pb = ProgressBar::new(files.len() as u64);
        pb.set_style(
            ProgressStyle::default_bar()
                .template("[{elapsed_precise}] {bar:40.cyan/blue} {pos}/{len} [ETA: {eta_precise}] Parallel processing...")
                .unwrap_or_else(|_| ProgressStyle::default_bar())
                .progress_chars("=>-"),
        );
        Some(pb)
    } else {
        None
    };

    let per_file: Vec<(SolverResult, nixie_solver::SolverStats)> = files
        .par_iter()
        .map(|file| {
            let mut ctx = Context::new();
            if let Some(ref logic) = args.solve.logic
                && logic != "HORN"
                && let Err(e) = ctx.set_logic(logic)
            {
                // Preserve the closure's result shape: surface the
                // contract violation as the file's outcome line.
                eprintln!("error {}: {e}", file.display());
            }

            // Apply resource limits and options.  A domain-mismatched preset
            // is a per-file outcome (see the sequential path for rationale).
            let result = match apply_solver_options(&mut ctx, args) {
                Ok(()) => {
                    // Note: Cache not used in parallel mode to avoid synchronization overhead
                    process_single_file(file, &mut ctx, args, &mut None)
                }
                Err(e) => SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(e),
                    time_ms: 0,
                },
            };
            let file_stats = ctx.stats().clone();

            if let Some(ref pb) = progress {
                pb.inc(1);
            }

            (result, file_stats)
        })
        .collect();

    let mut results = Vec::with_capacity(per_file.len());
    let mut aggregated_sat_stats = nixie_solver::SolverStats::default();
    for (result, file_stats) in per_file {
        accumulate_sat_stats(&mut aggregated_sat_stats, &file_stats);
        results.push(result);
    }

    if let Some(pb) = progress {
        pb.finish_with_message("Done");
    }

    (results, aggregated_sat_stats)
}

/// Look `script` up in the result cache. A system clock that reads a time
/// before the Unix epoch leaves the cache no access time to record; that stops
/// the process with exit status 1 and a message.
fn cache_lookup(
    cache: &mut cache::ResultCache,
    script: &str,
    args: &Args,
) -> Option<cache::CacheEntry> {
    match cache.get(script) {
        Ok(entry) => entry,
        Err(e) => exit_on_cache_clock_error(args, &e),
    }
}

/// Report a result-cache clock failure and exit with status 1.
fn exit_on_cache_clock_error(args: &Args, error: &str) -> ! {
    eprintln_colored(args, &format!("Error: result cache unavailable: {error}"));
    std::process::exit(1);
}

/// Process a single file and return the result
fn process_single_file(
    file: &Path,
    ctx: &mut Context,
    args: &Args,
    cache: &mut Option<cache::ResultCache>,
) -> SolverResult {
    let start = Instant::now();

    // Determine input format
    let use_dimacs = args.solve.dimacs
        || args.solve.input_format == Some(InputFormat::Dimacs)
        || file.extension().and_then(|s| s.to_str()) == Some("cnf");

    let use_qdimacs = args.solve.input_format == Some(InputFormat::Qdimacs)
        || file.extension().and_then(|s| s.to_str()) == Some("qdimacs")
        || file.extension().and_then(|s| s.to_str()) == Some("qcnf");

    let use_tptp = args.solve.input_format == Some(InputFormat::Tptp)
        || file.extension().and_then(|s| s.to_str()) == Some("p")
        || file.extension().and_then(|s| s.to_str()) == Some("tptp");

    // MaxSAT through nixie-opt (issue #66): WCNF input, or DIMACS input
    // under `--optimize` (every clause soft at weight 1 is what `--optimize`
    // means for a plain CNF – the MaxSAT reader accepts the plain form).
    let use_maxsat = args.solve.maxsat
        || args.solve.input_format == Some(InputFormat::Wcnf)
        || file.extension().and_then(|s| s.to_str()) == Some("wcnf")
        || (args.solve.optimize && use_dimacs);
    if use_maxsat {
        // A MaxSAT answer carries its model, as a DIMACS solver prints it.
        // Under the timeout supervisor the child's `args.solve.timeout` is zero; the
        // limit the parent enforces is kept for the solvers that can stop
        // early with an answer.
        let timeout = if args.solve.timeout > 0 {
            args.solve.timeout
        } else {
            crate::SUPERVISED_TIMEOUT_SECS.load(std::sync::atomic::Ordering::Relaxed)
        };
        return crate::maxsat::solve_wcnf_file(file, true, timeout)
            .map(|out| SolverResult {
                file: Some(file.display().to_string()),
                result: match &out.model {
                    Some(m) => format!("{}\n{}", out.verdict, m),
                    None => out.verdict,
                },
                error: None,
                time_ms: start.elapsed().as_millis(),
            })
            .unwrap_or_else(|e| SolverResult {
                file: Some(file.display().to_string()),
                result: String::new(),
                error: Some(e),
                time_ms: start.elapsed().as_millis(),
            });
    }

    // Preset-domain gate: a SAT-core preset (`--preset cadical`, …) only
    // configures the DIMACS fast path below.  Every other route (SMT-LIB2,
    // TPTP, QDIMACS, and the CNF-with-model-output SMT route) runs the
    // SMT solver stack, where such a preset has nothing to configure.
    // Reject it as this file's outcome instead of silently ignoring it –
    // the batch keeps solving the files the preset *does* apply to.
    if !use_dimacs
        && matches!(
            args.solve.preset.as_deref().map(crate::parse_preset),
            Some(Ok(crate::CliPreset::Sat(_)))
        )
    {
        return SolverResult {
            file: Some(file.display().to_string()),
            result: String::new(),
            error: Some(format!(
                "preset `{}` configures the SAT core and only applies to \
                 DIMACS/CNF input (`--dimacs`); it has no effect on SMT-LIB2 input",
                args.solve.preset.as_deref().unwrap_or_default()
            )),
            time_ms: start.elapsed().as_millis(),
        };
    }

    if use_tptp {
        // The TPTP front end is a feature of the binary (ADR 0013): a file
        // that selects it is refused by name in a build without it, never
        // read as SMT-LIB.
        #[cfg(not(feature = "tptp"))]
        {
            let _ = start;
            SolverResult {
                file: Some(file.display().to_string()),
                result: String::new(),
                error: Some(
                    "`--input-format tptp` and `.p`/`.tptp` files need the `tptp` feature; \
                     rebuild with `--features tptp`"
                        .to_string(),
                ),
                time_ms: 0,
            }
        }
        // Parse TPTP format
        #[cfg(feature = "tptp")]
        {
            let file_handle = match fs::File::open(file) {
                Ok(f) => f,
                Err(e) => {
                    return SolverResult {
                        file: Some(file.display().to_string()),
                        result: String::new(),
                        error: Some(format!("Failed to open file: {}", e)),
                        time_ms: start.elapsed().as_millis(),
                    };
                }
            };

            let reader = BufReader::new(file_handle);
            let problem = match tptp::TptpParser::parse_reader(reader) {
                Ok(p) => p,
                Err(e) => {
                    return SolverResult {
                        file: Some(file.display().to_string()),
                        result: String::new(),
                        error: Some(format!("Failed to parse TPTP: {}", e)),
                        time_ms: start.elapsed().as_millis(),
                    };
                }
            };

            // Track if there's a conjecture for proper SZS status formatting
            let has_conjecture = problem.has_conjecture();

            // Convert to SMT-LIB2 and solve
            let script = problem.to_smtlib2();
            let result = execute_and_format(ctx, &script, args);

            // Format output based on args
            let formatted_result = if args.output.tptp_output {
                tptp::format_tptp_result(&result, has_conjecture)
            } else {
                result.clone()
            };

            let time_ms = start.elapsed().as_millis();

            SolverResult {
                file: Some(file.display().to_string()),
                result: formatted_result,
                error: if result.starts_with("(error") {
                    Some(result)
                } else {
                    None
                },
                time_ms,
            }
        }
    } else if use_qdimacs {
        // Parse QDIMACS format
        let file_handle = match fs::File::open(file) {
            Ok(f) => f,
            Err(e) => {
                return SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(format!("Failed to open file: {}", e)),
                    time_ms: start.elapsed().as_millis(),
                };
            }
        };

        let reader = BufReader::new(file_handle);
        let qcnf = match dimacs::QDimacsCnf::parse(reader) {
            Ok(c) => c,
            Err(e) => {
                return SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(format!("Failed to parse QDIMACS: {}", e)),
                    time_ms: start.elapsed().as_millis(),
                };
            }
        };

        // Convert to SMT-LIB2 and solve
        let script = dimacs::qdimacs_to_smtlib2(&qcnf);
        let result = execute_and_format(ctx, &script, args);

        let time_ms = start.elapsed().as_millis();

        SolverResult {
            file: Some(file.display().to_string()),
            result: result.clone(),
            error: if result.starts_with("(error") {
                Some(result)
            } else {
                None
            },
            time_ms,
        }
    } else if use_dimacs {
        // Parse DIMACS CNF format
        let file_handle = match fs::File::open(file) {
            Ok(f) => f,
            Err(e) => {
                return SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(format!("Failed to open file: {}", e)),
                    time_ms: start.elapsed().as_millis(),
                };
            }
        };

        // Fast-path decision is purely argument-based, so it is hoisted
        // above the parse: the fast path scans the file byte-level into a
        // FLAT literal stream (`FlatCnf` – no per-clause Vecs, no
        // line-based UTF-8 machinery; those cost ~70 % of whole-run wall
        // on the 544 MB parse anatomy), then runs the identical
        // upfront-var-creation + in-order `add_clause` sequence the
        // `Vec<Vec<i32>>` path ran – bit-identical trajectories by
        // construction (verified on the perf-gate corpus).
        let fast_path_ok = !args.analysis.analyze
            && !args.analysis.classify
            && !args.analysis.dependencies
            && !args.analysis.dependencies_detailed
            && args.analysis.dependencies_export.is_none()
            && !args.analysis.diagnostic
            && args.analysis.diagnostic_export.is_none()
            && !args.output.format_smtlib
            && !args.solve.validate_only
            && !args.output.dimacs_output; // `v`-line models come from the SMT path
        if fast_path_ok {
            if dashboard::run_cancelled() {
                return not_solved_after_cancel(file);
            }
            let flat = {
                // mmap first: zero-copy scan straight off the page cache
                // (no 531 MB heap copy on the anatomy class – that copy
                // was ~130k of the 484k anonymous-page faults behind the
                // sys-time wall).  Any mmap failure – empty file,
                // non-regular, fs without mapping – falls back to the
                // buffered reader path; parse semantics and every error
                // message are identical either way.
                let parsed = match unsafe { memmap2::Mmap::map(&file_handle) } {
                    Ok(mapping) => dimacs::FlatCnf::scan_bytes(&mapping),
                    Err(_) => {
                        let reader = BufReader::new(&file_handle);
                        let size_hint = file_handle.metadata().map(|m| m.len()).unwrap_or(0);
                        dimacs::FlatCnf::scan_sized(reader, size_hint)
                    }
                };
                match parsed {
                    Ok(f) => f,
                    Err(e) => {
                        return SolverResult {
                            file: Some(file.display().to_string()),
                            result: String::new(),
                            error: Some(format!("Failed to parse DIMACS: {}", e)),
                            time_ms: start.elapsed().as_millis(),
                        };
                    }
                }
            };
            // Default = the CaDiCaL preset (folded 2026-09-16 by the
            // powered experiment; see the study and config_presets.rs).
            let sat_config = match sat_config_for(args.solve.preset.as_deref()) {
                Ok(config) => config,
                Err(msg) => {
                    return SolverResult {
                        file: Some(file.display().to_string()),
                        result: String::new(),
                        error: Some(msg),
                        time_ms: start.elapsed().as_millis(),
                    };
                }
            };
            // `with_env_overrides` carries the process's knob table, the
            // `NIXIE_SAT_SEED` row included (seed replication,
            // agent/memory/guides/benchmarking.md §power): the core takes
            // its seed at its construction, as the SMT path's core does.
            let mut sat = nixie_sat::Solver::with_config(sat_config.with_env_overrides());
            sat.new_vars_bulk(flat.num_vars);
            // Bulk-load shape: reserve the id slots and the arena backing
            // from the header counts (the flat stream's exact literal
            // total sizes the arena without guessing), and defer the BIG
            // edges to one exact-size materialization at the end - the
            // same pair `DimacsParser::parse_reader` uses.  Allocation
            // shape only; trajectories are bit-identical.
            sat.reserve_clause_slots(flat.num_clauses);
            sat.reserve_clause_bytes(
                flat.lits.len().saturating_mul(4) + flat.num_clauses.saturating_mul(16),
            );
            // Commit-B slice 6: defer long-clause watcher attach to one
            // counting-sort build after the load (no-op on the default
            // `Vec` path – bit-identical; kills the per-literal overflow
            // allocation storm in `NIXIE_CSR_B=1` mode).
            sat.begin_deferred_watches();
            // The deferred-BIG pair (validated bit-identical in the CSR
            // campaign; the producer side was never wired): binaries skip
            // their per-clause BIG edge inserts (the ensure_codes growth
            // cluster, 5.3% of the load-path profile on the 531 MB
            // anatomy) and solve-entry materializes the graph in one
            // exact-size counting-sort build from the arena.
            sat.begin_deferred_big();
            let deadline = if args.solve.timeout > 0 {
                std::time::Instant::now()
                    .checked_add(std::time::Duration::from_secs(args.solve.timeout))
            } else {
                None
            };
            // The interrupt flag: the live dashboard's own when one is
            // serving – it watches the deadline on that flag, too – and
            // otherwise one only when something will raise it. A search with
            // no deadline reads none, and spends nothing on one.
            if dashboard::arm_sat(&mut sat, deadline).is_none()
                && let Some(d) = deadline
            {
                let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
                sat.set_interrupt(std::sync::Arc::clone(&flag));
                // Watchdog: flip the interrupt flag at the deadline so the
                // search returns `Unknown` (never a fabricated verdict).
                std::thread::spawn(move || {
                    let now = std::time::Instant::now();
                    if now < d {
                        std::thread::sleep(d - now);
                    }
                    flag.store(true, std::sync::atomic::Ordering::Relaxed);
                });
            }
            dashboard::begin_sat(&nixie_sat::SolverStats::default());
            // Walk the flat stream: each run of non-zero literals up to its
            // `0` terminator is one clause, in file order – the exact
            // sequence the `Vec<Vec<i32>>` path produced.
            let mut verdict = None;
            let mut clause: Vec<i32> = Vec::new();
            // Reused literal buffer: one allocation for the whole load
            // instead of a fresh `Vec` per clause (25M transient allocs on
            // the big normalised instances were pure allocator churn).
            let mut lits: Vec<nixie_sat::Lit> = Vec::new();
            for &lit in &flat.lits {
                if lit == 0 {
                    if clause.is_empty() {
                        verdict = Some("unsat");
                        break;
                    }
                    lits.clear();
                    lits.extend(clause.iter().map(|&l| {
                        let v = nixie_sat::Var(l.unsigned_abs() - 1);
                        if l > 0 {
                            nixie_sat::Lit::pos(v)
                        } else {
                            nixie_sat::Lit::neg(v)
                        }
                    }));
                    sat.add_clause(lits.iter().copied());
                    clause.clear();
                } else {
                    clause.push(lit);
                }
            }
            sat.finish_deferred_watches();
            let result = match verdict {
                Some(v) => v.to_string(),
                None => match sat.solve() {
                    nixie_sat::SolverResult::Sat => "sat".to_string(),
                    nixie_sat::SolverResult::Unsat => "unsat".to_string(),
                    nixie_sat::SolverResult::Unknown => "unknown".to_string(),
                },
            };
            ctx.absorb_sat_stats(sat.stats());
            dashboard::finish_sat(sat.stats());
            let time_ms = start.elapsed().as_millis();
            // Skip the solver's teardown: its drop is millions of small
            // deallocations (the per-literal watch `Vec`s alone) – measured
            // 7.45% of the whole run on the 531 MB load anatomy – and the
            // process is past every consumer of the solver's state (stats
            // absorbed above; the arena and lists hold no resources but
            // memory, which the OS reclaims).  `mem::forget` leaks by
            // design; multi-file batches pay one solver-footprint per file,
            // the documented trade for the teardown win.
            std::mem::forget(sat);
            return SolverResult {
                file: Some(file.display().to_string()),
                result,
                error: None,
                time_ms,
            };
        }
        let reader = BufReader::new(file_handle);
        let cnf = match dimacs::DimacsCnf::parse(reader) {
            Ok(c) => c,
            Err(e) => {
                return SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(format!("Failed to parse DIMACS: {}", e)),
                    time_ms: start.elapsed().as_millis(),
                };
            }
        };

        // Pure-CNF fast path: feed the SAT core directly.
        //
        // A DIMACS file is a purely Boolean problem, so round-tripping it
        // through an SMT-LIB2 string, the SMT parser, term interning and the
        // CDCL(T) theory layer buys nothing but overhead (and re-orders
        // variables through the Tseitin encoder).  `Solver::solve` on the raw
        // clause set runs the full pre-search pipeline (BVE, failed-literal
        // probing, subsumption, lucky phases) and the shared CDCL loop.
        // The verdict is identical by construction: same clauses, same
        // solver; the SMT encoding of a CNF is the identity.
        // Interactive modes (analyze/classify/diagnostic/…) still take the
        // SMT-LIB2 route below, as does anything needing a model, since the
        // fast path only produces a verdict.
        let fast_path_ok = !args.analysis.analyze
            && !args.analysis.classify
            && !args.analysis.dependencies
            && !args.analysis.dependencies_detailed
            && args.analysis.dependencies_export.is_none()
            && !args.analysis.diagnostic
            && args.analysis.diagnostic_export.is_none()
            && !args.output.format_smtlib
            && !args.solve.validate_only
            && !args.output.dimacs_output; // `v`-line models come from the SMT path
        let result = if fast_path_ok {
            if dashboard::run_cancelled() {
                return not_solved_after_cancel(file);
            }
            // NOTE on `enable_bve`: the fast-path *default* below keeps BVE
            // off.  BVE's historical false-UNSAT on satisfiable input
            // (`summle_X4044…cnf`: the elimination/unit-cascade pass derived
            // a spurious level-0 conflict) was fixed by the 2026-08-17
            // six-bug sweep; since then the CaDiCaL preset deliberately
            // ships `enable_bve: true` (landed in `0ed8543`, then
            // accidentally reverted by an SBVA-commit regex and caught by a
            // differential canary – see `config_presets.rs`).  Preset
            // configs selected via `--preset` are applied verbatim, so
            // `--preset cadical` runs with BVE on, exactly like the
            // `cnf_bench PRESET=cadical` configuration the SATCOMP standing
            // table measures.  `tests/cli_integration.rs::
            // dimacs_preset_cadical_summle_x4044_stays_sat` guards the
            // reproducer through this very CLI path.
            // `--preset <sat-name>` selects the SAT-core configuration
            // (e.g. `--preset cadical`, the configuration the SATCOMP
            // standing table measures through `cnf_bench`).  The preset's
            // config is used verbatim – selecting a preset is an explicit
            // user decision about the search, including its inprocessing
            // schedule.  Without `--preset`, the fast-path default below
            // stays exactly as it was.  SMT-layer preset names (fast/
            // balanced/thorough/minimal) configure `Context` options the
            // fast path never consults: honoring one here would be a
            // silent no-op, so reject it as a per-file error instead.
            let sat_config = match sat_config_for(args.solve.preset.as_deref()) {
                Ok(config) => config,
                Err(msg) => {
                    return SolverResult {
                        file: Some(file.display().to_string()),
                        result: String::new(),
                        error: Some(msg),
                        time_ms: start.elapsed().as_millis(),
                    };
                }
            };
            // `with_env_overrides` carries the process's knob table, the
            // `NIXIE_SAT_SEED` row included (seed replication,
            // agent/memory/guides/benchmarking.md §power – a single
            // trajectory is one sample of a chaotic system): the core takes
            // its seed at its construction, as the SMT path's core does.
            let mut sat = nixie_sat::Solver::with_config(sat_config.with_env_overrides());
            for _ in 0..cnf.num_vars {
                sat.new_var();
            }
            let deadline = if args.solve.timeout > 0 {
                std::time::Instant::now()
                    .checked_add(std::time::Duration::from_secs(args.solve.timeout))
            } else {
                None
            };
            // The interrupt flag: the live dashboard's own when one is
            // serving – it watches the deadline on that flag, too – and
            // otherwise one only when something will raise it. A search with
            // no deadline reads none, and spends nothing on one.
            if dashboard::arm_sat(&mut sat, deadline).is_none()
                && let Some(d) = deadline
            {
                let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
                sat.set_interrupt(std::sync::Arc::clone(&flag));
                // Watchdog: flip the interrupt flag at the deadline so the
                // search returns `Unknown` (never a fabricated verdict).
                std::thread::spawn(move || {
                    let now = std::time::Instant::now();
                    if now < d {
                        std::thread::sleep(d - now);
                    }
                    flag.store(true, std::sync::atomic::Ordering::Relaxed);
                });
            }
            dashboard::begin_sat(&nixie_sat::SolverStats::default());
            for clause in &cnf.clauses {
                if clause.is_empty() {
                    // The empty clause (falsum) – see `to_smtlib2`.
                    dashboard::finish_sat(sat.stats());
                    let result = String::from("unsat");
                    let time_ms = start.elapsed().as_millis();
                    return SolverResult {
                        file: Some(file.display().to_string()),
                        result: result.clone(),
                        error: None,
                        time_ms,
                    };
                }
                let lits: Vec<nixie_sat::Lit> = clause
                    .iter()
                    .map(|&l| {
                        let v = nixie_sat::Var(l.unsigned_abs() - 1);
                        if l > 0 {
                            nixie_sat::Lit::pos(v)
                        } else {
                            nixie_sat::Lit::neg(v)
                        }
                    })
                    .collect();
                sat.add_clause(lits);
            }
            let verdict = match sat.solve() {
                nixie_sat::SolverResult::Sat => "sat",
                nixie_sat::SolverResult::Unsat => "unsat",
                nixie_sat::SolverResult::Unknown => "unknown",
            };
            // Report the work that actually happened: `--stats` (and the
            // perf landing gate, `bench/perf_gate/run_gate.sh`) read the
            // context's counters, which were zero for DIMACS fast-path
            // files before this absorption.
            ctx.absorb_sat_stats(sat.stats());
            dashboard::finish_sat(sat.stats());
            verdict.to_string()
        } else {
            let script = dimacs::cnf_to_smtlib2(&cnf);
            execute_and_format(ctx, &script, args)
        };

        // Format output based on args
        let formatted_result = if args.output.dimacs_output {
            format_dimacs_output(&result, cnf.num_vars)
        } else {
            result.clone()
        };

        let time_ms = start.elapsed().as_millis();

        SolverResult {
            file: Some(file.display().to_string()),
            result: formatted_result.clone(),
            error: if result.starts_with("(error") {
                Some(result)
            } else {
                None
            },
            time_ms,
        }
    } else {
        // Standard SMT-LIB2 format
        let script = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                return SolverResult {
                    file: Some(file.display().to_string()),
                    result: String::new(),
                    error: Some(format!("Failed to read file: {}", e)),
                    time_ms: start.elapsed().as_millis(),
                };
            }
        };

        // Check cache first
        if let Some(cache_ref) = cache
            && let Some(cached_entry) = cache_lookup(cache_ref, &script, args)
        {
            return SolverResult {
                file: Some(file.display().to_string()),
                result: cached_entry.result.clone(),
                error: if cached_entry.result.starts_with("(error") {
                    Some(cached_entry.result)
                } else {
                    None
                },
                time_ms: cached_entry.time_ms,
            };
        }

        let result = execute_and_format(ctx, &script, args);
        let time_ms = start.elapsed().as_millis();

        // Store in cache if enabled
        if let Some(cache_ref) = cache
            && let Err(e) = cache_ref.put(&script, &result, time_ms)
        {
            exit_on_cache_clock_error(args, &e);
        }

        SolverResult {
            file: Some(file.display().to_string()),
            result: result.clone(),
            error: if result.starts_with("(error") {
                Some(result)
            } else {
                None
            },
            time_ms,
        }
    }
}

/// Process input from stdin
pub(crate) fn run_stdin(ctx: &mut Context, args: &Args, verbosity: Verbosity) {
    if verbosity >= Verbosity::Verbose {
        eprintln_colored(args, "Reading from stdin...");
    }

    let stdin = io::stdin();
    let mut script = String::new();

    for line in stdin.lock().lines() {
        match line {
            Ok(l) => {
                script.push_str(&l);
                script.push('\n');
            }
            Err(e) => {
                eprintln_colored(args, &format!("Error reading stdin: {}", e));
                std::process::exit(1);
            }
        }
    }

    let track_memory = args.output.memory;

    let start = Instant::now();
    let result = execute_and_format(ctx, &script, args);
    let time_ms = start.elapsed().as_millis();

    // Collect process-scope RSS after solving – current + OS-level peak (VmHWM on Linux).
    let (memory_bytes, peak_memory) = if track_memory {
        memory::rss_and_peak()
    } else {
        (0, 0)
    };

    let solver_result = SolverResult {
        file: None,
        result: result.clone(),
        error: if result.starts_with("(error") {
            Some(result)
        } else {
            None
        },
        time_ms,
    };

    // Collect SAT solver statistics
    let sat_stats = ctx.stats();

    let stats = SolverStats {
        execution_time_ms: time_ms,
        files_processed: 1,
        memory_bytes,
        peak_memory_bytes: peak_memory,
        success_count: if solver_result.error.is_none() { 1 } else { 0 },
        error_count: if solver_result.error.is_some() { 1 } else { 0 },
        profiling_data: if args.output.profile {
            Some(vec![ProfilingData {
                operation: "stdin".to_string(),
                duration_us: time_ms * 1000,
                memory_delta_bytes: memory_bytes as i64,
            }])
        } else {
            None
        },
        avg_time_per_file_ms: time_ms,
        min_time_ms: time_ms,
        max_time_ms: time_ms,
        decisions: sat_stats.decisions,
        propagations: sat_stats.propagations,
        propagations_inprocessing: sat_stats.propagations_inprocessing,
        inprocessing_ns: sat_stats.inprocessing_ns,
        conflicts: sat_stats.conflicts,
        restarts: sat_stats.restarts,
        embedded_conflicts: sat_stats.embedded_conflicts,
        embedded_decisions: sat_stats.embedded_decisions,
        embedded_propagations: sat_stats.embedded_propagations,
        embedded_restarts: sat_stats.embedded_restarts,
    };

    output_results(&[solver_result], args, &stats);

    if (args.output.time || args.output.memory || args.output.stats) && !args.output.smtcomp {
        print_statistics(&stats, args);
    }
}

/// Watch files for changes and automatically reprocess
pub(crate) fn run_watch(ctx: &mut Context, args: &Args, verbosity: Verbosity) {
    let files = collect_files(&args.input, args.recursive);

    if files.is_empty() {
        eprintln_colored(args, "No files found to watch");
        std::process::exit(1);
    }

    if verbosity >= Verbosity::Normal {
        println_colored(
            args,
            &format!("Watching {} file(s) for changes...", files.len()),
            Some(owo_colors::AnsiColors::Cyan),
        );
    }

    let (tx, rx) = channel();

    let mut watcher = notify::recommended_watcher(move |res| {
        if let Ok(event) = res {
            let _ = tx.send(event);
        }
    })
    .unwrap_or_else(|e| {
        eprintln_colored(args, &format!("Failed to create watcher: {}", e));
        std::process::exit(1);
    });

    for file in &files {
        if let Err(e) = watcher.watch(file, RecursiveMode::NonRecursive) {
            eprintln_colored(args, &format!("Failed to watch {}: {}", file.display(), e));
        }
    }

    // Initial run
    run_files(ctx, args, verbosity);

    loop {
        match rx.recv() {
            Ok(_event) => {
                if verbosity >= Verbosity::Normal {
                    println_colored(args, "\n--- File changed, rerunning ---", None);
                }
                run_files(ctx, args, verbosity);
            }
            Err(e) => {
                eprintln_colored(args, &format!("Watch error: {}", e));
                break;
            }
        }
    }
}
