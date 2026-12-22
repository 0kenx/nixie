//! Differential-test the lasso search's strong-fairness pruning (issue
//! #112) against the restriction search it replaces: on seeded random
//! machines with weak and strong fairness, both searches run and their
//! lassos are compared inside the prover (`Bmc::set_fair_cross_check`); a
//! disagreement comes back as `Unknown` by name.  Every reported lasso is
//! replayed by the evaluator as every proof's is.
//!
//! Usage: `cargo run -p nixie-tla-check --example fairdiff -- [seeds]`
//! (`seeds` default 4 000).  Prints the outcome tally, the search counters
//! summed over the run, and the seventeen-instance models: a proof and a
//! counterexample, which the restriction search declined by name before.

use std::collections::BTreeMap;

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SpecRoles};
use nixie_tla_check::temporal::Stuttering;
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// A small deterministic generator (xorshift64*), so a seed names a machine.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A seeded machine: `n` states, a set of edges as named actions, each
/// action weak, strong or unassumed, and an eventual property.
fn machine(seed: u64) -> (String, String, String) {
    let mut rng = Rng::new(seed);
    let n = 1 + rng.below(6) as usize;
    let density = 2 + rng.below(3); // of 6: the chance an ordered pair is an edge
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for s in 0..n {
        for t in 0..n {
            if s != t && rng.below(6) < density {
                edges.push((s, t));
            }
        }
    }
    // At least one edge, so the machine moves.
    if edges.is_empty() {
        edges.push((0, n - 1));
    }
    let mut src = String::from("----- MODULE Fair ----\nVARIABLE x\n");
    src.push_str(&format!("Init == x = {}\n", rng.below(n as u64)));
    let mut next = Vec::new();
    let mut spec = Vec::new();
    for (k, &(s, t)) in edges.iter().enumerate() {
        src.push_str(&format!("A{k} == x = {s} /\\ x' = {t}\n"));
        next.push(format!("A{k}"));
        match rng.below(3) {
            0 => spec.push(format!("WF_x(A{k})")),
            1 => spec.push(format!("SF_x(A{k})")),
            _ => {}
        }
    }
    src.push_str(&format!("Next == {}\n", next.join(" \\/ ")));
    src.push_str(&format!(
        "Spec == Init /\\ [][Next]_x{}\n",
        if spec.is_empty() {
            String::new()
        } else {
            format!(" /\\ {}", spec.join(" /\\ "))
        }
    ));
    let p = rng.below(n as u64);
    let q = rng.below(n as u64);
    let (prop, name) = match rng.below(3) {
        0 => (format!("P{} == []<>(x = {p})", p), format!("P{p}")),
        1 => (
            format!("P == []<>(x = {p}) /\\ []<>(x = {q})"),
            "P".to_string(),
        ),
        _ => (
            format!("P == []([]<>(x = {p}) => <>(x = {q}))"),
            "P".to_string(),
        ),
    };
    src.push_str(&prop);
    src.push_str("\n====\n");
    let cfg = "SPECIFICATION Spec\n".to_string();
    (src, cfg, name)
}

fn prove(src: &str, cfg: &str, prop: &str, max_states: usize) -> Result<(Outcome, Bmc), String> {
    let parsed = nixie_tla_syntax::parse_file(src).map_err(|e| format!("parses: {e}"))?;
    let spec = LoadedSpec::single(parsed);
    let module = spec.root_module().ok_or("has a root module")?;
    let config = nixie_tla_syntax::parse_config(cfg).map_err(|e| format!("config: {e}"))?;
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        return Err("the configuration names a SPECIFICATION".into());
    };
    let form =
        nixie_tla_syntax::safety_form(&spec, module, &nixie_tla_syntax::check_spec(&spec), name)
            .map_err(|e| format!("decomposes: {e}"))?;
    let roles = SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: std::slice::from_ref(&prop),
        constraints: &[],
        subscript: form
            .subscript
            .map(|expr| nixie_tla_syntax::RoleSource::Expr {
                expr,
                home: form.home(),
                // Read through the instance the roles are, when they are.
                through: form.through().to_vec(),
            }),
    };
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare_temporal_spec(
        &spec,
        module,
        roles,
        prop,
        &form.fairness,
        &config,
        Stuttering::Allowed,
        &mut tm,
    )
    .map_err(|e| format!("prepares: {e}"))?;
    bmc.set_check_deadlocks(false);
    bmc.set_fair_cross_check(true);
    let outcome = bmc
        .prove(max_states, &mut tm)
        .map_err(|e| format!("proves: {e}"))?;
    Ok((outcome, bmc))
}

/// A ring of `n` states whose `n - 1` steps are strongly fair and the last
/// weakly: only the ring itself is a fair cycle, so the ring visits every
/// state (`Ring` holds) and a state off the ring is never visited
/// (`Elsewhere` fails).  The restriction search declined both by name.
fn ring(n: usize, strong: usize) -> String {
    let mut src = format!("----- MODULE Ring{n} ----\nVARIABLE x\nInit == x = 0\n");
    let mut steps = Vec::new();
    let mut fairness = Vec::new();
    for i in 0..n {
        src.push_str(&format!("S{i} == x = {i} /\\ x' = {}\n", (i + 1) % n));
        steps.push(format!("S{i}"));
        fairness.push(if i < strong {
            format!("SF_x(S{i})")
        } else {
            format!("WF_x(S{i})")
        });
    }
    src.push_str(&format!("Next == {}\n", steps.join(" \\/ ")));
    src.push_str(&format!(
        "Spec == Init /\\ [][Next]_x /\\ {}\n",
        fairness.join(" /\\ ")
    ));
    src.push_str(&format!(
        "Ring == []<>(x = 0)\nElsewhere == []<>(x = {n})\n====\n"
    ));
    src
}

fn main() {
    let seeds: u64 = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(4_000);
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    let (mut scc, mut removed, mut tried, mut skipped) = (0u64, 0u64, 0u64, 0u64);
    let mut disagreements = 0usize;
    let mut violations = 0usize;
    let mut lassos = 0usize;
    for seed in 0..seeds {
        let (src, cfg, prop) = machine(seed);
        let (outcome, bmc) = match prove(&src, &cfg, &prop, 1_000) {
            Ok(r) => r,
            Err(e) => {
                *tally.entry(format!("error: {e}")).or_default() += 1;
                continue;
            }
        };
        if let Some(s) = bmc.search_stats() {
            scc += s.scc_runs;
            removed += s.vertices_removed;
            tried += s.masks_tried;
            skipped += s.masks_skipped;
        }
        match &outcome {
            Outcome::Proved { .. } => {
                *tally.entry("proved".into()).or_default() += 1;
                if bmc.counterexample().is_some() {
                    *tally
                        .entry("ERROR a proof with a counterexample".into())
                        .or_default() += 1;
                }
            }
            Outcome::Violation { step: k } => {
                violations += 1;
                *tally.entry(format!("violation (steps {k})")).or_default() += 1;
                if bmc.counterexample().is_some() {
                    lassos += 1;
                } else {
                    *tally
                        .entry("ERROR a violation without a lasso".into())
                        .or_default() += 1;
                }
            }
            Outcome::Unknown(why) => {
                if why.contains("disagrees") {
                    disagreements += 1;
                    println!("seed {seed}: {why}\n{src}");
                }
                *tally.entry(format!("unknown: {why}")).or_default() += 1;
            }
            other => {
                *tally.entry(format!("other: {other:?}")).or_default() += 1;
            }
        }
    }
    println!("seeds {seeds}: {tally:?}");
    println!(
        "search: scc runs {scc}, states removed {removed}, restrictions tried {tried}, skipped {skipped}; {violations} violations, {lassos} with a replayed lasso, {disagreements} disagreements"
    );

    for (n, strong, prop, expect) in [
        (18usize, 17usize, "Ring", "proved"),
        (18, 17, "Elsewhere", "violation"),
        (3, 2, "Ring", "proved"),
    ] {
        let src = ring(n, strong);
        match prove(&src, "SPECIFICATION Spec\n", prop, 1_000) {
            Ok((o, bmc)) => {
                let got = match &o {
                    Outcome::Proved { states } => format!("proved ({states} states)"),
                    Outcome::Violation { step } => format!("violation (step {step})"),
                    Outcome::Unknown(why) => format!("unknown: {why}"),
                    other => format!("{other:?}"),
                };
                let s = bmc.search_stats().map(|s| {
                    (
                        s.scc_runs,
                        s.vertices_removed,
                        s.masks_tried,
                        s.masks_skipped,
                    )
                });
                println!("ring {n} with {strong} strong, {prop}: {got} [expected {expect}] {s:?}");
            }
            Err(e) => println!("ring {n} with {strong} strong, {prop}: error {e}"),
        }
    }
}
