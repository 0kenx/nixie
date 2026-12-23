//! Try to bounded-model-check every module in the corpus, and tally why not.
//!
//! The point is the *breakdown*: it sizes the remaining work by naming which
//! construct blocks each specification, rather than reporting a single
//! coverage number that says nothing about what to build next.
//!
//! Usage: `cargo run -p nixie-tla-check --example bmccheck -- FILE...`

use std::collections::BTreeMap;

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SetupError, Verification};

/// Names specifications conventionally use, most specific first.
const INITS: &[&str] = &["Init", "Initial", "InitialState"];
const NEXTS: &[&str] = &["Next", "Step", "Trans"];
const INVS: &[&str] = &["Inv", "Invariant", "TypeOK", "TypeInvariant", "Safety"];
/// Apalache's constant-initializer convention (`--cinit=ConstInit`). A
/// specification that pins its constants here carries no `ASSUME`, so ignoring
/// it makes every constant arbitrary and manufactures counterexamples.
const CINITS: &[&str] = &["ConstInit", "CInit", "ConstantInit"];

fn main() {
    let lib = std::env::var("NIXIE_TLA_LIB").ok();
    let depth: u32 = std::env::var("NIXIE_BMC_DEPTH")
        .ok()
        .and_then(|d| d.parse().ok())
        .unwrap_or(4);

    let mut modules = 0usize;
    let mut with_triple = 0usize;
    // Modules the convention (or the configuration) gives no roles, or that
    // do not load: counted, and named per file in list mode.
    let mut no_roles = 0usize;
    let mut with_cfg = 0usize;
    let no_cfg = std::env::var("NIXIE_BMC_NO_CFG").is_ok_and(|v| v == "1");
    // `NIXIE_BMC_PARANOID=1`: the frame containment obligation at every step
    // (issue #20, step 6 – `Bmc::set_paranoid`). The fixpoint argument in
    // `frames.rs` says no framed variable ever escapes its universe; this
    // asks the solver to agree on every specification of the corpus, and a
    // `Sat` or `Unknown` on the obligation blocks the specification by name
    // (`frame for ... may miss members`) instead of answering on a possibly
    // missing member. Roughly doubles the query count.
    let paranoid = std::env::var("NIXIE_BMC_PARANOID").is_ok_and(|v| v == "1");
    // Which configuration mode this run is in, said once, out loud: the
    // `.cfg`-by-convention reading is this harness's own choice (the CLI
    // reads a config only with `--config`, Apalache's default), and a number
    // compared across modes is a number about the wrong thing.
    if no_cfg {
        println!("config mode: .cfg ignored (NIXIE_BMC_NO_CFG=1)");
    } else {
        println!("config mode: .cfg read by convention when present");
    }
    if paranoid {
        println!("frames: containment obligation probed at every step (NIXIE_BMC_PARANOID=1)");
    }
    // `NIXIE_BMC_LIST=1` prints one `file<TAB>outcome` line per specification
    // instead of the summary, so two runs can be diffed spec by spec. A
    // summary that moves by one is not a finding until you can name the one.
    let list = std::env::var("NIXIE_BMC_LIST").is_ok_and(|v| v == "1");
    // Print every counterexample that could be decoded.
    let trace_out = std::env::var("NIXIE_BMC_TRACE").is_ok_and(|v| v == "1");
    // Write every counterexample as `<module>.itf.json` into this directory,
    // which is the form a downstream consumer reads: `itf-rs`, the trace
    // viewer, `tla-connect`'s model-based testing.
    let itf_dir = std::env::var("NIXIE_BMC_ITF").ok();
    // A deterministic per-query budget. Some specifications now reach the
    // solver with hundreds of set and datatype terms and do not finish in any
    // useful time – `Consensus_epr.tla` ran for twenty minutes and counting –
    // and a corpus harness that hangs is not a measurement. Conflicts rather
    // than seconds, so the same input gives the same verdict on any machine;
    // the numbers stopped being reproducible the last time something here
    // depended on the clock.
    let limit: u64 = std::env::var("NIXIE_BMC_CONFLICTS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20_000);
    let mut prepared = 0usize;
    let mut checked = 0usize;
    let mut no_violation = 0usize;
    let mut violations: Vec<String> = Vec::new();
    let mut unknown = 0usize;
    let mut too_short = 0usize;
    let mut deadlocks: Vec<String> = Vec::new();
    let mut assumptions_unsat = 0usize;
    // An unbounded result. A bounded `check` does not give one; the arm is
    // here so that the day it does, the verdict is counted as what it is
    // rather than folded into the bound it reached past.
    let mut proved = 0usize;
    let mut weakened = 0usize;
    let mut cfg_unaware = 0usize;
    // The end-to-end check on a reported counterexample: decoded out of the
    // model, then replayed through `nixie-tla`'s evaluator.
    let mut replayed = 0usize;
    let mut not_decoded = 0usize;
    let mut not_replayed = 0usize;
    let mut replay_why: BTreeMap<String, usize> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    let mut blocked_eg: BTreeMap<String, String> = BTreeMap::new();

    // Sorted, so two runs over the same corpus are comparable: the shell's
    // `find` hands back directory order, which is not stable between
    // invocations, and an unordered walk makes the reported examples (and the
    // truncated lists) shuffle from run to run for no reason.
    let mut paths: Vec<String> = std::env::args().skip(1).collect();
    paths.sort();
    for path in paths {
        let mut loader = nixie_tla_syntax::Loader::new();
        if let Some(l) = &lib {
            for d in l.split(':').filter(|d| !d.is_empty()) {
                loader = loader.with_search_path(d);
            }
        }
        let Ok(spec) = loader.load(std::path::Path::new(&path)) else {
            // Said, in list mode: a module that does not load is not a
            // measurement, and a run that says nothing about it leaves the
            // reader to infer it from the totals.
            if list {
                println!("{path}\tskipped\tdoes not load (a missing EXTENDS or INSTANCE target)");
            }
            no_roles += 1;
            continue;
        };
        let Some(module) = spec.root_module() else {
            continue;
        };
        modules += 1;

        let defined: Vec<&str> = module
            .units
            .iter()
            .filter_map(|u| match &u.kind {
                nixie_tla_syntax::UnitKind::OpDef { name, params, .. } if params.is_empty() => {
                    Some(name.name.as_str())
                }
                _ => None,
            })
            .collect();
        let pick = |cands: &[&str]| -> Option<String> {
            cands
                .iter()
                .find(|c| defined.contains(c))
                .map(|c| (*c).to_string())
        };
        // The `.cfg` is authoritative where it exists: it names the entry
        // points and pins the constants. The naming convention is the
        // *fallback*, used only for what the file does not say.
        let cfg_path = std::path::Path::new(&path).with_extension("cfg");
        // The control. `NIXIE_BMC_NO_CFG=1` runs the *same binary* over the
        // same corpus with the configuration ignored, which is the only
        // honest way to say what reading it bought: comparing against an
        // older build would also be comparing against every other change.
        let cfg = match if no_cfg {
            Err(std::io::Error::other("disabled"))
        } else {
            std::fs::read_to_string(&cfg_path)
        } {
            Ok(text) => match nixie_tla_syntax::parse_config(&text) {
                Ok(c) => {
                    with_cfg += 1;
                    Some(c)
                }
                Err(e) => {
                    let key = "the .cfg does not parse".to_string();
                    *blocked.entry(key.clone()).or_default() += 1;
                    blocked_eg
                        .entry(key)
                        .or_insert(format!("{}: {e}", path.rsplit('/').next().unwrap_or(&path)));
                    continue;
                }
            },
            Err(_) => None,
        };
        let from_cfg = cfg.as_ref().map(|c| &c.behavior);
        // A role names a zero-argument definition wherever a bare name
        // resolves in this module: its own, a member of an unnamed instance,
        // or one of a module it extends (the model-file shape).
        let defined_here = |name: &str| {
            nixie_tla_syntax::visible_definition(&spec, module, name)
                .is_some_and(|d| d.params.is_empty())
        };
        // The roles a `SPECIFICATION` formula names, when it names them:
        // each a definition's name or a formula written inline, read in the
        // module its conjunct was written in.
        let mut form: Option<nixie_tla_syntax::SafetyForm<'_>> = None;
        let cfg_init_next = match from_cfg {
            Some(nixie_tla_syntax::BehaviorSpec::InitNext { init, next }) => {
                Some((init.clone(), next.clone()))
            }
            // `SPECIFICATION Spec` (issue #46): the formula names the two
            // roles, and it means them where it is defined. Fairness in it
            // is not assumed – this harness checks invariants, which a
            // fairness clause does not touch; a formula with another temporal
            // clause is blocked by name, as the CLI declines it.
            Some(nixie_tla_syntax::BehaviorSpec::Temporal(name)) => {
                let reports = nixie_tla_syntax::check_spec(&spec);
                match nixie_tla_syntax::safety_form(&spec, module, &reports, name) {
                    Ok(f) => {
                        // The names, when both roles are names; a formula
                        // written inline leaves the convention no room.
                        let names = (
                            f.init_name().map(std::string::ToString::to_string),
                            f.next_name().map(std::string::ToString::to_string),
                        );
                        form = Some(f);
                        Some(match names {
                            (Some(i), Some(n)) => (i, n),
                            _ => (String::new(), String::new()),
                        })
                    }
                    Err(e) => {
                        let key = format!("the .cfg's SPECIFICATION cannot be read: {e}");
                        if list {
                            println!("{path}\tblocked\t{key}");
                        }
                        *blocked.entry(key).or_default() += 1;
                        continue;
                    }
                }
            }
            _ => None,
        };
        let cfg_invs: Vec<String> = cfg
            .as_ref()
            .map(|c| c.invariants.clone())
            .unwrap_or_default()
            .into_iter()
            .filter(|i| defined_here(&i.clone()))
            .collect();

        let (init, next) = match cfg_init_next {
            Some(p) => p,
            None => match (pick(INITS), pick(NEXTS)) {
                (Some(i), Some(n)) => (i, n),
                _ => {
                    if list {
                        println!("{path}\tskipped\tno Init/Next by convention or configuration");
                    }
                    no_roles += 1;
                    continue;
                }
            },
        };
        let invs: Vec<String> = if cfg_invs.is_empty() {
            match pick(INVS) {
                Some(i) => vec![i],
                None => {
                    if list {
                        println!("{path}\tskipped\tno invariant by convention or configuration");
                    }
                    no_roles += 1;
                    continue;
                }
            }
        } else {
            cfg_invs
        };
        with_triple += 1;

        let cinit = pick(CINITS);
        let constraints: Vec<&str> = cinit.iter().map(String::as_str).collect();
        let inv_refs: Vec<&str> = invs.iter().map(String::as_str).collect();

        let file = path.rsplit('/').next().unwrap_or(&path).to_string();
        let mut tm = TermManager::new();
        let empty = nixie_tla_syntax::TlcConfig::default();
        let use_cfg = cfg.as_ref().unwrap_or(&empty);
        let roles = nixie_tla_check::bmc::SpecRoles::named(
            &init,
            &next,
            module,
            nixie_tla_check::bmc::Roles {
                init: &init,
                next: &next,
                inv: &inv_refs,
                constraints: &constraints,
            },
        );
        // Under `SPECIFICATION Spec` the roles are whatever the formula
        // says, read where it says it; elsewhere the names above.
        let roles = match form {
            Some(f) => nixie_tla_check::bmc::SpecRoles {
                init: f.init,
                next: f.next,
                inv: &inv_refs,
                constraints: &constraints,
                // Read by a liveness check only; this harness checks
                // invariants and deadlocks.
                subscript: None,
            },
            None => roles,
        };
        let mut bmc = match Bmc::prepare_spec(&spec, module, roles, use_cfg, &mut tm) {
            Ok(mut b) => {
                // Deterministic, so two runs over the corpus agree; see
                // `Bmc::set_conflict_limit`. Deadlock checking is ON –
                // Apalache's default – so the corpus measures it too.
                b.set_conflict_limit(limit);
                b.set_check_deadlocks(true);
                b.set_paranoid(paranoid);
                b
            }
            Err(e) => {
                let key = reason(&e);
                if list {
                    println!("{path}\tblocked\t{key}");
                }
                *blocked.entry(key.clone()).or_default() += 1;
                blocked_eg.entry(key).or_insert(format!("{file}: {e}"));
                continue;
            }
        };
        prepared += 1;
        match bmc.check(depth, &mut tm) {
            Ok(Outcome::NoViolationWithin(_)) => {
                if list {
                    println!("{path}\tno-violation");
                }
                checked += 1;
                no_violation += 1;
            }
            Ok(Outcome::Violation { step }) => {
                checked += 1;
                // A dropped assumption weakens the search, so a counterexample
                // found under one may be an artefact rather than a real trace.
                // Reported separately: conflating the two would overstate the
                // result exactly where it is least justified.
                let d = bmc.dropped_assumptions();
                if d > 0 {
                    weakened += 1;
                }
                // A `.cfg` can replace a CONSTANT or even a definition
                // (`ConfigReplacements.tla` replaces `Value`), so a verdict
                // reached without reading it may be about a different
                // specification. Flagged rather than silently reported.
                // The `.cfg` is read now, so the flag is no longer "a file
                // exists that we ignored" but the sharper "the file said
                // something we did not act on".
                let unapplied = bmc.unapplied_config().to_vec();
                if !unapplied.is_empty() || (no_cfg && cfg_path.exists()) {
                    cfg_unaware += 1;
                }
                // Whether the counterexample was confirmed independently:
                // the states decoded out of the model and replayed through
                // `nixie-tla`'s evaluator, which is the check that closes the
                // one loop the rest of the pipeline already has.
                match bmc.verification() {
                    Some(Verification::Replayed) => replayed += 1,
                    Some(Verification::NotDecoded(why)) => {
                        not_decoded += 1;
                        *replay_why.entry(format!("not decoded: {why}")).or_default() += 1;
                    }
                    Some(Verification::NotReplayed(why)) => {
                        not_replayed += 1;
                        *replay_why
                            .entry(format!("did not replay: {why}"))
                            .or_default() += 1;
                    }
                    None => {}
                }
                if trace_out && let Some(t) = bmc.counterexample() {
                    println!("--- {file} counterexample\n{t}");
                }
                if let Some(dir) = &itf_dir
                    && let Some(doc) = bmc.counterexample_itf(&file)
                {
                    let stem = file.strip_suffix(".tla").unwrap_or(&file);
                    let out = std::path::Path::new(dir).join(format!("{stem}.itf.json"));
                    match serde_json::to_string_pretty(&doc) {
                        Ok(text) => {
                            let _ = std::fs::create_dir_all(dir);
                            if let Err(e) = std::fs::write(&out, text) {
                                eprintln!("could not write {}: {e}", out.display());
                            }
                        }
                        Err(e) => eprintln!("could not render {file} as ITF: {e}"),
                    }
                }
                let mut notes = Vec::new();
                if d > 0 {
                    notes.push(format!("{d} assumption(s) dropped"));
                }
                if no_cfg && cfg_path.exists() {
                    notes.push("a .cfg exists and was not read".to_string());
                } else if !unapplied.is_empty() {
                    notes.push(format!(
                        "the .cfg's {} was not applied",
                        unapplied.join(", ")
                    ));
                }
                if list {
                    println!("{path}\tviolation\t{step}");
                }
                let which = bmc.violated_invariants().join(",");
                violations.push(format!(
                    "{file}!{which} violated after {step} step(s){}",
                    if notes.is_empty() {
                        String::new()
                    } else {
                        format!(" [{} - may be spurious]", notes.join("; "))
                    }
                ));
            }
            Ok(Outcome::Unknown(_)) => {
                if list {
                    println!("{path}\tundecided");
                }
                checked += 1;
                unknown += 1;
            }
            // Not a search failure: a decision that the specification has no
            // behaviours. Counted separately so it cannot hide among either
            // the clean runs or the undecided ones.
            Ok(Outcome::Deadlock { step }) => {
                if list {
                    println!("{path}\tdeadlock\t{step}");
                }
                checked += 1;
                deadlocks.push(format!("{file}: deadlock after {step} step(s)"));
            }
            Ok(Outcome::ExecutionsTooShort) => {
                if list {
                    println!("{path}\texecutions-too-short");
                }
                checked += 1;
                too_short += 1;
            }
            Ok(Outcome::AssumptionsUnsatisfiable) => {
                if list {
                    println!("{path}\tassumptions-unsatisfiable");
                }
                checked += 1;
                assumptions_unsat += 1;
            }
            Ok(Outcome::Proved { states }) => {
                if list {
                    println!("{path}\tproved\t{states}");
                }
                checked += 1;
                proved += 1;
            }
            Ok(Outcome::ProvedByRanking { function, .. }) => {
                if list {
                    println!("{path}\tproved-by-ranking\t{function}");
                }
                checked += 1;
                proved += 1;
            }
            // A specification that prepared and then failed to *encode* is
            // as blocked as one that never prepared, and must appear in the
            // per-spec list too – it went missing there at first, which is
            // exactly the silent gap a spec-by-spec diff exists to catch.
            Err(e) => {
                let key = reason(&e);
                if list {
                    println!("{path}\tblocked\t{key}");
                }
                *blocked.entry(key.clone()).or_default() += 1;
                blocked_eg.entry(key).or_insert(format!("{file}: {e}"));
            }
        }
    }

    if list {
        return;
    }
    println!("{modules} modules loaded");
    println!("  with a .cfg that parsed      : {with_cfg}");
    println!("  with an Init/Next/Inv triple : {with_triple}");
    println!("  without roles, or not loaded  : {no_roles}");
    println!("  prepared (typed and sorted)  : {prepared}");
    println!("  actually checked at depth {depth}  : {checked}");
    println!("    no violation within the bound : {no_violation}");
    println!("    violations found              : {}", violations.len());
    println!("      of which under dropped ASSUMEs : {weakened}");
    // The end-to-end check: was the counterexample decoded out of the model
    // and replayed through `nixie-tla`'s evaluator? A violation that replays
    // has been confirmed without the solver's help.
    println!("      of which replayed end to end    : {replayed}");
    println!("      of which not decodable          : {not_decoded}");
    println!("      of which decoded but not replayed: {not_replayed}");
    println!("      of which with unapplied .cfg   : {cfg_unaware}");
    println!("    solver undecided              : {unknown}");
    println!("    executions too short          : {too_short}");
    if !deadlocks.is_empty() {
        println!("  deadlocks:");
        for d in deadlocks.iter().take(16) {
            println!("      {d}");
        }
    }
    println!("    contradictory assumptions      : {assumptions_unsat}");
    println!("    proved over the state space    : {proved}");
    for v in violations.iter().take(64) {
        println!("      {v}");
    }
    if !replay_why.is_empty() {
        println!("  counterexamples not confirmed, by reason:");
        let mut rows: Vec<(&String, &usize)> = replay_why.iter().collect();
        rows.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        for (why, n) in rows {
            let short: String = why.chars().take(110).collect();
            println!("    {n:5}  {short}");
        }
    }
    println!("  blocked, by cause:");
    let mut b: Vec<_> = blocked.into_iter().collect();
    b.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    for (k, n) in b.iter().take(12) {
        println!("    {n:5}  {k}");
        if let Some(e) = blocked_eg.get(k) {
            println!("           e.g. {e}");
        }
    }
}

/// Group by cause, not by the names each instance mentions.
fn reason(e: &SetupError) -> String {
    match e {
        SetupError::AssumptionViolated { .. } => "assumption violated".to_string(),
        SetupError::NoSuchDefinition(_) => "no such definition".into(),
        SetupError::Lower { .. } => "does not lower to the kernel".into(),
        SetupError::Types(_) => "does not type check".into(),
        SetupError::Level { role, .. } => format!("wrong TLA+ level for {role}"),
        SetupError::NoSort { ty, .. } => format!("state type has no sort yet: {}", head(ty)),
        SetupError::Encode { why, .. } => format!("no encoding yet: {}", head(why)),
        SetupError::Replacement { why, .. } => {
            format!("the .cfg's `<-` could not be applied: {why}")
        }
        // Only produced under `--paranoid` / `NIXIE_BMC_PARANOID=1`; named
        // so the tally never hides it behind a catch-all – and with the
        // probe's answer, because "is falsified" is a frame that is
        // unsound on this specification and "is undecided" is a budget.
        SetupError::FrameEscaped { var, step, result } => {
            format!("frame for `{var}` at step {step} may miss members (containment {result})")
        }
        SetupError::Memory { limit, .. } => format!("the memory limit of {limit} is reached"),
    }
}

/// The leading shape of a rendered type or message.
fn head(s: &str) -> String {
    let s = s.trim();
    for (p, n) in [
        ("Set(", "Set"),
        ("Seq(", "Seq"),
        ("<<", "tuple"),
        ("[", "record"),
        ("(", "function"),
        ("'", "unconstrained"),
    ] {
        if s.starts_with(p) {
            return n.to_string();
        }
    }
    s.chars().take(60).collect()
}
