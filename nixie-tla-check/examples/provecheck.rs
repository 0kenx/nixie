//! Try to **prove** every module in the corpus unboundedly, and tally the
//! product the proof builds: its edges, temporal nodes, rows and distinct
//! rows (issue #119's measurement – the share of a product's rows that
//! repeat another edge's row).
//!
//! Usage: `cargo run -p nixie-tla-check --example provecheck -- FILE...`
//! `NIXIE_PROVE_LIST=1` prints one `file<TAB>outcome<TAB>...` line per
//! specification; `NIXIE_PROVE_STATES` is the enumeration budget (default
//! 20 000 states); `NIXIE_PROVE_CONFLICTS` the per-query conflict budget.

use std::collections::BTreeMap;

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SetupError};

const INITS: &[&str] = &["Init", "Initial", "InitialState"];
const NEXTS: &[&str] = &["Next", "Step", "Trans"];
const INVS: &[&str] = &["Inv", "Invariant", "TypeOK", "TypeInvariant", "Safety"];
const CINITS: &[&str] = &["ConstInit", "CInit", "ConstantInit"];

fn main() {
    let lib = std::env::var("NIXIE_TLA_LIB").ok();
    let list = std::env::var("NIXIE_PROVE_LIST").is_ok_and(|v| v == "1");
    let states: usize = std::env::var("NIXIE_PROVE_STATES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20_000);
    let limit: u64 = std::env::var("NIXIE_PROVE_CONFLICTS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20_000);

    let mut with_roles = 0usize;
    let mut prepared = 0usize;
    let mut outcomes: BTreeMap<String, usize> = BTreeMap::new();
    let mut blocked: BTreeMap<String, usize> = BTreeMap::new();
    let mut rows = 0u64;
    let mut distinct = 0u64;
    let mut edges = 0u64;
    let mut builds = 0u64;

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
            continue;
        };
        let Some(module) = spec.root_module() else {
            continue;
        };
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
        let cfg_path = std::path::Path::new(&path).with_extension("cfg");
        let cfg = std::fs::read_to_string(&cfg_path)
            .ok()
            .and_then(|text| nixie_tla_syntax::parse_config(&text).ok());
        let defined_here = |name: &str| {
            nixie_tla_syntax::visible_definition(&spec, module, name)
                .is_some_and(|d| d.params.is_empty())
        };
        let mut form: Option<nixie_tla_syntax::SafetyForm<'_>> = None;
        let cfg_init_next = match cfg.as_ref().map(|c| &c.behavior) {
            Some(nixie_tla_syntax::BehaviorSpec::InitNext { init, next }) => {
                Some((init.clone(), next.clone()))
            }
            Some(nixie_tla_syntax::BehaviorSpec::Temporal(name)) => {
                let reports = nixie_tla_syntax::check_spec(&spec);
                match nixie_tla_syntax::safety_form(&spec, module, &reports, name) {
                    Ok(f) => {
                        let names = (
                            f.init_name().map(std::string::ToString::to_string),
                            f.next_name().map(std::string::ToString::to_string),
                        );
                        let pair = match names {
                            (Some(i), Some(n)) => (i, n),
                            _ => (String::new(), String::new()),
                        };
                        form = Some(f);
                        Some(pair)
                    }
                    Err(e) => {
                        *blocked
                            .entry(format!("the .cfg's SPECIFICATION cannot be read: {e}"))
                            .or_default() += 1;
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
                _ => continue,
            },
        };
        // A `PROPERTIES` entry stands in for a missing invariant: the
        // proof needs a property, and the configuration names one.
        let cfg_props: Vec<String> = cfg
            .as_ref()
            .map(|c| c.properties.clone())
            .unwrap_or_default()
            .into_iter()
            .filter(|p| defined_here(p))
            .collect();
        let invs: Vec<String> = if !cfg_invs.is_empty() {
            cfg_invs
        } else if let Some(i) = pick(INVS) {
            vec![i]
        } else if let Some(p) = cfg_props.first() {
            vec![p.clone()]
        } else {
            continue;
        };
        with_roles += 1;
        let cinit = pick(CINITS);
        let constraints: Vec<&str> = cinit.iter().map(String::as_str).collect();
        let inv_refs: Vec<&str> = invs.iter().map(String::as_str).collect();
        let file = path.rsplit('/').next().unwrap_or(&path).to_string();

        let mut tm = TermManager::new();
        let empty = nixie_tla_syntax::TlcConfig::default();
        let use_cfg = cfg.as_ref().unwrap_or(&empty);
        // The property proved: the configuration's first `PROPERTIES` entry
        // (a liveness property, the proof the specification states), else the
        // invariant as a state property – a fair lasso whose first state
        // violates it is a counterexample of any length.
        let prop = cfg_props
            .first()
            .cloned()
            .unwrap_or_else(|| inv_refs[0].to_string());
        let prop_str = prop.as_str();
        let (roles, fairness): (
            nixie_tla_check::bmc::SpecRoles<'_>,
            Vec<nixie_tla_syntax::FairnessClause<'_>>,
        ) = match form {
            Some(f) => {
                let subscript = f.subscript.map(|expr| nixie_tla_syntax::RoleSource::Expr {
                    expr,
                    home: f.home(),
                    through: f.through().to_vec(),
                });
                (
                    nixie_tla_check::bmc::SpecRoles {
                        init: f.init.clone(),
                        next: f.next.clone(),
                        inv: std::slice::from_ref(&prop_str),
                        constraints: &constraints,
                        subscript,
                    },
                    f.fairness.clone(),
                )
            }
            None => {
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
                (
                    nixie_tla_check::bmc::SpecRoles {
                        init: roles.init,
                        next: roles.next,
                        inv: std::slice::from_ref(&prop_str),
                        constraints: &constraints,
                        subscript: None,
                    },
                    Vec::new(),
                )
            }
        };
        let mut bmc = match Bmc::prepare_temporal_spec(
            &spec,
            module,
            roles,
            &prop,
            &fairness,
            use_cfg,
            nixie_tla_check::temporal::Stuttering::Allowed,
            &mut tm,
        ) {
            Ok(mut b) => {
                b.set_conflict_limit(limit);
                b.set_check_deadlocks(false);
                b
            }
            Err(e) => {
                let key = reason(&e);
                if list {
                    println!("{file}\tblocked\t{key}\t{e}");
                }
                *blocked.entry(key).or_default() += 1;
                continue;
            }
        };
        prepared += 1;
        let outcome = bmc.prove(states, &mut tm);
        let stats = bmc.product_stats().unwrap_or_default();
        let search = bmc.search_stats().unwrap_or_default();
        builds += 1;
        edges += stats.edges;
        rows += stats.rows;
        distinct += stats.distinct;
        let line = match &outcome {
            Ok(Outcome::Proved { states: n }) => {
                *outcomes.entry("proved".into()).or_default() += 1;
                format!("proved\tstates={n}")
            }
            Ok(Outcome::Violation { step }) => {
                *outcomes.entry("violation".into()).or_default() += 1;
                format!("violation\tstep={step}")
            }
            Ok(Outcome::Unknown(why)) => {
                *outcomes.entry("unknown".into()).or_default() += 1;
                format!("unknown\t{why}")
            }
            other => {
                *outcomes.entry("other".into()).or_default() += 1;
                format!("other\t{other:?}")
            }
        };
        if list {
            println!(
                "{file}\t{line}\tedges={}\tnodes={}\trows={}\tdistinct={}\tleaf_evals={}\twalks={}\tscc={}\tremoved={}\ttried={}\tskipped={}",
                stats.edges,
                stats.nodes,
                stats.rows,
                stats.distinct,
                stats.leaf_evals,
                stats.walks,
                search.scc_runs,
                search.vertices_removed,
                search.masks_tried,
                search.masks_skipped
            );
        }
    }
    if !list {
        println!(
            "modules with roles {with_roles}, prepared {prepared}; outcomes {outcomes:?}; blocked {blocked:?}"
        );
        println!(
            "product builds {builds}: edges {edges}, rows {rows}, distinct {distinct} ({:.1}% distinct)",
            if rows > 0 {
                100.0 * distinct as f64 / rows as f64
            } else {
                0.0
            }
        );
    }
}

/// The blocking reason of a setup error, by its variant.
fn reason(e: &SetupError) -> String {
    match e {
        SetupError::AssumptionViolated { .. } => "assumption violated".to_string(),
        SetupError::NoSuchDefinition(_) => "no such definition".into(),
        SetupError::Lower { .. } => "does not lower to the kernel".into(),
        SetupError::Types(_) => "does not type check".into(),
        SetupError::Level { role, .. } => format!("wrong TLA+ level for {role}"),
        SetupError::NoSort { ty, .. } => format!(
            "state type has no sort yet: {}",
            ty.lines().next().unwrap_or("")
        ),
        SetupError::Encode { why, .. } => {
            format!("no encoding yet: {}", why.lines().next().unwrap_or(""))
        }
        SetupError::Replacement { why, .. } => {
            format!("the .cfg's `<-` could not be applied: {why}")
        }
        SetupError::FrameEscaped { var, step, .. } => {
            format!("frame for `{var}` at step {step} may miss members")
        }
        SetupError::Memory { limit, .. } => format!("the memory limit of {limit} is reached"),
    }
}
