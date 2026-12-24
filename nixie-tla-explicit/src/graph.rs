//! The state graph, told to whoever wants it as the search finds it.
//!
//! `--dump` writes the graph to a file in TLC's format, for a reader outside the
//! process. A reader inside it needs no file, and no text: it is a [`GraphSink`], and is
//! given each state by its values and each step by its two states and its name. A graph of
//! a gigabyte of text is then never written, held, nor read back.
//!
//! [`state_graph`] goes from the two files of a model to its graph; [`super::check_with_graph`]
//! is the same for a specification that is prepared already.

use super::{Options, Spec, Stats, Verdict, check_with_graph};
use crate::roles::{Roles, SpecRoles};
use crate::trace::State;
use nixie_tla::Name;
use nixie_tla_syntax::{BehaviorSpec, ConfigValue, Loader, RoleSource, SafetyForm};
use std::path::{Path, PathBuf};

/// What is told a state graph.
///
/// The search calls it from one thread, in the order of the search breadth first. An error
/// ends the search, whose verdict is then [`Verdict::Unknown`] with that reason.
pub trait GraphSink {
    /// The state `id`, once, before any step to it. The states are numbered 0, 1, 2, … as
    /// they come. `parent` is the state it was first reached from, `None` for an initial
    /// one. `values` holds each of `vars`, which are sorted and the same for every state.
    ///
    /// # Errors
    ///
    /// The reason to end the search.
    fn state(
        &mut self,
        id: u32,
        parent: Option<u32>,
        vars: &[Name],
        values: &State,
    ) -> Result<(), String>;

    /// A step from one state to another, under the name TLC gives it (`None` where it gives
    /// none). A step is told each time it is generated, so one may come more than once; the
    /// steps out of a state come together.
    ///
    /// # Errors
    ///
    /// The reason to end the search.
    fn step(&mut self, from: u32, to: u32, action: Option<&Name>) -> Result<(), String>;
}

/// Two sinks that are told the same graph.
pub(super) struct Both<'a>(pub &'a mut dyn GraphSink, pub &'a mut dyn GraphSink);

impl GraphSink for Both<'_> {
    fn state(
        &mut self,
        id: u32,
        parent: Option<u32>,
        vars: &[Name],
        values: &State,
    ) -> Result<(), String> {
        self.0.state(id, parent, vars, values)?;
        self.1.state(id, parent, vars, values)
    }

    fn step(&mut self, from: u32, to: u32, action: Option<&Name>) -> Result<(), String> {
        self.0.step(from, to, action)?;
        self.1.step(from, to, action)
    }
}

/// The sink again, for one call.
pub(super) fn again<'a>(sink: &'a mut Option<&mut dyn GraphSink>) -> Option<&'a mut dyn GraphSink> {
    match sink {
        Some(sink) => Some(&mut **sink),
        None => None,
    }
}

/// A model: a specification and its TLC configuration, as files.
#[derive(Debug, Clone)]
pub struct Model {
    /// The `.tla` file. The modules it extends are looked for beside it.
    pub spec: PathBuf,
    /// The `.cfg` file. Its invariants, its properties and its deadlock setting are checked
    /// as the graph is told.
    pub config: PathBuf,
    /// More directories to look for modules in.
    pub library: Vec<PathBuf>,
    /// The most distinct states to find; one more is an error.
    pub max_states: usize,
}

impl Model {
    /// The model of two files, with the defaults of a check.
    pub fn new(spec: impl Into<PathBuf>, config: impl Into<PathBuf>) -> Self {
        Self {
            spec: spec.into(),
            config: config.into(),
            library: Vec::new(),
            max_states: Options::default().max_states,
        }
    }
}

/// Explore every reachable state of a model, and tell `sink` the whole graph.
///
/// It is what `nixie-tla check --engine=explicit --config=… --dump=…` writes. The
/// environment is not read: `NIXIE_TLA_LIB` is [`Model::library`] here.
///
/// # Errors
///
/// A model that cannot be read or lowered, a check that fails – what was told by then is a
/// part of the graph – and the sink's own error.
pub fn state_graph(model: &Model, sink: &mut dyn GraphSink) -> Result<Stats, String> {
    let shown = model.spec.display();
    let mut loader = Loader::new().with_library(crate::library::apalache());
    let beside = model.spec.parent().filter(|d| !d.as_os_str().is_empty());
    for dir in beside
        .into_iter()
        .chain(model.library.iter().map(PathBuf::as_path))
    {
        loader = loader.with_search_path(dir);
    }
    let spec = loader
        .load(&model.spec)
        .map_err(|e| format!("could not load {shown}: {e}"))?;
    if let Some(why) = spec
        .why_missing("")
        .or_else(|| nixie_tla_syntax::unbound_in_domain(&spec))
    {
        return Err(format!("could not load {shown}: {why}"));
    }
    let module = spec
        .root_module()
        .ok_or_else(|| format!("{shown} has no module"))?;
    let config = read_config(&model.config)?;

    // The two roles: named, or whatever the `SPECIFICATION` formula says they are.
    let form: Option<SafetyForm<'_>> = match &config.behavior {
        BehaviorSpec::Temporal(name) => {
            let constant = |n: &str| match config.assignments.get(n) {
                Some(ConfigValue::Bool(b)) => Some(*b),
                _ => None,
            };
            let replaced = |n: &str| {
                let to = config.replacements.get(n).filter(|r| r.module.is_none())?;
                nixie_tla_syntax::visible_definition(&spec, module, &to.to)
                    .filter(|d| d.params.is_empty())
            };
            let form = nixie_tla_syntax::safety_form_configured(
                &spec,
                module,
                &nixie_tla_syntax::check_spec(&spec),
                name,
                &constant,
                &replaced,
            )
            .map_err(|e| {
                format!(
                    "{} names SPECIFICATION {name}, which cannot be checked as written: {e}",
                    model.config.display()
                )
            })?;
            Some(form)
        }
        _ => None,
    };
    let (init, next) = match &config.behavior {
        BehaviorSpec::InitNext { init, next } => (init.as_str(), next.as_str()),
        _ => ("Init", "Next"),
    };
    let invariants: Vec<&str> = config.invariants.iter().map(String::as_str).collect();
    let roles = match &form {
        Some(form) => SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &invariants,
            constraints: &[],
            subscript: form.subscript.map(|expr| RoleSource::Expr {
                expr,
                home: form.home(),
                through: form.through().to_vec(),
            }),
        },
        None => SpecRoles::named(
            init,
            next,
            module,
            Roles {
                init,
                next,
                inv: &invariants,
                constraints: &[],
            },
        ),
    };
    let prepared = Spec::prepare(
        &spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        form.as_ref().map_or(&[], |form| &form.fairness),
        &config,
    )
    .map_err(|e| format!("{shown}: {e}"))?;

    let opts = Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        max_states: model.max_states,
        ..Options::default()
    };
    let mut stats = Stats::default();
    let failed =
        |what: String, trace: &crate::trace::Trace| Err(format!("{shown}: {what}:\n{trace}"));
    match check_with_graph(&prepared, &opts, &mut stats, sink) {
        Verdict::NoError { .. } => Ok(stats),
        Verdict::Invariant { name, trace }
        | Verdict::ActionInvariant { name, trace }
        | Verdict::Safety { name, trace, .. }
        | Verdict::Property { name, trace, .. } => failed(format!("`{name}` is violated"), &trace),
        Verdict::Deadlock { trace } => {
            failed("a reachable state has no successor".to_owned(), &trace)
        }
        Verdict::Unknown(why) => Err(format!("{shown}: {why}")),
    }
}

fn read_config(path: &Path) -> Result<nixie_tla_syntax::TlcConfig, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    nixie_tla_syntax::parse_config(&text)
        .map_err(|e| format!("could not parse {}: {e}", path.display()))
}
