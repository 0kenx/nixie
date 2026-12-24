//! `check --compat=tlc`: a run read and reported as TLC reads and reports
//! one.
//!
//! The specification is checked by the explicit-state search
//! ([`crate::explicit`]); this module is what stands around it: the
//! configuration found and refused as TLC finds and refuses it, TLC's report
//! on the standard output, line by line, and TLC's exit code. The report is
//! that of TLC 2.19 (`tla2tools` 1.7.4), learnt from its output and from
//! what its classes do, and held to saved outputs of it (`tests/tlc_io`).
//!
//! What a report cannot share with TLC's is what TLC itself does not repeat:
//! the times, the seed, the fingerprint function and the memory of the
//! machine. And two things it does not try to: the wording of an error
//! *inside* the specification – a parse error, an evaluation that fails –
//! is this checker's own, in TLC's frame and under its exit code; and
//! coverage is per action, without the expressions inside each. A liveness
//! counterexample is a fair behaviour that violates the property, not
//! always the one TLC's search meets first.

mod order;
mod print;
mod standard;

use crate::bmc::{SetupError, SpecRoles};
use crate::explicit::names::Step;
use crate::explicit::{self, Replay, Verdict};
use nixie_tla::Temporal;
use nixie_tla::lower::Written;
use nixie_tla_syntax::{
    BehaviorSpec, ConfigErrorKind, Expr, ExprKind, LoadedSpec, Module, RoleSource, Token,
    TokenKind, UnitKind, VisibleDef,
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// TLC's exit codes (`tlc2.output.EC.ExitStatus`), those a run here ends in.
mod exit {
    pub const SUCCESS: u8 = 0;
    pub const VIOLATION_ASSUMPTION: u8 = 10;
    pub const VIOLATION_DEADLOCK: u8 = 11;
    pub const VIOLATION_SAFETY: u8 = 12;
    pub const VIOLATION_LIVENESS: u8 = 13;
    pub const FAILURE_SPEC_EVAL: u8 = 75;
    pub const FAILURE_SAFETY_EVAL: u8 = 76;
    pub const ERROR_SPEC_PARSE: u8 = 150;
    pub const ERROR_CONFIG_PARSE: u8 = 151;
    pub const ERROR: u8 = 255;
}

/// What a run is asked for: TLC's command line, by this binary's flags.
#[derive(Debug, Clone)]
pub struct Options {
    /// The root module's file.
    pub spec: PathBuf,
    /// `-config`; the specification's own `.cfg` when absent, as in TLC.
    pub config: Option<PathBuf>,
    /// `-workers`.
    pub workers: usize,
    /// `-coverage`: report what each action gave, at the end of the run.
    pub coverage: bool,
    /// `-dump dot,actionlabels`.
    pub dump: Option<PathBuf>,
    /// `-deadlock`: do not look for deadlocks.
    pub no_deadlock: bool,
    /// Where modules are looked for beside the specification's directory.
    pub library: Vec<PathBuf>,
    /// The most states to explore, where TLC has no bound.
    pub max_states: Option<usize>,
}

/// The module `name` of `spec`.
fn module<'s>(spec: &'s LoadedSpec, name: &str) -> Option<&'s Module> {
    spec.modules.iter().find(|(n, _)| n == name).map(|(_, m)| m)
}

/// `2026-12-23 02:12:32`, in UTC.
fn stamp() -> String {
    let seconds = nixie_time::SystemTime::now()
        .duration_since(nixie_time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let (days, time) = (seconds / 86_400, seconds % 86_400);
    // The civil date of a day count, by eras of 400 years from March 1st
    // (Hinnant, "chrono-compatible low-level date algorithms").
    let z = days + 719_468;
    let (era, of_era) = (z / 146_097, z % 146_097);
    let year = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let of_year = of_era - (365 * year + year / 4 - year / 100);
    let shifted = (5 * of_year + 2) / 153;
    let day = of_year - (153 * shifted + 2) / 5 + 1;
    let month = if shifted < 10 {
        shifted + 3
    } else {
        shifted - 9
    };
    let year = year + era * 400 + u64::from(month <= 2);
    format!(
        "{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02}",
        time / 3_600,
        time / 60 % 60,
        time % 60
    )
}

/// How long, as TLC writes a run's length.
fn lasted(d: nixie_time::Duration) -> String {
    let s = d.as_secs();
    if s > 86_400 {
        format!("{}d {:02}h", s / 86_400, s / 3_600 % 24)
    } else if s > 3_600 {
        format!("{:02}h {:02}min", s / 3_600, s / 60 % 60)
    } else if s > 60 {
        format!("{:02}min {:02}s", s / 60, s % 60)
    } else {
        format!("{s:02}s")
    }
}

/// Where `w` is, in TLC's words.
fn place(w: &Written) -> String {
    format!(
        "line {}, col {} to line {}, col {} of module {}",
        w.line, w.column, w.end_line, w.end_column, w.module
    )
}

/// What a definition or an action is called and where it is.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Placed {
    name: String,
    /// The definition's name with its parameters.
    head: Written,
    /// Its body.
    body: Written,
    /// Where the action itself is, if not the whole body.
    leaf: Written,
}

impl Placed {
    fn whole(name: &str, head: Written, body: Written) -> Self {
        Self {
            name: name.to_string(),
            head,
            leaf: body.clone(),
            body,
        }
    }

    /// The action as the coverage lists it.
    fn listed(&self) -> String {
        let inside = if self.leaf == self.body {
            String::new()
        } else {
            let l = &self.leaf;
            format!(" ({} {} {} {})", l.line, l.column, l.end_line, l.end_column)
        };
        format!("<{} {}{inside}>", self.name, place(&self.head))
    }

    /// The order the coverage lists actions in.
    fn key(&self) -> (String, u32, u32) {
        (
            self.leaf.module.as_str().to_string(),
            self.leaf.line,
            self.leaf.column,
        )
    }
}

/// The text of the specification, for where its definitions are.
struct Source<'s> {
    spec: &'s LoadedSpec,
    root: &'s Module,
    tokens: BTreeMap<String, Vec<Token>>,
}

impl<'s> Source<'s> {
    /// The name and parameters of the definition whose body is at `body`:
    /// what stands before the `==` before it.
    fn head(&self, body: &Written) -> Option<Written> {
        let tokens = self.tokens.get(body.module.as_str())?;
        let before = |t: &Token| (t.span.start.line, t.span.start.col) < (body.line, body.column);
        let end = tokens.partition_point(before);
        let equals = tokens[..end].iter().rposition(|t| t.text == "==")?;
        let last = equals.checked_sub(1)?;
        let mut first = last;
        if let Some(open) = match tokens[last].text.as_str() {
            ")" => Some("("),
            "]" => Some("["),
            _ => None,
        } {
            let close = tokens[last].text.clone();
            let mut depth = 0usize;
            loop {
                if tokens[first].text == close {
                    depth += 1;
                } else if tokens[first].text == open {
                    depth -= 1;
                }
                first = first.checked_sub(1)?;
                if depth == 0 {
                    break;
                }
            }
        }
        let span = nixie_tla_syntax::Span::new(tokens[first].span.start, tokens[last].span.end);
        Some(Written::of(module(self.spec, body.module.as_str())?, span))
    }

    /// The instance `through` names – by its name, or `INSTANCE M` for one
    /// without – as one action: where it is written.
    fn instance(&self, through: &str, name: &str) -> Option<Placed> {
        let unnamed = nixie_tla_syntax::unnamed_instance_module(through);
        self.units().find_map(|(m, unit)| match &unit.kind {
            UnitKind::ModuleDef { name: i, .. } if unnamed.is_none() && i.name == through => {
                let whole = Written::of(m, unit.span);
                let head = if name == ACTION {
                    whole.clone()
                } else {
                    self.head_of_name(m, i.span)
                        .unwrap_or_else(|| whole.clone())
                };
                Some(Placed::whole(name, head, whole))
            }
            UnitKind::Instance { instance, .. }
                if unnamed.is_some_and(|u| u == instance.module.name) =>
            {
                let whole = Written::of(m, unit.span);
                Some(Placed::whole(name, whole.clone(), whole))
            }
            _ => None,
        })
    }

    /// A definition's head from where its name is: with its parameters.
    fn head_of_name(&self, m: &Module, name: nixie_tla_syntax::Span) -> Option<Written> {
        let tokens = self.tokens.get(&m.name.name)?;
        let first = tokens.iter().position(|t| t.span.start == name.start)?;
        let equals = first + tokens[first..].iter().position(|t| t.text == "==")?;
        let span = nixie_tla_syntax::Span::new(name.start, tokens[equals.checked_sub(1)?].span.end);
        Some(Written::of(m, span))
    }

    /// The names `e`, written in `home`, reads, through the definitions it
    /// names.
    fn read_by(&self, home: &Module, e: &Expr) -> BTreeSet<String> {
        let mut read = BTreeSet::new();
        let mut todo = vec![Written::inside(home, e)];
        while let Some(w) = todo.pop() {
            let Some(home) = module(self.spec, w.module.as_str()) else {
                continue;
            };
            for t in self.tokens.get(w.module.as_str()).into_iter().flatten() {
                let at = (t.span.start.line, t.span.start.col);
                if t.kind == TokenKind::Ident
                    && at >= (w.line, w.column)
                    && at <= (w.end_line, w.end_column)
                    && read.insert(t.text.clone())
                    && let Some(d) = nixie_tla_syntax::visible_definition(self.spec, home, &t.text)
                {
                    todo.push(Written::inside(d.module, d.body));
                }
            }
        }
        read
    }

    /// The units of the root module and of what it extends, nearest first.
    fn units(&self) -> impl Iterator<Item = (&'s Module, &'s nixie_tla_syntax::Unit)> {
        nixie_tla_syntax::extends_closure(self.spec, self.root)
            .into_iter()
            .flat_map(|m| m.units.iter().map(move |u| (m, u)))
    }

    /// The definition `d`, called `name`.
    fn definition(&self, name: &str, d: &VisibleDef<'_>) -> Option<Placed> {
        if let Some(instance) = d.through().first() {
            return self.instance(instance, name);
        }
        let body = Written::inside(d.module, d.body);
        Some(Placed::whole(name, self.head(&body)?, body))
    }

    /// A name the configuration gives, or the specification's formula.
    fn named(&self, home: &Module, name: &str) -> Option<Placed> {
        if let Some((instance, _)) = name.split_once('!') {
            return self.instance(instance, name);
        }
        let home = module(self.spec, &home.name.name)?;
        let d = nixie_tla_syntax::visible_definition(self.spec, home, name)?;
        self.definition(name, &d)
    }

    fn role(&self, role: &RoleSource<'_>) -> Option<Placed> {
        if let Some(instance) = role.through().first() {
            return self.instance(instance, ACTION);
        }
        match role {
            RoleSource::Name { name, home, .. } => self.named(home, name),
            RoleSource::Expr { expr, home, .. } => {
                if let ExprKind::Name(q) = &expr.kind
                    && q.is_qualified()
                {
                    let path: Vec<&str> = q.path.iter().map(|i| i.name.as_str()).collect();
                    return self.named(home, &path.join("!"));
                }
                let w = Written::inside(home, expr);
                Some(Placed::whole(ACTION, w.clone(), w))
            }
        }
    }

    /// The action `step` of the split of `next`.
    fn step(&self, step: &Step, next: &RoleSource<'_>) -> Option<Placed> {
        let name = step.name.as_str();
        if step.site.substituted {
            return match name.split_once('!') {
                Some((instance, _)) => self.instance(instance, name),
                None => {
                    let d = nixie_tla_syntax::visible_definition(self.spec, self.root, name)?;
                    self.definition(name, &d)
                }
            };
        }
        let mut placed = match &step.site.body {
            Some(body) => Placed::whole(name, self.head(body)?, body.clone()),
            None => self.role(next)?,
        };
        if let Some(leaf) = &step.site.leaf {
            // An action the specification writes itself has no definition
            // to be listed under: it is listed where it is.
            if placed.name == ACTION {
                return Some(Placed::whole(ACTION, leaf.clone(), leaf.clone()));
            }
            placed.leaf = leaf.clone();
        }
        Some(placed)
    }
}

/// What TLC calls an action without a name.
const ACTION: &str = "Action";

/// The state predicates of a property's `[]P` conjuncts, which TLC checks
/// as invariants, where they are written.
fn implied_invariants<'e>(d: &VisibleDef<'e>) -> Vec<&'e Expr> {
    let mut out = Vec::new();
    let mut stack = vec![d.body];
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Paren(inner) => stack.push(inner),
            ExprKind::Junction {
                kind: nixie_tla_syntax::ast::Junct::And,
                items,
                ..
            } => stack.extend(items.iter().rev()),
            ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                stack.push(rhs);
                stack.push(lhs);
            }
            ExprKind::Prefix { op, operand, .. } if op == "[]" => out.push(operand.as_ref()),
            _ => {}
        }
    }
    out
}

/// How many disjuncts the negation of the properties has in disjunctive
/// normal form, each of which TLC searches the graph for: one for each way
/// to violate them.
fn branches<'t>(properties: impl Iterator<Item = &'t Temporal>) -> usize {
    enum Do<'t> {
        Read(&'t Temporal, bool),
        Add,
        Multiply,
    }
    let count = |t: &'t Temporal| -> usize {
        let mut todo = vec![Do::Read(t, true)];
        let mut values: Vec<usize> = Vec::new();
        while let Some(d) = todo.pop() {
            match d {
                Do::Read(t, negated) => {
                    let (a, b, or) = match t {
                        Temporal::Not(x) => {
                            todo.push(Do::Read(x, !negated));
                            continue;
                        }
                        Temporal::And(a, b) => ((a, negated), (b, negated), negated),
                        Temporal::Or(a, b) => ((a, negated), (b, negated), !negated),
                        Temporal::Implies(a, b) => ((a, !negated), (b, negated), !negated),
                        Temporal::Node(_)
                        | Temporal::Always(_)
                        | Temporal::Eventually(_)
                        | Temporal::Equiv(..)
                        | Temporal::Ite(..) => {
                            values.push(1);
                            continue;
                        }
                    };
                    todo.push(if or { Do::Add } else { Do::Multiply });
                    todo.push(Do::Read(a.0, a.1));
                    todo.push(Do::Read(b.0, b.1));
                }
                Do::Add | Do::Multiply => {
                    let (a, b) = (values.pop().unwrap_or(1), values.pop().unwrap_or(1));
                    values.push(if matches!(d, Do::Add) { a + b } else { a * b });
                }
            }
        }
        values.pop().unwrap_or(1)
    };
    properties.map(count).sum()
}

/// How a run ends: TLC's exit code.
type Ended = io::Result<u8>;

/// Check `opts.spec` and write TLC's report of it to `out`. Returns TLC's
/// exit code.
///
/// The order of names is set for the whole process
/// ([`nixie_tla::order_names`]): a second run in one process keeps the first
/// one's, and differs from TLC where the order shows.
///
/// # Errors
///
/// `out` cannot be written.
pub fn run(opts: &Options, out: &mut dyn Write) -> Ended {
    let started = nixie_time::Instant::now();
    writeln!(out, "TLC2 Version 2.19 of 08 August 2024 (rev: 5a47802)")?;
    let cores = std::thread::available_parallelism().map_or(1, usize::from);
    writeln!(
        out,
        "Running breadth-first search Model-Checking with fp 0 and seed 0 with {} worker{} on \
         {cores} cores with 0MB heap and 0MB offheap memory ({} {}, nixie-tla {}, explicit).",
        opts.workers,
        if opts.workers == 1 { "" } else { "s" },
        std::env::consts::OS,
        std::env::consts::ARCH,
        env!("CARGO_PKG_VERSION"),
    )?;
    let code = Run { opts, started }.whole(out)?;
    writeln!(
        out,
        "Finished in {} at ({})",
        lasted(started.elapsed()),
        stamp()
    )?;
    out.flush()?;
    Ok(code)
}

struct Run<'o> {
    opts: &'o Options,
    started: nixie_time::Instant,
}

/// An error of the configuration, and its exit code.
fn refuse(out: &mut dyn Write, why: &str) -> Ended {
    writeln!(out, "Error: {why}")?;
    Ok(exit::ERROR_CONFIG_PARSE)
}

impl Run<'_> {
    fn whole(&self, out: &mut dyn Write) -> Ended {
        let opts = self.opts;
        // ======== the configuration, read before the specification ========
        let config_path = opts
            .config
            .clone()
            .unwrap_or_else(|| opts.spec.with_extension("cfg"));
        let config_text = match std::fs::read_to_string(&config_path) {
            Ok(t) => t,
            Err(e) => {
                let why = if e.kind() == io::ErrorKind::NotFound {
                    "File not found.".to_string()
                } else {
                    e.to_string()
                };
                let name = config_path
                    .file_name()
                    .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
                writeln!(
                    out,
                    "Error: TLC threw an unexpected exception.\n\
                     This was probably caused by an error in the spec or model.\n\
                     See the User Output or TLC Console for clues to what happened.\n\
                     The exception was a tlc2.tool.ConfigFileException\n\
                     : TLC encountered the following error when trying to read the configuration \
                     file {name}:\n{why}"
                )?;
                return Ok(exit::ERROR);
            }
        };
        let config = nixie_tla_syntax::parse_config(&config_text);

        // ======== the specification ========
        let mut loader = nixie_tla_syntax::Loader::new().with_library(crate::library::apalache());
        let mut dirs: Vec<PathBuf> = Vec::new();
        if let Some(dir) = opts.spec.parent() {
            dirs.push(dir.to_path_buf());
            if !dir.as_os_str().is_empty() {
                loader = loader.with_search_path(dir);
            }
        }
        for dir in &opts.library {
            loader = loader.with_search_path(dir);
            dirs.push(dir.clone());
        }
        let file = |name: &str| -> Option<PathBuf> {
            dirs.iter()
                .map(|d| d.join(format!("{name}.tla")))
                .find(|p| p.is_file())
                .map(|p| std::path::absolute(&p).unwrap_or(p))
        };
        let spec = match loader.load(&opts.spec) {
            Ok(s) => s,
            Err(e) => {
                let path = std::path::absolute(&opts.spec).unwrap_or_else(|_| opts.spec.clone());
                writeln!(out, "Parsing file {}", path.display())?;
                let name = opts
                    .spec
                    .file_stem()
                    .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
                writeln!(
                    out,
                    "***Parse Error***\n{e}\n\n\nFatal errors while parsing TLA+ spec in file \
                     {name}\n\ntla2sany.semantic.AbortException\n*** Abort messages: 1\n\nIn \
                     module {name}\n\nCould not parse module {name} from file {name}.tla\n\n"
                )?;
                return self.unanalysed(out);
            }
        };
        let Some(root) = spec.root_module() else {
            return self.unparsed(out, "the file has no module");
        };
        let mut tokens: BTreeMap<String, Vec<Token>> = BTreeMap::new();
        for name in order::parsed(&spec) {
            let path = if name == spec.root {
                std::path::absolute(&opts.spec).ok()
            } else {
                file(&name)
            };
            let standard = standard::module(&name).is_some();
            let path = match path {
                Some(p) => p,
                None if standard => std::env::temp_dir().join(format!("{name}.tla")),
                // A module inside another's file, or one of this checker's.
                None => continue,
            };
            writeln!(out, "Parsing file {}", path.display())?;
            if !standard
                && let Ok(text) = std::fs::read_to_string(&path)
                && let Ok(lexed) = nixie_tla_syntax::lex(&text)
            {
                tokens.insert(name, from_module(lexed.tokens));
            }
        }
        let missing: Vec<&String> = spec.missing.iter().collect();
        if let Some(broken) = spec.broken.first() {
            return self.unparsed(
                out,
                &format!(
                    "Could not parse module {} from file {}: {}",
                    broken.name,
                    broken.path.display(),
                    broken.error
                ),
            );
        }
        if let Some(name) = missing.first() {
            return self.unparsed(
                out,
                &format!(
                    "Cannot find source file for module {name} imported in module {}.",
                    spec.root
                ),
            );
        }
        for name in order::analysed(&spec) {
            writeln!(out, "Semantic processing of module {name}")?;
        }
        if let Some(why) = undefined_names(&spec, &tokens) {
            return self.unparsed(out, &why);
        }
        writeln!(out, "Starting... ({})", stamp())?;
        out.flush()?;
        let config = match config {
            Ok(c) => c,
            Err(e) => {
                let why = match &e.kind {
                    ConfigErrorKind::TwoBehaviourSpecs { .. } => {
                        "The configuration file cannot specify both INIT/NEXT and SPECIFICATION \
                         fields."
                            .to_string()
                    }
                    kind => format!(
                        "TLC found an error in the configuration file at line {}\n{kind}",
                        e.span.start.line
                    ),
                };
                return refuse(out, &why);
            }
        };
        // Strings and model values sort as TLC's do, from here on: nothing
        // of the specification has been evaluated.
        let names = order::names(&spec, &config, &config_text, &tokens);
        let _ = nixie_tla::order_names(names.iter().map(String::as_str));

        let source = Source {
            spec: &spec,
            root,
            tokens,
        };
        self.configured(out, &source, &config)
    }

    /// A specification that does not parse, or names what is not there.
    fn unparsed(&self, out: &mut dyn Write, why: &str) -> Ended {
        writeln!(out, "Semantic errors:\n\n*** Errors: 1\n\n{why}\n\n\n")?;
        self.unanalysed(out)
    }

    fn unanalysed(&self, out: &mut dyn Write) -> Ended {
        writeln!(out, "Starting... ({})", stamp())?;
        writeln!(out, "Error: Parsing or semantic analysis failed.")?;
        Ok(exit::ERROR_SPEC_PARSE)
    }

    #[allow(clippy::too_many_lines)]
    fn configured(
        &self,
        out: &mut dyn Write,
        source: &Source<'_>,
        config: &nixie_tla_syntax::TlcConfig,
    ) -> Ended {
        let (spec, root) = (source.spec, source.root);
        let visible = |name: &str| nixie_tla_syntax::visible_definition(spec, root, name);
        // ======== what the configuration names ========
        let declared: BTreeSet<String> = nixie_tla_syntax::extends_closure(spec, root)
            .into_iter()
            .flat_map(|m| m.constants().into_iter().map(|c| c.name.name.clone()))
            .collect();
        let constants = order::declared(spec, &declared);
        let constants: Vec<&str> = constants.iter().map(String::as_str).collect();
        for name in config.assignments.keys().chain(config.replacements.keys()) {
            if !constants.contains(&name.as_str()) && visible(name).is_none() {
                return refuse(
                    out,
                    &format!(
                        "In the configuration file, the identifier {name} does not appear in the \
                         specification."
                    ),
                );
            }
        }
        for (name, r) in &config.replacements {
            if r.module.is_none() && visible(&r.to).is_none() && !constants.contains(&r.to.as_str())
            {
                return refuse(
                    out,
                    &format!(
                        "The configuration file substitutes for {name} with the undefined \
                         identifier {}.",
                        r.to
                    ),
                );
            }
        }
        for name in &constants {
            if !config.assignments.contains_key(*name) && !config.replacements.contains_key(*name) {
                return refuse(
                    out,
                    &format!(
                        "The constant parameter {name} is not assigned a value by the \
                         configuration file."
                    ),
                );
            }
        }
        let undefined = |what: &str, name: &str| {
            format!(
                "The {what} {name} specified in the configuration file\n\
                 is not defined in the specification."
            )
        };
        let (init, next) = match &config.behavior {
            BehaviorSpec::Unspecified => {
                return refuse(
                    out,
                    "The configuration file did not specify the initial state predicate.\n\
                     Can also be caused by trying to run TLC on a specification from\n\
                     a module imported with a parameterized INSTANCE statement.",
                );
            }
            BehaviorSpec::InitNext { init, next } => (init.as_str(), next.as_str()),
            BehaviorSpec::Temporal(name) => {
                if visible(name).is_none() {
                    return refuse(out, &undefined("name", name));
                }
                ("", "")
            }
        };
        let named = [("initial predicate", init), ("next state action", next)]
            .into_iter()
            .filter(|(_, n)| !n.is_empty())
            .chain(config.invariants.iter().map(|n| ("invariant", n.as_str())))
            .chain(config.properties.iter().map(|n| ("property", n.as_str())))
            .chain(
                config
                    .state_constraints
                    .iter()
                    .map(|n| ("constraint", n.as_str())),
            )
            .chain(
                config
                    .action_constraints
                    .iter()
                    .map(|n| ("action constraint", n.as_str())),
            );
        for (what, name) in named {
            if visible(name).is_none() {
                return refuse(out, &undefined(what, name));
            }
        }

        // ======== the behaviour ========
        let levels = nixie_tla_syntax::check_spec(spec);
        let form = match &config.behavior {
            BehaviorSpec::Temporal(name) => {
                let constant = |n: &str| match config.assignments.get(n) {
                    Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
                    _ => None,
                };
                let replaced = |n: &str| {
                    config
                        .replacements
                        .get(n)
                        .filter(|r| r.module.is_none())
                        .and_then(|r| visible(&r.to))
                        .filter(|d| d.params.is_empty())
                };
                match nixie_tla_syntax::safety_form_configured(
                    spec, root, &levels, name, &constant, &replaced,
                ) {
                    Ok(f) => Some(f),
                    Err(e) => return refuse(out, &format!("{name}: {e}")),
                }
            }
            _ => None,
        };
        let by_name = |name: &str| RoleSource::Name {
            name: name.to_string(),
            home: root,
            through: Vec::new(),
        };
        let roles = SpecRoles {
            init: form
                .as_ref()
                .map_or_else(|| vec![by_name(init)], |f| f.init.clone()),
            next: form
                .as_ref()
                .map_or_else(|| by_name(next), |f| f.next.clone()),
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        let fairness = form.as_ref().map_or(&[][..], |f| &f.fairness);

        // ======== what stutters under the subscript ========
        if let Some(form) = &form
            && let Some(subscript) = form.subscript
            && form.next.through().is_empty()
        {
            let declared: BTreeSet<String> = nixie_tla_syntax::extends_closure(spec, root)
                .into_iter()
                .flat_map(|m| m.variables().into_iter().map(|v| v.name.clone()))
                .collect();
            let read = source.read_by(form.next.home(), subscript);
            let unread = order::declared(spec, &declared)
                .into_iter()
                .filter(|v| !read.contains(v));
            for (i, v) in unread.enumerate() {
                writeln!(
                    out,
                    "Warning: The subscript of the next-state relation specified by the \
                     specification\ndoes not seem to contain the state variable {v}"
                )?;
                if i == 0 {
                    writeln!(out, "(Use the -nowarning option to disable this warning.)")?;
                }
            }
        }

        // ======== the search ========
        let prepared = match explicit::Spec::prepare(
            spec,
            root,
            &roles,
            &config.invariants,
            &config.properties,
            fairness,
            config,
        ) {
            Ok(p) => p,
            Err(SetupError::AssumptionViolated { name }) => {
                let assumed = name
                    .strip_prefix("ASSUME #")
                    .and_then(|i| i.parse::<usize>().ok())
                    .and_then(|i| root.units.get(i))
                    .and_then(|u| match &u.kind {
                        UnitKind::Assume { body, .. } => Some(place(&Written::inside(root, body))),
                        _ => None,
                    })
                    .unwrap_or(name);
                writeln!(out, "Error: Assumption {assumed} is false.")?;
                return Ok(exit::VIOLATION_ASSUMPTION);
            }
            Err(e) => {
                writeln!(out, "Error: {e}")?;
                return Ok(exit::FAILURE_SPEC_EVAL);
            }
        };
        for n in &prepared.notes {
            eprintln!("note: {n}");
        }
        let live = prepared.live_parts().count() > 0;
        let ways = branches(prepared.live_parts());
        if live {
            writeln!(
                out,
                "Implied-temporal checking--satisfiability problem has {ways} branches."
            )?;
        }
        writeln!(out, "Computing initial states...")?;
        out.flush()?;
        let options = explicit::Options {
            check_deadlock: !self.opts.no_deadlock && config.check_deadlock.unwrap_or(true),
            max_states: self
                .opts
                .max_states
                .unwrap_or(explicit::Options::default().max_states),
            workers: self.opts.workers,
            coverage: self.opts.coverage,
            dump: self.opts.dump.clone(),
            shape: true,
            ..explicit::Options::default()
        };
        let mut stats = explicit::Stats::default();
        let verdict = explicit::check(&prepared, &options, &mut stats);
        Report {
            out,
            source,
            config,
            roles: &roles,
            spec: &prepared,
            stats: &stats,
            coverage: self.opts.coverage,
            ways: live.then_some(ways),
            variables: order::declared(
                spec,
                &prepared
                    .variables()
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
            ),
            started: self.started,
        }
        .write(&verdict)
    }
}

/// The first name a module uses and nothing defines, as TLC's parser reports
/// it. `None` too where a module is one of this checker's own, whose
/// operators the level table does not list.
fn undefined_names(spec: &LoadedSpec, tokens: &BTreeMap<String, Vec<Token>>) -> Option<String> {
    let parsed = order::parsed(spec);
    if !parsed
        .iter()
        .all(|m| tokens.contains_key(m) || standard::module(m).is_some())
    {
        return None;
    }
    let standard: BTreeSet<&str> = parsed
        .iter()
        .filter_map(|m| standard::module(m))
        .flat_map(|s| s.defines.iter().copied())
        .collect();
    for (name, report) in nixie_tla_syntax::check_spec(spec) {
        let (Some(home), Some(tokens)) = (module(spec, &name), tokens.get(&name)) else {
            continue;
        };
        for t in tokens.iter().filter(|t| t.kind == TokenKind::Ident) {
            if report.unresolved.contains(&t.text)
                && !standard.contains(t.text.as_str())
                && nixie_tla_syntax::visible_definition(spec, home, &t.text).is_none()
            {
                return Some(format!(
                    "{}\n\nUnknown operator: `{}'.",
                    place(&Written::of(home, t.span)),
                    t.text
                ));
            }
        }
    }
    None
}

/// The tokens of a file from its module's header on: TLC reads none of what
/// stands before it.
fn from_module(tokens: Vec<Token>) -> Vec<Token> {
    let at = tokens
        .iter()
        .position(|t| t.kind == TokenKind::Dashes)
        .unwrap_or(0);
    tokens.into_iter().skip(at).collect()
}

/// A search that ended, to be reported.
struct Report<'r, 's> {
    out: &'r mut dyn Write,
    source: &'r Source<'s>,
    config: &'r nixie_tla_syntax::TlcConfig,
    roles: &'r SpecRoles<'r>,
    spec: &'r explicit::Spec,
    stats: &'r explicit::Stats,
    coverage: bool,
    /// How many ways there are to violate what is left to the graph, when
    /// something is.
    ways: Option<usize>,
    /// The variables, in the order a state is written in.
    variables: Vec<String>,
    started: nixie_time::Instant,
}

impl Report<'_, '_> {
    fn write(mut self, verdict: &Verdict) -> Ended {
        let mut shape = self.stats.shape.clone().unwrap_or_default();
        // A deadlocked state is expanded, and into nothing.
        if matches!(verdict, Verdict::Deadlock { .. }) {
            *shape.degrees.entry(0).or_insert(0) += 1;
        }
        // A violation among the initial states ends the run there: nothing
        // is counted.
        let first = match verdict {
            Verdict::Invariant { name, trace } => Some(("Invariant", name, trace)),
            Verdict::Safety {
                name,
                trace,
                step: false,
            } => Some(("Property", name, trace)),
            _ => None,
        };
        if let Some((what, name, trace)) = first
            && let [state] = &trace.states[..]
        {
            writeln!(
                self.out,
                "Error: {what} {name} is violated by the initial state:"
            )?;
            let state = explicit::replay(self.spec, &trace.states)
                .ok()
                .and_then(|r| r.states.into_iter().next())
                .unwrap_or_else(|| state.clone());
            self.state(&state)?;
            return Ok(exit::VIOLATION_SAFETY);
        }
        let failed_first = matches!(verdict, Verdict::Unknown(_)) && self.stats.depth == 0;
        if failed_first {
            shape.left = self.stats.states;
        } else {
            self.initial(&shape)?;
        }
        let generated = self.stats.generated;
        // The graph is searched for a liveness violation once it is whole.
        let searched = self
            .ways
            .filter(|_| matches!(verdict, Verdict::NoError { .. } | Verdict::Property { .. }));
        if let Some(ways) = searched {
            writeln!(
                self.out,
                "Progress({}) at {}: {generated} states generated, {} distinct states found, 0 \
                 states left on queue.",
                shape.depth,
                stamp(),
                self.stats.states
            )?;
            let several = if ways == 1 {
                String::new()
            } else {
                format!("{ways} branches of ")
            };
            writeln!(
                self.out,
                "Checking {several}temporal properties for the complete state space with {} \
                 total distinct states at ({})",
                self.stats.states * ways,
                stamp()
            )?;
        }
        let mut replay = Replay::default();
        let mut lasso = false;
        let mut invariant_failed = false;
        let code = match verdict {
            Verdict::NoError { .. } => {
                self.checked(searched)?;
                self.success(generated)?;
                exit::SUCCESS
            }
            Verdict::Invariant { name, trace } => {
                writeln!(self.out, "Error: Invariant {name} is violated.")?;
                replay = self.behaviour(&trace.states)?;
                exit::VIOLATION_SAFETY
            }
            Verdict::Safety { name, trace, step } => {
                let (what, code) = if *step {
                    ("Action property", exit::VIOLATION_LIVENESS)
                } else {
                    ("Invariant", exit::VIOLATION_SAFETY)
                };
                writeln!(self.out, "Error: {what} {name} is violated.")?;
                replay = self.behaviour(&trace.states)?;
                code
            }
            Verdict::ActionInvariant { name, trace } => {
                writeln!(self.out, "Error: Action property {name} is violated.")?;
                replay = self.behaviour(&trace.states)?;
                exit::VIOLATION_LIVENESS
            }
            Verdict::Deadlock { trace } => {
                writeln!(self.out, "Error: Deadlock reached.")?;
                replay = self.behaviour(&trace.states)?;
                exit::VIOLATION_DEADLOCK
            }
            Verdict::Property {
                trace, cycle_at, ..
            } => {
                lasso = true;
                replay = self.lasso(&trace.states, *cycle_at)?;
                self.checked(searched)?;
                exit::VIOLATION_LIVENESS
            }
            Verdict::Unknown(why) => {
                // The message names what was read; TLC names an invariant
                // alone, and that past the initial states.
                let invariant = self.config.invariants.iter().find_map(|name| {
                    let why = why.strip_prefix(&format!("`{name}`"))?;
                    let of = why.strip_prefix(" could not be evaluated: ").unwrap_or(why);
                    Some((name, of.trim_start()))
                });
                let failed = self.stats.failed.clone();
                match invariant {
                    Some((name, why)) if failed.len() > 1 => {
                        invariant_failed = true;
                        writeln!(
                            self.out,
                            "Error: Evaluating invariant {name} failed.\n{why}"
                        )?;
                    }
                    Some((_, why)) => writeln!(self.out, "Error: {why}")?,
                    None => writeln!(self.out, "Error: {why}")?,
                }
                match &failed[..] {
                    [] => {}
                    [state] if failed_first => {
                        writeln!(self.out, "While working on the initial state:")?;
                        self.state(state)?;
                    }
                    states => replay = self.behaviour(states)?,
                }
                if invariant_failed {
                    exit::FAILURE_SAFETY_EVAL
                } else {
                    exit::FAILURE_SPEC_EVAL
                }
            }
        };
        if self.coverage {
            self.covered(&replay, lasso)?;
        }
        writeln!(
            self.out,
            "{generated} states generated, {} distinct states found, {} states left on queue.",
            self.stats.states, shape.left
        )?;
        if !lasso && (invariant_failed || !matches!(verdict, Verdict::Unknown(_))) {
            writeln!(
                self.out,
                "The depth of the complete state graph search is {}.",
                shape.depth
            )?;
            self.degrees(&shape.degrees)?;
        }
        Ok(code)
    }

    fn initial(&mut self, shape: &explicit::Shape) -> io::Result<()> {
        let n = self.stats.initial;
        // TLC says so at every power of two.
        let mut told = 2;
        while told < n {
            writeln!(self.out, "Computed {told} initial states...")?;
            told *= 2;
        }
        let s = |n: usize| if n == 1 { "" } else { "s" };
        if shape.initial == n || shape.initial == 0 {
            writeln!(
                self.out,
                "Finished computing initial states: {n} distinct state{} generated at {}.",
                s(n),
                stamp()
            )
        } else {
            writeln!(
                self.out,
                "Finished computing initial states: {n} state{} generated, with {} of them \
                 distinct at {}.",
                s(n),
                shape.initial,
                stamp()
            )
        }
    }

    fn checked(&mut self, searched: Option<usize>) -> io::Result<()> {
        if searched.is_some() {
            writeln!(
                self.out,
                "Finished checking temporal properties in {} at {}",
                lasted(self.started.elapsed()),
                stamp()
            )?;
        }
        Ok(())
    }

    fn success(&mut self, generated: usize) -> io::Result<()> {
        // The odds of two states under one 64-bit fingerprint. This search
        // compares states and not their fingerprints; the line is TLC's.
        let distinct = self.stats.states as f64;
        let odds = distinct * ((generated as f64 - distinct) / 2f64.powi(64));
        let odds = if odds > 0.0 {
            format!("{odds:.1E}")
        } else {
            "0.0".to_string()
        };
        writeln!(
            self.out,
            "Model checking completed. No error has been found.\n  \
             Estimates of the probability that TLC did not check all reachable states\n  \
             because two distinct states had the same fingerprint:\n  \
             calculated (optimistic):  val = {odds}"
        )
    }

    /// The states' first-reached successors: their mean, their least and
    /// most, and what 95 of 100 states stay within.
    fn degrees(&mut self, degrees: &BTreeMap<u32, usize>) -> io::Result<()> {
        let n: usize = degrees.values().sum();
        let (Some(least), Some(most)) = (degrees.keys().next(), degrees.keys().last()) else {
            return Ok(());
        };
        let sum: f64 = degrees.iter().map(|(d, k)| f64::from(*d) * *k as f64).sum();
        let mean = (sum / n as f64 + 0.5).floor();
        let rank = (n as f64 * 0.95) as usize;
        let mut seen = 0;
        let high = degrees
            .iter()
            .find(|(_, k)| {
                seen += **k;
                seen > rank
            })
            .map_or(*most, |(d, _)| *d);
        writeln!(
            self.out,
            "The average outdegree of the complete state graph is {mean} (minimum is {least}, \
             the maximum {most} and the 95th percentile is {high})."
        )
    }

    /// One state, and the line after it.
    fn state(&mut self, s: &crate::trace::State) -> io::Result<()> {
        let values: Vec<(&String, String)> = self
            .variables
            .iter()
            .filter_map(|v| {
                let value = s.get(&nixie_tla::Name::from(v.as_str()))?;
                Some((v, print::value(value)))
            })
            .collect();
        let bullet = if self.variables.len() == 1 {
            ""
        } else {
            "/\\ "
        };
        for (name, value) in values {
            writeln!(self.out, "{bullet}{name} = {value}")?;
        }
        writeln!(self.out)
    }

    /// The action `step` as a trace names it.
    fn action(&self, step: Option<&u32>) -> String {
        step.and_then(|i| self.spec.steps().get(*i as usize))
            .and_then(|s| self.source.step(s, &self.roles.next))
            .map_or_else(
                || format!("<{ACTION}>"),
                |p| format!("<{} {}>", p.name, place(&p.leaf)),
            )
    }

    /// The states of a trace, each with what led to it.
    fn states(&mut self, states: &[crate::trace::State], steps: &[u32]) -> io::Result<()> {
        for (i, s) in states.iter().enumerate() {
            let by = match i.checked_sub(1) {
                None => "<Initial predicate>".to_string(),
                Some(before) => self.action(steps.get(before)),
            };
            writeln!(self.out, "State {}: {by}", i + 1)?;
            self.state(s)?;
        }
        Ok(())
    }

    /// `trace` taken again; as it is, its actions without a name, when it
    /// cannot be.
    fn again(&self, trace: &[crate::trace::State]) -> Replay {
        explicit::replay(self.spec, trace).unwrap_or_else(|why| {
            eprintln!("note: the trace's actions are not named: {why}");
            Replay {
                states: trace.to_vec(),
                ..Replay::default()
            }
        })
    }

    fn behaviour(&mut self, trace: &[crate::trace::State]) -> io::Result<Replay> {
        writeln!(self.out, "Error: The behavior up to this point is:")?;
        let replay = self.again(trace);
        self.states(&replay.states, &replay.steps)?;
        Ok(replay)
    }

    fn lasso(&mut self, trace: &[crate::trace::State], cycle_at: usize) -> io::Result<Replay> {
        writeln!(
            self.out,
            "Error: Temporal properties were violated.\n\n\
             Error: The following behavior constitutes a counter-example:\n"
        )?;
        let (trace, cycle_at) = shortest(trace, cycle_at, &self.variables);
        let trace = &trace[..];
        let stutters = cycle_at + 1 >= trace.len();
        let mut path = trace.to_vec();
        if !stutters {
            path.push(trace[cycle_at].clone());
        }
        let replay = self.again(&path);
        let shown = replay.states.len().min(trace.len());
        self.states(&replay.states[..shown], &replay.steps)?;
        if stutters {
            writeln!(self.out, "State {}: Stuttering", trace.len() + 1)?;
        } else {
            let by = self.action(replay.steps.get(trace.len() - 1));
            writeln!(self.out, "Back to state {}: {by}\n", cycle_at + 1)?;
        }
        Ok(replay)
    }

    /// What each action gave, and the invariants by name.
    ///
    /// TLC counts at every evaluation, and it evaluates again to print a
    /// trace: the successors of the states on it, action by action up to the
    /// one it took, and the initial states where the trace has a third state
    /// or a cycle.
    fn covered(&mut self, replay: &Replay, lasso: bool) -> io::Result<()> {
        writeln!(self.out, "The coverage statistics at {}", stamp())?;
        let again = lasso || replay.states.len() > 2;
        let initial = self.stats.initial * if again { 2 } else { 1 };
        for role in &self.roles.init {
            if let Some(p) = self.source.role(role) {
                writeln!(self.out, "{}: {initial}:{initial}", p.listed())?;
            }
        }
        let steps = self.spec.steps();
        let mut counts = self.stats.counts.clone();
        for (step, n) in &replay.generated {
            if let Some(c) = counts.get_mut(*step as usize) {
                c.1 += n;
            }
        }
        let mut actions: Vec<(Placed, usize, usize)> = Vec::new();
        let written = self.spec.declared_steps().iter().map(|s| (s, (0, 0)));
        for (step, (distinct, generated)) in steps.iter().zip(counts).chain(written) {
            // The name in force where the walk goes on is an action only if
            // it took a step.
            if !step.leaf && generated == 0 {
                continue;
            }
            // One without a place of its own among others: a disjunct that is
            // `FALSE` by a definition, whose name the lowering did not keep.
            if generated == 0
                && steps.len() > 1
                && step.site == crate::explicit::names::Site::default()
            {
                continue;
            }
            let Some(p) = self.source.step(step, &self.roles.next) else {
                continue;
            };
            match actions.iter_mut().find(|(q, ..)| *q == p) {
                Some((_, d, g)) => {
                    *d += distinct;
                    *g += generated;
                }
                None => actions.push((p, distinct, generated)),
            }
        }
        actions.sort_by_key(|(p, ..)| p.key());
        for (p, distinct, generated) in actions {
            writeln!(self.out, "{}: {distinct}:{generated}", p.listed())?;
        }
        for name in &self.config.invariants {
            if let Some(p) = self.source.named(self.source.root, name) {
                writeln!(self.out, "{}", p.listed())?;
            }
        }
        for name in &self.config.properties {
            let d = nixie_tla_syntax::visible_definition(self.source.spec, self.source.root, name);
            for e in d.as_ref().map_or_else(Vec::new, implied_invariants) {
                if let Some(d) = &d
                    && !matches!(&e.kind, ExprKind::Action { .. } | ExprKind::Prefix { .. })
                {
                    let w = Written::inside(d.module, e);
                    writeln!(self.out, "<{ACTION} {}>", place(&w))?;
                }
            }
        }
        writeln!(self.out, "End of statistics.")
    }
}

/// The lasso of the same behaviour that says it once: its cycle gone around
/// one time, and entered at the first state that is on it.
fn shortest(
    trace: &[crate::trace::State],
    cycle_at: usize,
    variables: &[String],
) -> (Vec<crate::trace::State>, usize) {
    let names: Vec<nixie_tla::Name> = variables
        .iter()
        .map(|v| nixie_tla::Name::from(v.as_str()))
        .collect();
    let same = |a: &crate::trace::State, b: &crate::trace::State| {
        names.iter().all(|v| a.get(v) == b.get(v))
    };
    let (stem, cycle) = trace.split_at(cycle_at.min(trace.len()));
    let around = (1..=cycle.len())
        .filter(|p| cycle.len() % p == 0)
        .find(|p| (*p..cycle.len()).all(|i| same(&cycle[i], &cycle[i - p])))
        .unwrap_or(cycle.len());
    let mut states = [stem, &cycle[..around]].concat();
    let mut at = stem.len();
    while at > 0
        && states
            .last()
            .is_some_and(|last| same(last, &states[at - 1]))
    {
        states.pop();
        at -= 1;
    }
    (states, at)
}

/// The directories `NIXIE_TLA_LIB` names, where TLC has its library path.
#[must_use]
pub fn library_path(lib: &str) -> Vec<PathBuf> {
    lib.split(':')
        .filter(|d| !d.is_empty())
        .map(|d| Path::new(d).to_path_buf())
        .collect()
}
