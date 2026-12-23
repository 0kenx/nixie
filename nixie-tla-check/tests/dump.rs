//! `--dump`: the state graph as TLC's `-dump dot,actionlabels` writes it, and
//! the name TLC gives each step.
//!
//! A machine a model is held to is read through those names (the
//! `crates/*/tests/*.digest` of a model's machines, compared with the graph a
//! recipe dumps), so the file has to be TLC's and so have the names. The
//! names follow a walk of `Next` as written that splits it into actions
//! before any state exists (`Tool.getActionsAppl` in tla2tools); the probe
//! specification `tests/dump/NameRules.tla` states one action per rule, and
//! `tests/dump/NameRules.dot` is what TLC 2.19 made of it. Both graphs are
//! read here as that reader reads them (`crates/l1-kernel/fsm/tests/support`
//! in mitos): a state by its variables, a step by its two states and its
//! name, a step from a state to itself dropped.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// Check `src` under `cfg`, writing the state graph to a file of its own.
fn dump(src: &str, cfg: &str) -> (Verdict, Stats, String) {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    dump_loaded(&spec, cfg)
}

/// A loaded specification under `cfg`, its graph written as above.
fn dump_loaded(spec: &LoadedSpec, cfg: &str) -> (Verdict, Stats, String) {
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let form = nixie_tla_syntax::safety_form_under(
        spec,
        module,
        &nixie_tla_syntax::check_spec(spec),
        name,
        &|_| None,
    )
    .expect("decomposes");
    let roles = SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: &[],
        constraints: &[],
        subscript: None,
    };
    let prepared = explicit::Spec::prepare(
        spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    static DUMPS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "nixie-tla-dump-{}-{}.dot",
        std::process::id(),
        DUMPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let opts = Options {
        dump: Some(path.clone()),
        ..Options::default()
    };
    let mut stats = Stats::default();
    let v = explicit::check(&prepared, &opts, &mut stats);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let _ = std::fs::remove_file(&path);
    (v, stats, text)
}

/// The modules, loaded from a directory of their own.
fn loaded(files: &[(&str, &str)], root: &str) -> LoadedSpec {
    let dir = std::env::temp_dir().join(format!("nixie-tla-dump-modules-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    for (name, body) in files {
        std::fs::write(dir.join(format!("{name}.tla")), body).expect("a module is written");
    }
    let spec = nixie_tla_syntax::Loader::new()
        .load(&dir.join(format!("{root}.tla")))
        .expect("loads");
    let _ = std::fs::remove_dir_all(&dir);
    spec
}

// ======== a reader of what TLC writes, as the machine tests read it ========

/// A value of a TLC state, as far as the graphs at hand go.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Str(String),
    Bool(bool),
    Int(i128),
    Set(BTreeSet<Value>),
    Seq(Vec<Value>),
    Rec(BTreeMap<String, Value>),
}

/// A state: its variables.
type State = BTreeMap<String, Value>;
/// A step: the two states and the name TLC wrote on it.
type Step = (State, String, State);

/// Read the label of a node: a string of the dot language, then TLC's values.
fn vars(label: &str) -> State {
    let mut text = String::with_capacity(label.len());
    let mut chars = label.chars();
    while let Some(c) = chars.next() {
        match if c == '\\' { chars.next() } else { None } {
            Some('n') => text.push('\n'),
            Some(other) => text.push(other),
            None => text.push(c),
        }
    }
    state_of(&text)
}

/// Read a state as TLC prints it: `/\\ name = value`, a variable to a line.
fn state_of(text: &str) -> State {
    let mut r = Reader(text);
    let mut found = State::new();
    while r.take("/\\") {
        let name = r.name();
        r.expect("=");
        found.insert(name, r.value());
    }
    r.space();
    assert!(r.0.is_empty(), "what is left of a state: {}", r.0);
    found
}

struct Reader<'a>(&'a str);

impl Reader<'_> {
    fn space(&mut self) {
        self.0 = self.0.trim_start();
    }
    fn take(&mut self, token: &str) -> bool {
        self.space();
        if let Some(rest) = self.0.strip_prefix(token) {
            self.0 = rest;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, token: &str) {
        assert!(self.take(token), "expected {token} at: {}", self.0);
    }
    fn name(&mut self) -> String {
        self.space();
        let end = self
            .0
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(self.0.len());
        assert!(end > 0, "expected a name at: {}", self.0);
        let (name, rest) = self.0.split_at(end);
        self.0 = rest;
        name.to_owned()
    }
    fn list(&mut self, close: &str) -> Vec<Value> {
        let mut items = Vec::new();
        if self.take(close) {
            return items;
        }
        loop {
            items.push(self.value());
            if self.take(close) {
                return items;
            }
            self.expect(",");
        }
    }
    fn value(&mut self) -> Value {
        if self.take("<<") {
            Value::Seq(self.list(">>"))
        } else if self.take("{") {
            Value::Set(self.list("}").into_iter().collect())
        } else if self.take("[") {
            let mut fields = BTreeMap::new();
            loop {
                let key = self.name();
                self.expect("|->");
                fields.insert(key, self.value());
                if self.take("]") {
                    return Value::Rec(fields);
                }
                self.expect(",");
            }
        } else if self.take("\"") {
            let end = self.0.find('"').expect("the end of a string");
            let text = self.0[..end].to_owned();
            self.0 = &self.0[end + 1..];
            Value::Str(text)
        } else {
            match self.name().as_str() {
                "TRUE" => Value::Bool(true),
                "FALSE" => Value::Bool(false),
                // TLC writes a set of numbers that follow one another as
                // `1..3` where the model built it with `..`.
                number => {
                    let first: i128 = number.parse().expect("a value TLC wrote");
                    if self.0.starts_with("..") {
                        self.0 = &self.0[2..];
                        let last: i128 = self.name().parse().expect("a value TLC wrote");
                        Value::Set((first..=last).map(Value::Int).collect())
                    } else {
                        Value::Int(first)
                    }
                }
            }
        }
    }
}

/// The graph of a dump: its states and its named steps.
fn graph(dot: &str) -> (BTreeSet<State>, BTreeSet<Step>) {
    let mut nodes: BTreeMap<String, State> = BTreeMap::new();
    let mut edges: Vec<(String, String, String)> = Vec::new();
    for line in dot.lines() {
        let Some((head, rest)) = line.split_once(" [label=\"") else {
            continue;
        };
        if let Some((from, to)) = head.split_once(" -> ") {
            let name = &rest[..rest.find('"').expect("the end of a name")];
            edges.push((from.to_owned(), name.to_owned(), to.to_owned()));
        } else {
            let label = &rest[..rest.rfind('"').expect("the end of a label")];
            nodes.insert(head.to_owned(), vars(label));
        }
    }
    let steps = edges
        .into_iter()
        .map(|(a, name, b)| (nodes[&a].clone(), name, nodes[&b].clone()))
        .filter(|(a, _, b)| a != b)
        .collect();
    (nodes.into_values().collect(), steps)
}

/// The names on the steps of a dump, each with how many steps carry it.
fn names(dot: &str) -> BTreeMap<String, usize> {
    let mut out: BTreeMap<String, usize> = BTreeMap::new();
    for line in dot.lines() {
        if let Some((head, rest)) = line.split_once(" [label=\"")
            && head.contains(" -> ")
            && let Some(end) = rest.find('"')
        {
            *out.entry(rest[..end].to_owned()).or_default() += 1;
        }
    }
    out
}

const RULES: &str = include_str!("dump/NameRules.tla");
const RULES_CFG: &str = include_str!("dump/NameRules.cfg");
const TLC_DUMP: &str = include_str!("dump/NameRules.dot");

/// The graph nixie-tla writes is the graph TLC wrote of the same model:
/// every state with the same variables, every step under the same name.
#[test]
fn the_dump_is_tlc_dump_of_the_probe() {
    let (v, stats, dot) = dump(RULES, RULES_CFG);
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    let (want_states, want_steps) = graph(TLC_DUMP);
    let (got_states, got_steps) = graph(&dot);
    assert_eq!(got_states, want_states, "the states");
    assert_eq!(got_steps, want_steps, "the steps under their names");
    assert_eq!(stats.dumped, Some((96, 936)), "states and steps written");
    assert_eq!(want_states.len(), 96);
    assert_eq!(want_steps.len(), 480);
}

/// A role read in a module that `EXTENDS` the model, as every `<Model>Checks.tla`
/// of mitos is checked: SANY wraps none of the model's definitions in a
/// substitution node for an `EXTENDS`, and TLC's walk enters them as it
/// enters any definition's. So the steps carry the actions' names. The model
/// was entered through the instance machinery, which marks a member of a
/// module that declares variables as one whole action – and every step was
/// `Next`.
#[test]
fn a_dump_through_an_extending_module_names_the_steps_as_the_model_does() {
    let spec = loaded(
        &[
            (
                "Model",
                r"---- MODULE Model ----
VARIABLE x
Init == x = 0
Go == x < 2 /\ x' = x + 1
Back == x > 0 /\ x' = x - 1
Next == Go \/ Back
Spec == Init /\ [][Next]_x
====",
            ),
            (
                "ModelChecks",
                r"---- MODULE ModelChecks ----
EXTENDS Model
Whole == x <= 2
====",
            ),
        ],
        "ModelChecks",
    );
    let (v, stats, dot) = dump_loaded(&spec, "SPECIFICATION Spec\nINVARIANT Whole\n");
    assert!(matches!(v, Verdict::NoError { .. }), "{v:?}");
    assert_eq!(
        stats.dumped,
        Some((3, 4)),
        "three states, every step between them"
    );
    let mut names: Vec<(String, usize)> = names(&dot).into_iter().collect();
    names.sort();
    assert_eq!(
        names,
        vec![("Back".to_string(), 2), ("Go".to_string(), 2)],
        "every step under its action's name, none under `Next`"
    );
}

/// A definition a configuration replaces is entered under the name of the one
/// put in its place, as every mutant of a `<Model>Checks.tla` is: TLC reads
/// `Pop <- Mut_Pop` where the definition is read, and names the step after
/// the definition it entered.
///
/// TLC 2.19: 3 distinct states, `Go` twice and `Mut_Back` once.
#[test]
fn a_replaced_action_names_its_steps_after_the_replacement() {
    let spec = loaded(
        &[
            (
                "Model",
                r"---- MODULE Model ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Go == x < 2 /\ x' = x + 1
Back == x > 0 /\ x' = x - 1
Next == Go \/ Back
Spec == Init /\ [][Next]_x
====",
            ),
            (
                "ModelChecks",
                r"---- MODULE ModelChecks ----
EXTENDS Model
Mut_Back == x > 1 /\ x' = 0
Whole == x <= 2
====",
            ),
        ],
        "ModelChecks",
    );
    let (_, _, dot) = dump_loaded(
        &spec,
        "CONSTANT Back <- Mut_Back\nSPECIFICATION Spec\nINVARIANT Whole\n",
    );
    let names: Vec<(String, usize)> = names(&dot).into_iter().collect();
    assert_eq!(
        names,
        vec![("Go".to_string(), 2), ("Mut_Back".to_string(), 1)]
    );
}

/// A model value is written by its bare name, wherever it stands, and a
/// function on model values is no record: the labels are TLC 2.19's, but for
/// the string of the same spelling, which keeps its quotes.
#[test]
fn a_model_value_is_written_as_tlc_writes_it() {
    let (_, _, dot) = dump(
        r#"---- MODULE Model ----
CONSTANTS Ps, o
VARIABLES pc, last
Init == pc = [p \in Ps |-> "p1"] /\ last = <<o, "o">>
Next == last' = <<{o}, [at |-> o]>> /\ UNCHANGED pc
Spec == Init /\ [][Next]_<<pc, last>>
OK == TRUE
===="#,
        "CONSTANTS Ps = {p1, p2}\n o = o\nSPECIFICATION Spec\nINVARIANT OK\n",
    );
    let labels: Vec<&str> = dot
        .lines()
        .filter(|l| !l.contains(" -> "))
        .filter_map(|l| l.split_once("[label=\"")?.1.rsplit_once('"'))
        .map(|(label, _)| label)
        .collect();
    let pc = r#"/\\ pc = (p1 :> \"p1\" @@ p2 :> \"p1\")"#;
    assert_eq!(
        labels,
        [
            format!(r#"/\\ last = <<o, \"o\">>\n{pc}"#),
            format!(r"/\\ last = <<{{o}}, [at |-> o]>>\n{pc}"),
        ]
    );
}

/// The file is TLC's format through and through: the head, a filled node for
/// an initial state and a bare one for a reached state, an edge with the
/// colour attributes whether or not there is a colour, the ranks, the close.
#[test]
fn the_file_is_in_tlc_format() {
    let (_, _, dot) = dump(RULES, RULES_CFG);
    let lines: Vec<&str> = dot.lines().collect();
    assert_eq!(
        lines[..4],
        [
            "strict digraph DiskGraph {",
            "nodesep=0.35;",
            "subgraph cluster_graph {",
            "color=\"white\";"
        ]
    );
    assert_eq!(lines[lines.len() - 2..], ["}", "}"]);
    let nodes = lines
        .iter()
        .filter(|l| l.contains(" [label=\"") && !l.contains(" -> "))
        .collect::<Vec<_>>();
    assert_eq!(nodes.len(), 96, "one line per state");
    assert_eq!(
        nodes
            .iter()
            .filter(|l| l.ends_with("\",style = filled]"))
            .count(),
        1,
        "the initial state, and only it, is filled"
    );
    assert!(nodes[0].starts_with("0 [label="), "the initial state is 0");
    assert!(
        nodes[1..].iter().all(|l| l.ends_with("\"]")),
        "a reached state's bare label"
    );
    let edges = lines
        .iter()
        .filter(|l| l.contains(" -> "))
        .collect::<Vec<_>>();
    assert_eq!(edges.len(), 936);
    assert!(edges.iter().all(
        |l| l.contains("[label=\"") && l.ends_with("\",color=\"black\",fontcolor=\"black\"];")
    ));
    let first_rank = lines
        .iter()
        .position(|l| l.starts_with("{rank = same; "))
        .expect("ranks");
    assert_eq!(
        lines[first_rank..]
            .iter()
            .filter(|l| l.starts_with("{rank = same; "))
            .count(),
        7,
        "one rank per depth, the initial state alone at 1"
    );
    assert!(lines[first_rank].starts_with("{rank = same; 0;"));
    let ranked: usize = lines[first_rank..lines.len() - 2]
        .iter()
        .map(|l| l.matches(';').count() - 1)
        .sum();
    assert_eq!(ranked, 96, "every state is in one rank");
}

/// The rules of the name, each on the action that states it.
#[test]
fn every_rule_of_the_name() {
    let (_, _, dot) = dump(RULES, RULES_CFG);
    let got = names(&dot);
    assert_eq!(got, names(TLC_DUMP));
    // A definition is entered under its own name, a bound variable being of
    // the constant level; and its disjunction as written is split further.
    assert_eq!(got["Step"], 72);
    assert_eq!(got["A"], 96);
    assert_eq!(got["B"], 96);
    // An application whose argument reads the state is not entered: one
    // action under its name, its inner definitions left alone.
    assert_eq!(got["Whole"], 168);
    assert!(!got.contains_key("W1") && !got.contains_key("W2"));
    // A conjunction stops the walk, and `=>` and `IF` are one action each.
    assert_eq!(got["Stops"], 96);
    assert_eq!(got["Implies"], 96);
    assert_eq!(got["If"], 96);
    // An `\E` whose bound reads the state is one action, `Dependent`.
    assert_eq!(got["Dependent"], 72);
    // A conjunct written bare in `Next` is `Next`, as TLC names it.
    assert_eq!(got["Next"], 12);
}

/// The states carry TLC's values: a function of strings is a record, a set
/// of strings is in TLC's order, and a `CHOOSE` that is not a singleton is
/// TLC's least member – by size first, where the order is not the
/// lexicographic one (`{3}` before `{1, 2}`, `[a |-> 1]` before
/// `[a |-> 1, b |-> 2]`).
#[test]
fn the_values_are_tlc_choice_and_syntax() {
    let (_, _, dot) = dump(RULES, RULES_CFG);
    let (states, _) = graph(&dot);
    let picked = states
        .iter()
        .filter(|s| s["q"] != Value::Seq(Vec::new()))
        .collect::<Vec<_>>();
    assert_eq!(
        picked.len(),
        48,
        "the states `Pick` reached, one per state it was enabled in"
    );
    for s in &picked {
        assert_eq!(
            s["q"],
            Value::Seq(vec![
                Value::Set([Value::Int(3)].into_iter().collect()),
                Value::Rec([("a".to_string(), Value::Int(1))].into_iter().collect()),
            ]),
            "CHOOSE took the shorter member"
        );
    }
    let init: State = [
        ("x".to_string(), Value::Int(0)),
        ("y".to_string(), Value::Int(0)),
        (
            "pc".to_string(),
            Value::Rec(
                [
                    ("t1".to_string(), Value::Str("run".into())),
                    ("t2".to_string(), Value::Str("run".into())),
                ]
                .into_iter()
                .collect(),
            ),
        ),
        ("q".to_string(), Value::Seq(Vec::new())),
    ]
    .into_iter()
    .collect();
    assert!(states.contains(&init));
    // The record is written in TLC's record syntax, not as a function.
    assert!(dot.contains("pc = [t1 |-> \\\"run\\\", t2 |-> \\\"run\\\"]"));
    assert!(
        !dot.contains(":>"),
        "no function syntax where TLC writes a record"
    );
}

// ======== the command line ========

struct Run {
    code: i32,
    out: String,
    err: String,
}

fn run(args: &[&str]) -> Run {
    let o = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
        .args(args)
        .output()
        .expect("the binary runs");
    Run {
        code: o.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&o.stdout).into_owned(),
        err: String::from_utf8_lossy(&o.stderr).into_owned(),
    }
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("nixie-tla-dump-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

/// `--version` prints `nixie-tla <version>` and nothing else, exit 0,
/// wherever it stands on the command line: a recipe that pins a build greps
/// for it before running anything.
#[test]
fn version_is_the_version() {
    for args in [
        vec!["--version"],
        vec!["-V"],
        vec!["check", "--version"],
        vec!["check", "--engine=explicit", "--version", "x.tla"],
    ] {
        let r = run(&args);
        assert_eq!(r.code, 0, "{args:?}: {} {}", r.out, r.err);
        assert_eq!(
            r.out,
            format!("nixie-tla {}\n", env!("CARGO_PKG_VERSION")),
            "{args:?}"
        );
        assert!(r.err.is_empty(), "{args:?}: {}", r.err);
    }
}

/// `--dump=FILE` writes the graph to `FILE`; it needs `--engine=explicit`,
/// and cannot go with `--reduce` or `--induct`, which it says.
#[test]
fn dump_is_a_file_under_the_explicit_engine() {
    let dir = scratch("cli");
    let spec = dir.join("NameRules.tla");
    std::fs::write(&spec, RULES).expect("writes the specification");
    std::fs::write(dir.join("NameRules.cfg"), RULES_CFG).expect("writes the configuration");
    let dot = dir.join("graph.dot");
    let r = run(&[
        "check",
        "--engine=explicit",
        &format!("--config={}", dir.join("NameRules.cfg").display()),
        &format!("--dump={}", dot.display()),
        &spec.display().to_string(),
    ]);
    assert_eq!(r.code, 0, "{} {}", r.out, r.err);
    assert!(r.out.contains("the state graph is in"), "{}", r.out);
    let (got_states, got_steps) = graph(&std::fs::read_to_string(&dot).expect("the dump"));
    let (want_states, want_steps) = graph(TLC_DUMP);
    assert_eq!((got_states, got_steps), (want_states, want_steps));

    let r = run(&[
        "check",
        &format!("--dump={}", dot.display()),
        &spec.display().to_string(),
    ]);
    assert_eq!(r.code, 255);
    assert!(
        r.err.contains("--dump needs --engine=explicit"),
        "{}",
        r.err
    );
    let r = run(&[
        "check",
        "--engine=explicit",
        "--reduce",
        &format!("--dump={}", dot.display()),
        &spec.display().to_string(),
    ]);
    assert_eq!(r.code, 255);
    assert!(
        r.err.contains("--dump and --reduce cannot go together"),
        "{}",
        r.err
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A sink that writes down what it is told, as the reader of a dump reads it.
#[derive(Default)]
struct Told {
    states: Vec<(bool, State)>,
    steps: Vec<(u32, u32, String)>,
    /// How many states to take before it fails.
    fails_after: Option<usize>,
}

impl explicit::graph::GraphSink for Told {
    fn state(
        &mut self,
        id: u32,
        parent: Option<u32>,
        names: &[nixie_tla::Name],
        values: &nixie_tla_check::trace::State,
    ) -> Result<(), String> {
        assert_eq!(
            id as usize,
            self.states.len(),
            "the states are numbered as they come"
        );
        assert!(parent.is_none_or(|p| p < id), "a parent is told first");
        if self.fails_after == Some(self.states.len()) {
            return Err("the sink is full".into());
        }
        let text: String = names
            .iter()
            .map(|n| format!("/\\ {n} = {}\n", values[n].as_tlc()))
            .collect();
        self.states.push((parent.is_none(), state_of(&text)));
        Ok(())
    }

    fn step(&mut self, from: u32, to: u32, action: Option<&nixie_tla::Name>) -> Result<(), String> {
        assert!(
            (from.max(to) as usize) < self.states.len(),
            "both states are told first"
        );
        let name = action.map_or(String::new(), ToString::to_string);
        self.steps.push((from, to, name));
        Ok(())
    }
}

fn name_rules() -> explicit::graph::Model {
    let at = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/dump");
    explicit::graph::Model::new(at.join("NameRules.tla"), at.join("NameRules.cfg"))
}

/// From the two files, with no file between: the graph TLC wrote.
#[test]
fn a_sink_is_told_the_graph_tlc_writes() {
    let mut told = Told::default();
    let stats = explicit::graph::state_graph(&name_rules(), &mut told).expect("no error");
    assert_eq!(stats.states, told.states.len());
    assert_eq!(stats.dumped, None, "nothing is written");
    let found: BTreeSet<Step> = told
        .steps
        .iter()
        .map(|(a, b, name)| {
            let state = |at: &u32| told.states[*at as usize].1.clone();
            (state(a), name.clone(), state(b))
        })
        .filter(|(a, _, b)| a != b)
        .collect();
    let (states, steps) = graph(TLC_DUMP);
    assert_eq!(found, steps);
    let found: BTreeSet<State> = told.states.iter().map(|(_, state)| state.clone()).collect();
    assert_eq!(found, states);
    assert!(told.states.iter().any(|(initial, _)| *initial));
}

/// The error of a sink ends the search, and is its reason.
#[test]
fn a_sink_that_fails_ends_the_search() {
    let mut told = Told {
        fails_after: Some(1),
        ..Told::default()
    };
    let why = explicit::graph::state_graph(&name_rules(), &mut told).expect_err("it failed");
    assert!(why.contains("the sink is full"), "{why}");
    assert_eq!(told.states.len(), 1);
}

/// What the graph would be a part of is an error: too few states allowed, a file missing.
#[test]
fn a_graph_that_is_not_whole_is_an_error() {
    let mut model = name_rules();
    model.max_states = 1;
    let why = explicit::graph::state_graph(&model, &mut Told::default()).expect_err("a budget");
    assert!(why.contains("budget"), "{why}");
    model.config = "none.cfg".into();
    assert!(explicit::graph::state_graph(&model, &mut Told::default()).is_err());
}
