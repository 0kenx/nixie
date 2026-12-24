//! The breadth-first search on several threads (`--workers=N`): what it
//! finds is what one thread finds.
//!
//! A layer of the search is expanded by several threads and merged in the
//! order the one-threaded search would have reached its states
//! (`nixie-tla-check/src/explicit/search.rs`). Every cell below was checked
//! against TLC 2.19 first – its verdict, its distinct states, the states it
//! generated and its depth are TLC's – and every thread count is held to
//! the one-threaded search's own report, the trace a violation prints
//! included.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};

/// A grid of `N + 1` by `N + 1` positions and three levels, each walked
/// one way at a time, with a corner no step leaves: a deadlock, and a wide
/// frontier at every depth.
const GRID: &str = r#"
---- MODULE Grid ----
EXTENDS Naturals
CONSTANTS N
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ (x < N /\ x' = x + 1 /\ UNCHANGED <<y, z>>)
        \/ (y < N /\ y' = y + 1 /\ UNCHANGED <<x, z>>)
        \/ (z < 2 /\ z' = z + 1 /\ UNCHANGED <<x, y>>)
Spec == Init /\ [][Next]_<<x, y, z>>
TypeOK == x \in 0..N /\ y \in 0..N /\ z \in 0..2
Kept == x <= N
Corner == ~(x = N /\ y = N /\ z = 2)
NoStall == [][~(x' = x /\ y' = y)]_<<x, y, z>>
====
"#;

/// Two counters around a ring of four, under a fairness clause or without
/// one: liveness on the full graph.
const LOOP: &str = r#"
---- MODULE Loop ----
EXTENDS Naturals
VARIABLE n
Init == n = 0 \/ n = 1
Next == n' = (n + 1) % 4
Spec == Init /\ [][Next]_n
FairSpec == Spec /\ WF_n(Next)
TypeOK == n \in 0..3
Visits == [](n = 0 ~> n = 2)
Never == [](n = 0 ~> n = 5)
====
"#;

/// One state reached from many parents of one layer – every fifth of
/// `0..N` steps to it – with a violation in it alone, and the first of
/// those parents slow to expand where the others are quick: the threads
/// offer the state from a parent the one-threaded search reaches later,
/// and the race is lost by the one it reaches first.
const FANIN: &str = r#"
---- MODULE Fanin ----
EXTENDS Integers
CONSTANTS N
VARIABLE x
Init == x \in 0..N
Slow0(v) == \A i \in 1..(IF v = 0 THEN 200 ELSE 1):
             \A j \in 1..200: \A k \in 1..20: (i * j + k + v) % 3 >= 0
Next == /\ x' = 10000 + (x % 5)
        /\ (x # 0 \/ Slow0(x))
Spec == Init /\ [][Next]_x
Low == x # 10000
====
"#;

/// Two processes with nothing in common: the reduction's smallest subject.
const CYCLE: &str = r#"
---- MODULE Cycle ----
VARIABLE x, z
Init == x = 0 /\ z = 0
P == \/ (x = 0 /\ x' = 1 /\ z' = z)
    \/ (x = 1 /\ x' = 0 /\ z' = z)
Q == \/ (z = 0 /\ z' = 2 /\ x' = x)
    \/ (z = 0 /\ z' = 1 /\ x' = x)
    \/ (z = 1 /\ z' = 0 /\ x' = x)
Next == P \/ Q
Inv == z # 2
Spec == Init /\ [][Next]_<<x, z>>
====
"#;

const GRID_4: &str = "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n";
const GRID_5: &str = "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n";

/// How long a check may take before the test calls it hung: a layer that
/// waits for a thread which never came is a defect, not a slow test.
const PATIENCE: std::time::Duration = std::time::Duration::from_secs(120);

/// The thread counts every cell is run on, the one-threaded search first.
const THREADS: [usize; 6] = [1, 2, 3, 4, 5, 8];

/// Check `src` under `cfg` on `workers` threads, every layer given to them
/// whatever its size. A check that does not return in [`PATIENCE`] fails
/// the test instead of hanging the binary.
fn run(src: &'static str, cfg: &'static str, workers: usize) -> (Verdict, Stats) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(check(src, cfg, workers));
    });
    rx.recv_timeout(PATIENCE).unwrap_or_else(|e| {
        panic!("the search on {workers} thread(s) did not return in {PATIENCE:?}: {e}")
    })
}

fn check(src: &'static str, cfg: &'static str, workers: usize) -> (Verdict, Stats) {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = nixie_tla_syntax::safety_form_under(
        &spec,
        module,
        &nixie_tla_syntax::check_spec(&spec),
        name,
        &constant,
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
        &spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    let opts = Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        workers,
        small_layer: 0,
        coverage: true,
        ..Options::default()
    };
    let mut stats = Stats::default();
    let v = explicit::check(&prepared, &opts, &mut stats);
    (v, stats)
}

/// What a run says, without its timing: the verdict with the trace it
/// prints, and the counters.
fn report((v, s): &(Verdict, Stats)) -> String {
    let verdict = match v {
        Verdict::NoError { proved } => format!("NoError {proved:?}"),
        Verdict::Invariant { name, trace } => format!("Invariant {name}\n{trace}"),
        Verdict::ActionInvariant { name, trace } => format!("ActionInvariant {name}\n{trace}"),
        Verdict::Deadlock { trace } => format!("Deadlock\n{trace}"),
        Verdict::Safety { name, trace, step } => {
            format!("Safety {name} on a step {step}\n{trace}")
        }
        Verdict::Property {
            name,
            trace,
            cycle_at,
        } => format!("Property {name} at {cycle_at}\n{trace}"),
        Verdict::Unknown(why) => format!("Unknown {why}"),
    };
    format!(
        "{verdict}; states {} generated {} depth {} evaluations {} kept {} reduced {}",
        s.states, s.generated, s.depth, s.invariant_evaluations, s.invariant_memo_hits, s.reduced
    )
}

/// What each action gave the search, a line each.
fn actions(s: &Stats) -> String {
    s.coverage.iter().fold(String::new(), |mut out, c| {
        let at =
            c.at.as_ref()
                .map_or_else(String::new, |at| format!(" {}:{}", at.line, at.column));
        out.push_str(&format!(
            "\n<{}{at}> {}:{}",
            c.name, c.distinct, c.generated
        ));
        out
    })
}

/// The cell on every thread count: its report and how many of its layers
/// were given to the threads, the one-threaded search first.
///
/// What each action gave is the same on every count too, a search that a
/// violation ends included.
fn everywhere(src: &'static str, cfg: &'static str) -> Vec<(String, usize)> {
    let mut first = None;
    THREADS
        .iter()
        .map(|&w| {
            let out = run(src, cfg, w);
            let gave = actions(&out.1);
            assert!(!gave.is_empty(), "the actions are counted");
            assert_eq!(first.get_or_insert(gave.clone()), &gave, "{w} thread(s)");
            (report(&out), out.1.shared_layers)
        })
        .collect()
}

/// The reports, without the counts of shared layers.
fn said(runs: &[(String, usize)]) -> Vec<String> {
    runs.iter().map(|(r, _)| r.clone()).collect()
}

/// Every report is the first, which is the one-threaded search's; and the
/// threads did take the layers, since every layer here is given to them.
fn agree(runs: &[(String, usize)]) {
    assert_eq!(runs[0].1, 0, "one thread shares nothing");
    for (w, (r, shared)) in THREADS.iter().zip(runs) {
        assert_eq!(r, &runs[0].0, "{w} thread(s) report otherwise");
        if *w > 1 {
            assert!(*shared > 0, "{w} thread(s) took no layer");
        }
    }
}

#[test]
fn every_thread_count_finds_what_tlc_finds() {
    // TLC: `Deadlock reached.`, 171 states generated, 75 distinct states
    // found, depth 11.
    let runs = everywhere(GRID, GRID_4);
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("Deadlock\n"), "{}", reports[0]);
    assert!(
        reports[0].ends_with("; states 75 generated 171 depth 11 evaluations 80 kept 70 reduced 0"),
        "{}",
        reports[0]
    );

    // TLC: `Deadlock reached.`, 253 generated, 108 distinct, depth 13.
    let runs = everywhere(GRID, GRID_5);
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("Deadlock\n"), "{}", reports[0]);
    assert!(
        reports[0]
            .ends_with("; states 108 generated 253 depth 13 evaluations 114 kept 102 reduced 0"),
        "{}",
        reports[0]
    );
}

#[test]
fn a_violated_invariant_is_reported_as_the_one_thread_reports_it() {
    // TLC: `Invariant Corner is violated.`, 169 states generated, 75
    // distinct states found, depth 11. The corner is found by many states
    // of one layer at once: the lowest of them is the one named, as it is
    // on one thread.
    let runs = everywhere(
        GRID,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept Corner\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("Invariant Corner\n"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0].contains("\n  /\\ x = 4\n  /\\ y = 4\n  /\\ z = 2\n"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0]
            .ends_with("; states 75 generated 169 depth 10 evaluations 155 kept 70 reduced 0"),
        "{}",
        reports[0]
    );
}

#[test]
fn a_state_reached_from_many_parents_of_a_layer_is_reported_from_the_first() {
    // TLC: `Invariant Low is violated.`, `x = 0` then `x = 10000`, 202
    // states generated, 202 distinct states found, depth 1. A thread that
    // finds a state another thread of the layer offered takes its edge to
    // the offer; the state is the one-threaded search's at its first
    // generation, and so is the violation in it – whichever thread
    // offered it, the trace and the counters are the one thread's.
    let runs = everywhere(
        FANIN,
        "CONSTANTS N = 200\nSPECIFICATION Spec\nINVARIANTS Low\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("Invariant Low\n"), "{}", reports[0]);
    assert!(
        reports[0].contains("\n  /\\ x = 0\nState 1:\n  /\\ x = 10000\n"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0].ends_with("; states 202 generated 202 depth 1 evaluations 202 kept 0 reduced 0"),
        "{}",
        reports[0]
    );
}

#[test]
fn a_violated_step_property_is_reported_as_the_one_thread_reports_it() {
    // TLC: `Action property NoStall is violated.`, 4 states generated, 4
    // distinct states found, depth 2.
    let runs = everywhere(
        GRID,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK\nPROPERTIES NoStall\n",
    );
    agree(&runs);
    let reports = said(&runs);
    // An implied action: reported on the step, as TLC reports it.
    assert!(
        reports[0].starts_with("Safety NoStall on a step true\n"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0].ends_with("; states 4 generated 4 depth 1 evaluations 4 kept 0 reduced 0"),
        "{}",
        reports[0]
    );
}

/// A ring of `N` positions for each of two walkers beside a switch and a
/// lamp, and checks that read a cell or two of a state each: most of their
/// verdicts are known from a state that differs in what they do not read.
/// `Late` and `LateStep` fail in one corner alone, long after they have held
/// of everything like it but for the one cell that says so.
const RELEVANT: &str = r#"
---- MODULE Relevant ----
EXTENDS Naturals
CONSTANTS N
VARIABLES at, on, lamp
vars == <<at, on, lamp>>
Init == at = [w \in {"p", "q"} |-> 0] /\ on = {} /\ lamp = [k \in {"r", "g"} |-> 0]
Walk(w) == at[w] < N /\ at' = [at EXCEPT ![w] = @ + 1] /\ UNCHANGED <<on, lamp>>
Switch(w) == w \notin on /\ on' = on \cup {w} /\ UNCHANGED <<at, lamp>>
Light(k) == lamp[k] = 0 /\ on # {} /\ lamp' = [lamp EXCEPT ![k] = 1] /\ UNCHANGED <<at, on>>
Next == (\E w \in {"p", "q"} : Walk(w) \/ Switch(w)) \/ \E k \in {"r", "g"} : Light(k)
Spec == Init /\ [][Next]_vars
TypeOK == at \in [{"p", "q"} -> 0..N] /\ on \subseteq {"p", "q"} /\ lamp \in [{"r", "g"} -> 0..1]
Lit == \A k \in {"r", "g"} : lamp[k] = 0 \/ on # {}
Shape == DOMAIN at = {"p", "q"} /\ (CHOOSE k \in {"g", "r"} : lamp[k] = 1 \/ k = "r") \in {"r", "g"}
Late == lamp["r"] = 0 \/ "q" \notin on \/ at["p"] < N \/ at["q"] < N
Grows == [][\A w \in {"p", "q"} : at'[w] >= at[w]]_vars
Stays == [][on' = on \/ lamp' = lamp]_vars
LateStep == [][lamp'["g"] = lamp["g"] \/ at["p"] < N \/ at["q"] < N \/ "q" \notin on]_vars
====
"#;

#[test]
fn a_check_known_by_what_it_read_is_reported_as_if_evaluated() {
    // TLC: `Model checking completed. No error has been found.`, 13 distinct
    // sets of switch and lamps by 21 * 21 positions.
    const HOLDS: &str = "CONSTANTS N = 20\nSPECIFICATION Spec\nINVARIANTS TypeOK Lit Shape\n\
                         PROPERTIES Grows Stays\nCHECK_DEADLOCK FALSE\n";
    let runs = everywhere(RELEVANT, HOLDS);
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(
        reports[0].contains("; states 5733 generated "),
        "{}",
        reports[0]
    );

    // The corner is forty steps of the walkers, one of the switch and one of
    // the lamp away.
    let runs = everywhere(
        RELEVANT,
        "CONSTANTS N = 20\nSPECIFICATION Spec\nINVARIANTS TypeOK Lit Shape Late\n\
         PROPERTIES Grows Stays\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("Invariant Late\n"), "{}", reports[0]);
    assert!(reports[0].contains("State 42:\n"), "{}", reports[0]);
    assert!(!reports[0].contains("State 43:\n"), "{}", reports[0]);

    let runs = everywhere(
        RELEVANT,
        "CONSTANTS N = 20\nSPECIFICATION Spec\nINVARIANTS TypeOK Lit Shape\n\
         PROPERTIES Grows Stays LateStep\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("Safety LateStep on a step true\n"),
        "{}",
        reports[0]
    );
    assert!(reports[0].contains("State 42:\n"), "{}", reports[0]);
    assert!(!reports[0].contains("State 43:\n"), "{}", reports[0]);
}

/// `p'` is what `p` is defined as, read in the next state: a check judged by
/// its parts, each under what the `LET` around it is, may not take it for the
/// value `p` has.
#[test]
fn a_let_read_primed_is_its_definition_in_the_next_state() {
    const SRC: &str = r#"
---- MODULE LetPrime ----
EXTENDS Naturals
CONSTANTS N
VARIABLES at, lamp
vars == <<at, lamp>>
Init == at = [w \in {"p", "q"} |-> 0] /\ lamp = 0
Walk(w) == at[w] < N /\ at' = [at EXCEPT ![w] = @ + 1] /\ UNCHANGED lamp
Light == lamp' = 1 - lamp /\ UNCHANGED at
Next == (\E w \in {"p", "q"} : Walk(w)) \/ Light
Spec == Init /\ [][Next]_vars
Rises == [][LET p == at["p"] IN p' >= p /\ (p' = p + 1 \/ at'["q"] >= at["q"])]_vars
Rests == [][LET p == at["p"]
                r == p + 0
            IN r' = r \/ p < N - 1 \/ at["q"] < N \/ lamp = 0]_vars
====
"#;
    // TLC: `No error has been found.`, `50 distinct states found`.
    let runs = everywhere(
        SRC,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nPROPERTY Rises\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(reports[0].contains("; states 50 "), "{}", reports[0]);

    // TLC: `Action property Rests is violated.`, by a trace of ten states.
    let runs = everywhere(
        SRC,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nPROPERTY Rests\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(!reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(reports[0].contains("Rests"), "{}", reports[0]);
}

#[test]
fn a_liveness_property_is_decided_as_the_one_thread_decides_it() {
    // Without fairness a behaviour may stutter in `n = 0`: the property is
    // violated there and then. TLC: `Temporal properties were violated.`,
    // 6 states generated, 4 distinct states found.
    let runs = everywhere(
        LOOP,
        "SPECIFICATION Spec\nINVARIANTS TypeOK\nPROPERTIES Visits\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("Property Visits at 0\n"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0].ends_with("; states 4 generated 6 depth 3 evaluations 4 kept 0 reduced 0"),
        "{}",
        reports[0]
    );

    // Under the fairness clause every counter goes round: TLC, `No error
    // has been found.`, 6 states generated, 4 distinct states found, depth 3.
    let runs = everywhere(
        LOOP,
        "SPECIFICATION FairSpec\nINVARIANTS TypeOK\nPROPERTIES Visits\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("NoError [\"Visits\"]"),
        "{}",
        reports[0]
    );
    assert!(
        reports[0].ends_with("; states 4 generated 6 depth 3 evaluations 4 kept 0 reduced 0"),
        "{}",
        reports[0]
    );

    // `n = 5` never comes: a fair behaviour round the ring violates it.
    let runs = everywhere(
        LOOP,
        "SPECIFICATION FairSpec\nINVARIANTS TypeOK\nPROPERTIES Never\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("Property Never at 0\n"),
        "{}",
        reports[0]
    );
}

/// Two initial states, and properties that say something of the start: what
/// they say is read of the initial states, and left to the graph only where
/// it fails of one.
const START: &str = r#"
---- MODULE Start ----
EXTENDS Naturals
VARIABLE n
Init == n = 0 \/ n = 1
Next == n' = (n + 1) % 4
Spec == Init /\ [][Next]_n
Step == [][n' = (n + 1) % 4]_n
Within == n \in 0..1 /\ Step
AtZero == n = 0 /\ Step
====
"#;

#[test]
fn what_a_property_says_of_the_start_is_read_of_every_initial_state() {
    // TLC: `Model checking completed. No error has been found.`, 4 distinct
    // states.
    let runs = everywhere(
        START,
        "SPECIFICATION Spec\nPROPERTIES Within\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(reports[0].contains("; states 4 "), "{}", reports[0]);

    // It holds of the first initial state and not of the second. TLC:
    // `Property … is violated by the initial state: n = 1`.
    let runs = everywhere(
        START,
        "SPECIFICATION Spec\nPROPERTIES AtZero\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(!reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(reports[0].contains("AtZero"), "{}", reports[0]);
    assert!(reports[0].contains("n = 1"), "{}", reports[0]);
    assert!(!reports[0].contains("n = 0"), "{}", reports[0]);
}

/// Actions whose steps are known from states that answered them alike: found
/// disabled, leaving a variable as it was and then reading it primed, with a
/// value between the action and its choices, choosing a successor's value,
/// and assigning one variable by another's.
const STEPS: &str = r#"
---- MODULE Steps ----
EXTENDS Naturals
CONSTANTS N
VARIABLES at, box, turn, n
vars == <<at, box, turn, n>>
P == {"p", "q"}
Init == at = [w \in P |-> 0] /\ box = {} /\ turn = "p" /\ n = 0
\* `at'` is read after it was left as it was: a read of `at`.
Mark(w) == /\ turn = w /\ UNCHANGED <<at, box>>
           /\ n' = IF at'[w] = N THEN 0 ELSE n
           /\ turn' = CHOOSE v \in P : v # w
\* A value between the action and its choice.
Move(w) == LET d == at[w] + 1 IN
           \/ d <= N /\ at' = [at EXCEPT ![w] = d] /\ UNCHANGED <<box, turn, n>>
           \/ d > N /\ w \notin box /\ box' = box \cup {w} /\ UNCHANGED <<at, turn, n>>
\* A choice of the successor's value, and a guard on what was chosen.
Count == /\ n < 3 /\ n' \in {n, n + 1, n + 2} /\ n' # n /\ n' <= 3
         /\ \E w \in P : at[w] > n /\ at' = [at EXCEPT ![w] = @ - 1]
         /\ UNCHANGED <<box, turn>>
\* An assignment made of another.
Reset == box = P /\ at' = [w \in P |-> n] /\ n' = at'["p"] /\ box' = {} /\ UNCHANGED turn
Next == (\E w \in P : Mark(w) \/ Move(w)) \/ Count \/ (n <= N /\ Reset)
Spec == Init /\ [][Next]_vars
TypeOK == at \in [P -> 0..N] /\ box \subseteq P /\ turn \in P /\ n \in 0..3
Far == ~(box = P /\ n = 3 /\ at["p"] = 0 /\ turn = "q")
Slow == [][n' <= n + 1 \/ at["q"] < N]_vars
====
"#;

#[test]
fn the_steps_of_an_action_known_by_what_it_read_are_those_it_takes() {
    // TLC: `1791 states generated, 420 distinct states found`, `The depth of
    // the complete state graph search is 19.`
    let runs = everywhere(
        STEPS,
        "CONSTANT N = 3\nSPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(
        reports[0].contains("; states 420 generated 1791 depth 19"),
        "{}",
        reports[0]
    );

    // TLC: `Invariant Far is violated.`, by a behaviour of 16 states; and
    // `Action property Slow is violated.`, by one of 5. The first is State 0.
    for (cfg, said_first, last) in [
        (
            "CONSTANT N = 3\nSPECIFICATION Spec\nINVARIANTS TypeOK Far\nCHECK_DEADLOCK FALSE\n",
            "Invariant Far\n",
            15,
        ),
        (
            "CONSTANT N = 3\nSPECIFICATION Spec\nPROPERTY Slow\nCHECK_DEADLOCK FALSE\n",
            "Safety Slow on a step true\n",
            4,
        ),
    ] {
        let runs = everywhere(STEPS, cfg);
        agree(&runs);
        let reports = said(&runs);
        assert!(reports[0].starts_with(said_first), "{}", reports[0]);
        let has = |n: usize| reports[0].contains(&format!("State {n}:\n"));
        assert!(has(last) && !has(last + 1), "{}", reports[0]);
    }
}

/// Actions under choices from sets that are no constants: of the state, of the
/// choices around them, and of both.
const CHOICES: &str = r#"
---- MODULE Choices ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES held, sent, turn, n
vars == <<held, sent, turn, n>>
P == {"p", "q", "r"}
Init == held = [w \in P |-> {}] /\ sent = {} /\ turn = "p" /\ n = 0
\* A choice from what a choice around it has.
Free(w) == {i \in 1..N : \A v \in P : v # w => i \notin held[v]}
Take(w, i) == /\ turn = w /\ i \notin held[w] /\ held' = [held EXCEPT ![w] = @ \cup {i}]
              /\ turn' = CHOOSE v \in P : v # w /\ (w = "p" => v = "q") /\ (w = "q" => v = "r")
              /\ UNCHANGED <<sent, n>>
\* A choice from the state, under none and under two.
Send(w, v, i) == /\ sent' = sent \cup {<<w, v, i>>} /\ held' = [held EXCEPT ![w] = @ \ {i}]
                 /\ UNCHANGED <<turn, n>>
Get(m) == /\ sent' = sent \ {m} /\ held' = [held EXCEPT ![m[2]] = @ \cup {m[3]}]
          /\ n' = (IF n = 2 THEN 0 ELSE n + 1) /\ UNCHANGED turn
Next == \/ \E w \in P : \E i \in Free(w) : Take(w, i)
        \/ \E w \in P : \E v \in {u \in P : u # w /\ held[u] = {}} :
             \E i \in {j \in held[w] : Cardinality(sent) + j <= N} : Send(w, v, i)
        \/ \E m \in {x \in sent : x[3] > n \/ n = 2} : Get(m)
Spec == Init /\ [][Next]_vars
TypeOK == /\ held \in [P -> SUBSET (1..N)] /\ turn \in P /\ n \in 0..2
          /\ sent \subseteq (P \X P \X (1..N))
Far == ~(n = 2 /\ held["r"] = {1} /\ sent = {})
Kept == [][Cardinality(sent') <= Cardinality(sent) \/ n < 2]_vars
====
"#;

#[test]
fn the_sets_choices_are_made_from_are_those_of_the_state_and_of_the_choices_around() {
    // TLC: `13107 states generated, 6290 distinct states found`, `The depth
    // of the complete state graph search is 28.`
    let cfg = |checks: &str| -> &'static str {
        format!("CONSTANT N = 2\nSPECIFICATION Spec\n{checks}\nCHECK_DEADLOCK FALSE\n").leak()
    };
    let runs = everywhere(CHOICES, cfg("INVARIANT TypeOK"));
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(
        reports[0].contains("; states 6290 generated 13107 depth 28"),
        "{}",
        reports[0]
    );
    // TLC: `Invariant Far is violated.` and `Action property Kept is
    // violated.`, each by a behaviour of 7 states.
    for (checks, said_first, last) in [
        ("INVARIANTS TypeOK Far", "Invariant Far\n", 6),
        ("PROPERTY Kept", "Safety Kept on a step true\n", 6),
    ] {
        let runs = everywhere(CHOICES, cfg(checks));
        agree(&runs);
        let reports = said(&runs);
        assert!(reports[0].starts_with(said_first), "{}", reports[0]);
        let has = |n: usize| reports[0].contains(&format!("State {n}:\n"));
        assert!(has(last) && !has(last + 1), "{}", reports[0]);
    }
}

/// Steps that are updates of what was there: of an entry of an entry, by a part
/// of another variable, through names and operators that call themselves. Each
/// is an action of its own, for no other to read what it should have.
const CHANGES: &str = r#"
---- MODULE Changes ----
EXTENDS Naturals, FiniteSets
VARIABLES r, p, q, x
vars == <<r, p, q, x>>
Two == {1, 2}
Part == [u |-> 0, v |-> [j \in Two |-> 0]]
Init == r = [a |-> Part, b |-> Part, e |-> [j \in {1} |-> 0]] /\ p = Part /\ q = Part /\ x = 0
RECURSIVE Sum(_, _)
Sum(z, i) == IF i = 0 THEN 0 ELSE z.v[i] + Sum(z, i - 1)
RECURSIVE Each(_, _)
Each(z, T) == IF T = {} THEN z
              ELSE LET i == CHOOSE i \in T : \A j \in T : i <= j
                   IN Each([z EXCEPT !.v[i] = 1 - @], T \ {i})
\* An entry of an entry, and what the update made read again.
Step(i) == /\ r' = (LET s == [r EXCEPT !.a.v[i] = 1 - @] IN IF s.a.v[i] = 0 THEN [s EXCEPT !.b.v[1] = 0] ELSE s)
           /\ x' = 0 /\ UNCHANGED <<p, q>>
\* One part put for another, which it may be equal to or the same as.
Copy == r' = [r EXCEPT !.b = r.a] /\ x' = 0 /\ UNCHANGED <<p, q>>
\* Another variable's value, with an entry replaced.
Take == q' = [p EXCEPT !.u = 1 - @] /\ x' = 0 /\ UNCHANGED <<r, p>>
\* An update by what is another's, compared whole.
Same == LET s == [p EXCEPT !.v = q.v] IN x' = (IF s = p THEN 1 ELSE 2) /\ UNCHANGED <<r, p, q>>
Give == p' = [p EXCEPT !.v = r.a.v] /\ p' # p /\ x' = 0 /\ UNCHANGED <<r, q>>
\* An update of what is no part of the state.
Fresh == LET s == [[u |-> 0, v |-> 0] EXCEPT !.v = p.v] IN x' = 1 + s.v[1] /\ UNCHANGED <<r, p, q>>
\* A part by a name, compared whole.
Whole == LET s == r.b IN s.u = 0 /\ x' = (IF s = r.a THEN 3 ELSE 2) /\ UNCHANGED <<r, p, q>>
\* An operator that calls itself, of two parts that may be the same one.
Both == x' = (Sum(r.a, 2) + 2 * Sum(r.b, 2)) % 4 /\ UNCHANGED <<r, p, q>>
\* The same over a set made for it.
Flip == q' = Each(q, {i \in Two : p.v[i] = 0}) /\ x' = q'.v[1] /\ UNCHANGED <<r, p>>
\* A function read for its domain alone.
Grow == LET f == r.e IN /\ Cardinality(DOMAIN f) + Cardinality(DOMAIN f \cap {2}) < 2
                        /\ x = 0 /\ r' = [r EXCEPT !.e = [j \in Two |-> 0]] /\ UNCHANGED <<p, q, x>>
Shrink == x = 3 /\ r' = [r EXCEPT !.e = [j \in {1} |-> 0]] /\ x' = 0 /\ UNCHANGED <<p, q>>
Next == (\E i \in Two : Step(i)) \/ Copy \/ Take \/ Same \/ Give \/ Fresh \/ Whole \/ Both
        \/ Flip \/ Grow \/ Shrink
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..3 /\ q.u \in {0, 1} /\ r.b.v[2] \in {0, 1}
Far == ~(x = 3 /\ q.u = 1 /\ q.v[2] = 1 /\ p.v[1] = 1 /\ 2 \in DOMAIN r.e)
Shown == [][q'.v = q.v \/ q'.u = 0 \/ r.a = r.b]_vars
====
"#;

#[test]
fn a_step_kept_as_what_it_changes_changes_that_of_every_state_it_is_taken_from() {
    // TLC: `22761 states generated, 2264 distinct states found`, `The depth
    // of the complete state graph search is 11.`
    let cfg = |checks: &str| -> &'static str {
        format!("SPECIFICATION Spec\n{checks}\nCHECK_DEADLOCK FALSE\n").leak()
    };
    let runs = everywhere(CHANGES, cfg("INVARIANT TypeOK"));
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(
        reports[0].contains("; states 2264 generated 22761 depth 11"),
        "{}",
        reports[0]
    );
    // TLC: `Invariant Far is violated.`, by a behaviour of 8 states, and
    // `Action property Shown is violated.`, by one of 4.
    for (checks, said_first, last) in [
        ("INVARIANTS TypeOK Far", "Invariant Far\n", 7),
        ("PROPERTY Shown", "Safety Shown on a step true\n", 3),
    ] {
        let runs = everywhere(CHANGES, cfg(checks));
        agree(&runs);
        let reports = said(&runs);
        assert!(reports[0].starts_with(said_first), "{}", reports[0]);
        let has = |n: usize| reports[0].contains(&format!("State {n}:\n"));
        assert!(has(last) && !has(last + 1), "{}", reports[0]);
    }
}

/// One module through three instances, whose definitions without parameters
/// are each read more than once: what one means is its instance's.
const PARTS: &str = r#"
---- MODULE Parts ----
EXTENDS Naturals
VARIABLES a, b
---- MODULE Part ----
EXTENDS Naturals
CONSTANTS Top
VARIABLE v
Room == v < Top
Twice == Room /\ (Room \/ v = Top)
Begin == v = 0 /\ Room
Move == \/ Twice /\ v' = v + 1
        \/ ~Room /\ v' = 0
Runs == Begin /\ [][Move]_v
====
Init == a = 0 /\ b = 0
A == INSTANCE Part WITH Top <- 2, v <- a
B == INSTANCE Part WITH Top <- 3, v <- b
D == INSTANCE Part WITH Top <- 3, v <- a
Next == \/ A!Move /\ UNCHANGED b
        \/ B!Move /\ UNCHANGED a
Spec == Init /\ [][Next]_<<a, b>>
Both == A!Runs /\ B!Runs
Swapped == A!Runs /\ D!Runs
====
"#;

#[test]
fn a_definition_read_twice_through_an_instance_is_that_instance_s() {
    // TLC: no error, 12 distinct states.
    let runs = everywhere(PARTS, "SPECIFICATION Spec\nPROPERTIES Both\n");
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(reports[0].contains("; states 12 "), "{}", reports[0]);

    // `a` turns at two, and `D` turns at three. TLC: `Action property … of
    // module Part is violated`, on the step from `a = 2` to `a = 0`.
    let runs = everywhere(PARTS, "SPECIFICATION Spec\nPROPERTIES Swapped\n");
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("Safety Swapped on a step true\n"),
        "{}",
        reports[0]
    );
}

#[test]
fn the_budget_ends_the_search_on_every_thread_count() {
    let mut reports = Vec::new();
    for &w in &THREADS {
        let (v, s) = budget(GRID, GRID_4, w, 20);
        let Verdict::Unknown(why) = &v else {
            panic!("{w} thread(s): {v:?}");
        };
        assert_eq!(
            why,
            "the state space exceeds the budget of 20 distinct states"
        );
        reports.push((s.states, s.generated, s.depth));
    }
    // The states are given their indices in the one-threaded search's
    // order before the budget is read, so where it ends the search is the
    // same on every thread count: at the budget's last state.
    for (w, r) in THREADS.iter().zip(&reports) {
        assert_eq!(r, &reports[0], "{w} thread(s)");
    }
    assert_eq!(reports[0], (20, 30, 4), "{reports:?}");
}

fn budget(src: &'static str, cfg: &'static str, workers: usize, max: usize) -> (Verdict, Stats) {
    let (v, s) = with(src, cfg, move |opts| {
        opts.workers = workers;
        opts.small_layer = 0;
        opts.max_states = max;
    });
    (v, s)
}

/// Check under `cfg` with `tune` reading the options.
fn with(
    src: &'static str,
    cfg: &'static str,
    tune: impl FnOnce(&mut Options) + Send + 'static,
) -> (Verdict, Stats) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(tuned(src, cfg, tune));
    });
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|e| panic!("the search did not return in {PATIENCE:?}: {e}"))
}

fn tuned(
    src: &'static str,
    cfg: &'static str,
    tune: impl FnOnce(&mut Options),
) -> (Verdict, Stats) {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = nixie_tla_syntax::safety_form_under(
        &spec,
        module,
        &nixie_tla_syntax::check_spec(&spec),
        name,
        &constant,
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
        &spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    let mut opts = Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        ..Options::default()
    };
    tune(&mut opts);
    let mut stats = Stats::default();
    let v = explicit::check(&prepared, &opts, &mut stats);
    (v, stats)
}

#[test]
fn the_reduction_runs_on_one_thread_whatever_the_thread_count() {
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\n";
    let (v, s) = with(CYCLE, cfg, |o| {
        o.workers = 4;
        o.reduce = true;
        o.audit = true;
    });
    let reduced = s.reduced;
    assert_eq!(
        report(&(v, s)),
        report(&with(CYCLE, cfg, |o| {
            o.workers = 1;
            o.reduce = true;
            o.audit = true;
        })),
        "four threads against one"
    );
    assert!(reduced > 0, "nothing was reduced");
}

#[test]
fn a_small_layer_is_the_calling_thread_s_own() {
    // With the default `small_layer` no layer of the grid reaches the
    // threads; the report is the one-threaded search's all the same.
    let reports: Vec<String> = THREADS
        .iter()
        .map(|&w| {
            let out = with(GRID, GRID_4, move |o| {
                o.workers = w;
            });
            assert_eq!(out.1.shared_layers, 0, "{w} thread(s): a layer was shared");
            report(&out)
        })
        .collect();
    for (w, r) in THREADS.iter().zip(&reports) {
        assert_eq!(r, &reports[0], "{w} thread(s) report otherwise");
    }
    assert!(
        reports[0].ends_with("; states 75 generated 171 depth 11 evaluations 80 kept 70 reduced 0"),
        "{}",
        reports[0]
    );
}

/// Four counters round a ring of five, each under its own fairness clause:
/// liveness decided on the full graph, with layers wide enough for the
/// threads to take. (Nothing is read on a state's stuttering step: a
/// clause's step is `<A>_v`, and a step that changes nothing is never one.)
const TORUS: &str = r#"
---- MODULE Torus ----
EXTENDS Naturals
VARIABLES a, b, c, d
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
A == a' = (a + 1) % 5 /\ UNCHANGED <<b, c, d>>
B == b' = (b + 1) % 5 /\ UNCHANGED <<a, c, d>>
C == c' = (c + 1) % 5 /\ UNCHANGED <<a, b, d>>
D == d' = (d + 1) % 5 /\ UNCHANGED <<a, b, c>>
Next == A \/ B \/ C \/ D
Spec == Init /\ [][Next]_<<a, b, c, d>>
FairSpec == Spec /\ WF_a(A) /\ WF_b(B) /\ WF_c(C) /\ WF_d(D)
TypeOK == a \in 0..4 /\ b \in 0..4 /\ c \in 0..4 /\ d \in 0..4
Visits == [](a = 0 ~> a = 2)
Never == [](a = 0 ~> a = 7)
====
"#;

/// The binary on the torus, under `NIXIE_TLA_DEBUG_FACTS`: the fairness
/// facts the threads read as they expanded the states are checked against
/// the pass's over the finished graph, and a difference is a refusal.
///
/// TLC: 2,501 states generated, 625 distinct states found, depth 17;
/// A quantifier over a product whose guard reads the outer binder alone;
/// a quantifier whose guard is false for every member with a conjunct past
/// it that would not evaluate; and an empty domain with one.
const HOIST: &str = r#"
---- MODULE Hoist ----
EXTENDS Naturals
VARIABLES x, pc
Init == \E v \in {0} : (x = v /\ pc = "a")
Work(t, n, f) == /\ pc = "a" /\ x < 6 /\ t <= x
                 /\ x' = x + t /\ pc' = IF f THEN "b" ELSE "a"
Risky(t) == 1 \div (t - t) = 0
Next == \/ (x < 3 /\ x' = x + 1 /\ pc' = pc)
        \/ \E t \in {1, 2}, n \in {10, 20}, f \in BOOLEAN : Work(t, n, f)
        \/ \E t \in {} : (1 \div 0 = 0 /\ x' = x + 100)
        \/ \E t \in {5, 6} : (x > 100 /\ Risky(t) /\ x' = x + 100 /\ pc' = "z")
        \/ (pc = "a" /\ x >= 6 /\ pc' = "b" /\ UNCHANGED x)
        \/ (pc = "b" /\ UNCHANGED <<x, pc>>)
vars == <<x, pc>>
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..20 /\ pc \in {"a", "b"}
====
"#;

/// TLC 2.19: 49 states generated, 14 distinct states found, depth 6, no
/// error.
///
/// The leading conjuncts of a quantifier's body that read none of the
/// quantifiers it sits under are the quantifier's own guards, decided once
/// rather than once per member (`Gen::hoist`). What is decided must be
/// what each member's walk would have read: a guard on the outer binder is
/// decided once per outer member; one false for every member ends the
/// quantifier before the conjunct past it is read; and an empty domain
/// decides nothing – a conjunct no member would read is not read either.
#[test]
fn a_quantifier_s_guards_are_decided_once_and_an_empty_domain_decides_nothing() {
    let runs = everywhere(HOIST, "SPECIFICATION Spec\nINVARIANT TypeOK\n");
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("NoError []; states 14 generated 49 depth 6"),
        "{}",
        reports[0]
    );
}

/// Nested quantifiers with a guard the outer one decides and a domain the
/// outer binder narrows, under a fairness clause and with a liveness
/// property: the threads read the fairness facts of every state they
/// expand, enumerating the clause's step with an eye on the edges, between
/// the `Next` walks.
const NESTED: &str = r#"
---- MODULE Nested ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Pick == \E i \in 0..2 : \E j \in 0..(2 - i) : /\ x < 3
                                               /\ x' = x + 1 /\ y' = 10 * i + j
Skip == x' = x /\ y' = y
Next == Pick \/ Skip
vars == <<x, y>>
Spec == Init /\ [][Next]_vars /\ WF_vars(Pick)
TypeOK == x \in 0..3 /\ y \in {0} \cup {10 * i + j : i \in 0..2, j \in 0..2}
Grows == [](x = 0 ~> <>(x = 3))
====
"#;

/// A state of the model is `x` in `0..3` with `y` one of `0` and the six
/// values `10 * i + j` the quantifiers choose: 19. `Pick` is enabled wherever
/// `x < 3` and fair, so `x` reaches 3 from every state `x = 0`, and `Grows`
/// holds. mitos's `CallerKeys` is this shape at scale – a liveness property
/// decided under a quantified fairness clause, 851,280 states – and lost
/// states on some runs at twenty threads (109,714 of them, "PROVED"), where
/// the one-threaded search and TLC find the same graph every time.
#[test]
fn nested_quantifiers_under_fairness_are_the_same_graph_on_every_thread_count() {
    let runs = everywhere(
        NESTED,
        "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY Grows\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("NoError [\"Grows\"]; states 19 generated"),
        "{}",
        reports[0]
    );
}

/// An operator's argument that is a term, read thrice in its body; a `LET`
/// in a value position reading the successor; and a chain of `@` through a
/// bound argument whose third clause reads what the first left and whose
/// second reads the argument itself.
const BOUND: &str = r#"
---- MODULE Bound ----
EXTENDS Integers
VARIABLES x, z, r
Init == x \in {0, 1} /\ z = 0 /\ r = [a |-> 0, b |-> 0]
Thrice(a) == a + a + a
Bumped(s, n) == [s EXCEPT !.a = @ + n, !.b = @ + s.a, !.a = @ * 2]
Next == /\ x' \in {0, 1}
         /\ z' = (LET w == x' * 10 IN Thrice(w + x))
         /\ r' = IF r.a = 0 THEN Bumped(Bumped(r, 1), 2) ELSE [a |-> 0, b |-> 0]
vars == <<x, z, r>>
Spec == Init /\ [][Next]_vars
TypeOK == x \in {0, 1} /\ z \in {0, 3, 30, 33} /\ r \in {[a |-> 0, b |-> 0], [a |-> 8, b |-> 2]}
====
"#;

/// TLC 2.19: 20 states generated, 9 distinct states found, depth 3, no
/// error.
///
/// An operator's argument that is a term is bound as a `LET` the body
/// forces on its first read, not spliced into the body at every read of
/// the parameter (`Lowerer::with_let_bindings`); `@` in a later update of
/// an `EXCEPT` reads the accumulator by name; and a `LET` evaluated as a
/// value is kept whatever it reads, its scope being one evaluation, in
/// which the successor is fixed. `z'`'s `LET` reads `x'`, which the step
/// assigns in a branch before it: kept stale across the branches, the
/// second branch's `z'` would be the first's, and the states would differ
/// from TLC's. `Bumped`'s third clause reads what the first left (`@ * 2`
/// of the `a` the first clause set) and its second the argument itself
/// (`s.a`): TLC's `r'` from `[a |-> 0, b |-> 0]` is `[a |-> 8, b |-> 2]`.
/// With `@` reading the base it would be `[a |-> 0, b |-> 0]`; bound, the
/// argument is the base and `@` the accumulator, and the two must not be
/// confused.
#[test]
fn a_bound_argument_and_a_kept_let_read_what_tlc_reads_on_every_thread_count() {
    let runs = everywhere(BOUND, "SPECIFICATION Spec\nINVARIANT TypeOK\n");
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("NoError []; states 9 generated 20 depth 3"),
        "{}",
        reports[0]
    );
}

/// A step passed as an operator's argument, as a kernel's own actions are:
/// `Wrap(A) == r < 2 /\ A /\ UNCHANGED r`, the step under a `LET` and under
/// a quantifier.
const WRAPPED: &str = r#"
---- MODULE Wrapped ----
EXTENDS Integers
VARIABLES x, y, r
Init == x = 0 /\ y = 0 /\ r = 0
Wrap(A) == r < 2 /\ A /\ UNCHANGED r
Step1 == LET d == 1 IN x < 2 /\ x' = x + d /\ y' = y
Step2 == \E d \in {1} : y < 2 /\ y' = y + d /\ x' = x
Next == \/ Wrap(Step1)
        \/ Wrap(Step2)
        \/ (r < 2 /\ r' = r + 1 /\ UNCHANGED <<x, y>>)
        \/ UNCHANGED <<x, y, r>>
vars == <<x, y, r>>
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..2 /\ y \in 0..2 /\ r \in 0..2
Caps == x <= 2 /\ y <= 2
====
"#;

/// TLC 2.19: 70 states generated, 27 distinct states found, depth 7, no
/// error.
///
/// An operator's argument that is a formula mentioning `'` is an action,
/// and is spliced into the body as before (`is_a_value`): the successor
/// enumeration walks an action's conjuncts by their shape to find what
/// assigns what, and `A` bound as a `LET` would be read as one guard before
/// the variables it assigns are assigned – the step refused as
/// `ENABLED` cannot read it. Bound, this cell's steps out of every state
/// but the stuttering one are refused.
#[test]
fn a_step_passed_as_an_argument_is_walked_not_bound() {
    let runs = everywhere(
        WRAPPED,
        "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT Caps\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(
        reports[0].starts_with("NoError []; states 27 generated 70 depth 7"),
        "{}",
        reports[0]
    );
}

/// `Visits` holds and `Never` is violated.
#[test]
fn the_fairness_facts_the_threads_read_are_the_pass_s_own() {
    use std::process::Command;
    let dir = std::env::temp_dir().join(format!("nixie-tla-threads-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    std::fs::write(dir.join("Torus.tla"), TORUS).expect("the specification is written");
    std::fs::write(
        dir.join("Visits.cfg"),
        "SPECIFICATION FairSpec\nINVARIANTS TypeOK\nPROPERTIES Visits\n",
    )
    .expect("a configuration is written");
    std::fs::write(
        dir.join("Never.cfg"),
        "SPECIFICATION FairSpec\nINVARIANTS TypeOK\nPROPERTIES Never\n",
    )
    .expect("a configuration is written");
    for (cfg, outcome) in [
        (
            "Visits",
            "The outcome is: NoError (all 625 reachable state(s) explored; PROVED: `Visits`)",
        ),
        ("Never", "  `Never` is violated by a fair lasso"),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
            .args(["check", "--engine=explicit", "--workers=4", "Torus.tla"])
            .arg(format!("--config={cfg}.cfg"))
            .current_dir(&dir)
            .env("NIXIE_TLA_DEBUG_FACTS", "1")
            .output()
            .expect("the binary runs");
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(
            said.contains("625 distinct state(s) found, 2501 generated, depth 17"),
            "{said}"
        );
        assert!(
            said.contains("on 4 thread(s): 9 layer(s) of 17 shared"),
            "{said}"
        );
        assert!(said.contains(outcome), "{said}");
        assert!(!said.contains("differ"), "{said}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A counter under two fairness clauses: one step with two successors
/// from a state, each changing both variables of its subscript; one with
/// five, of which `Next` makes one an edge.
const FAIR: &str = r#"
---- MODULE Fair ----
EXTENDS Naturals
VARIABLES x, pc
Init == x = 0 /\ pc = "go"
Tick == pc = "go" /\ x' \in {x + 1, x + 2} /\ pc' = IF x' > 3 THEN "stop" ELSE "go"
Wide == pc = "go" /\ x < 60 /\ x' \in {x + 10, x + 20, x + 30, x + 40, x + 50} /\ pc' = pc
Next == \/ Tick
        \/ (pc = "go" /\ x < 60 /\ x' = x + 50 /\ pc' = pc)
        \/ (pc = "stop" /\ UNCHANGED <<x, pc>>)
vars == <<x, pc>>
Fair == WF_vars(Tick) /\ WF_vars(Wide)
Spec == Init /\ [][Next]_vars /\ Fair
NoFair == Init /\ [][Next]_vars
Kept == [][x <= 161]_vars
Stops == pc = "go" ~> pc = "stop"
Bounded == [][x' <= 4]_vars
====
"#;

/// TLC 2.19: 45 states generated, 24 distinct states found, depth 6;
/// `Kept` and `Stops` hold. `Bounded` is violated on the step from
/// `(0, "go")` to `(50, "go")`, where its sibling steps, to 1 and to 2,
/// keep it: an action property, which TLC reports on the edge itself –
/// `(0, "go")`, `(50, "go")`, the third edge out of its source – whatever
/// fairness the specification states (4 states generated, 4 distinct
/// states found, depth 1), as it does without fairness. Decided with the
/// rest of the property on the graph, it was a fair lasso `(0, "go")`,
/// `(50, "go")`, `(51, "stop")` – and never decided on a graph without end.
///
/// The fairness facts the search reads are the pass's own: each step is
/// enumerated once per instance and its edges compared to the rows, an
/// edge past the enumeration read by evaluating the step (`Wide` has more
/// successors than its state has edges, and one of them is an edge);
/// `NIXIE_TLA_DEBUG_FACTS` refuses the check where the two differ. And a
/// step property is read on each edge by the two states' values of what it
/// reads, never by the state the step leaves alone: the edge to 50
/// violates `Bounded` where the edges from the same state to 1 and 2 keep
/// it.
#[test]
fn the_facts_of_a_step_with_more_successors_than_edges_are_the_pass_s_own() {
    use std::process::Command;
    let dir = std::env::temp_dir().join(format!("nixie-tla-fair-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    std::fs::write(dir.join("Fair.tla"), FAIR).expect("the specification is written");
    std::fs::write(
        dir.join("Fair.cfg"),
        "SPECIFICATION Spec\nPROPERTIES Kept Stops\n",
    )
    .expect("a configuration is written");
    std::fs::write(
        dir.join("Bounded.cfg"),
        "SPECIFICATION Spec\nPROPERTIES Bounded\n",
    )
    .expect("a configuration is written");
    std::fs::write(
        dir.join("Direct.cfg"),
        "SPECIFICATION NoFair\nPROPERTIES Bounded\n",
    )
    .expect("a configuration is written");
    for workers in ["1", "8"] {
        let check = |cfg: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
                .args(["check", "--engine=explicit", "Fair.tla"])
                .arg(format!("--workers={workers}"))
                .arg(format!("--config={cfg}"))
                .current_dir(&dir)
                .env("NIXIE_TLA_DEBUG_FACTS", "1")
                .output()
                .expect("the binary runs");
            let mut said = String::from_utf8_lossy(&out.stdout).into_owned();
            said.push_str(&String::from_utf8_lossy(&out.stderr));
            said
        };
        let said = check("Fair.cfg");
        assert!(
            said.contains("24 distinct state(s) found, 45 generated, depth 6"),
            "{workers} thread(s): {said}"
        );
        assert!(
            said.contains("PROVED: `Kept`, `Stops`"),
            "{workers} thread(s): {said}"
        );
        assert!(!said.contains("differ"), "{workers} thread(s): {said}");

        // An implied action, on the edge, under the fairness as without it.
        let said = check("Bounded.cfg");
        assert!(
            said.contains("`Bounded` is violated on a step"),
            "{workers} thread(s): {said}"
        );
        assert!(
            said.contains("4 distinct state(s) found, 4 generated, depth 1"),
            "{workers} thread(s): {said}"
        );
        let xs: Vec<&str> = said
            .lines()
            .filter_map(|l| l.trim().strip_prefix("/\\ x = "))
            .collect();
        assert_eq!(xs, ["0", "50"], "{workers} thread(s): {said}");
        assert!(!said.contains("differ"), "{workers} thread(s): {said}");

        let said = check("Direct.cfg");
        assert!(
            said.contains("4 distinct state(s) found, 4 generated, depth 1"),
            "{workers} thread(s): {said}"
        );
        let xs: Vec<&str> = said
            .lines()
            .filter_map(|l| l.trim().strip_prefix("/\\ x = "))
            .collect();
        assert_eq!(xs, ["0", "50"], "{workers} thread(s): {said}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Fairness behind a constant, written as a disjunction: `~Flaky \/ WF`,
/// `~On("b") \/ SF` – `Flaky => …` – the condition decided from the
/// constants, as `Fair => WF_v(A)` is.
const GUARDED_FAIRNESS: &str = r#"
---- MODULE Guard ----
EXTENDS Naturals
CONSTANTS Flaky, Parts
VARIABLE x
Init == x = 0
Step == x < 3 /\ x' = x + 1
Next == Step \/ (x >= 3 /\ x' = 0)
On(part) == part \in Parts
Spec == Init /\ [][Next]_x /\ (~Flaky \/ WF_x(Step)) /\ (~On("b") \/ SF_x(Step))
TypeOK == x \in 0..3
Reaches == [](x = 0 ~> x = 3)
====
"#;

/// The guarded fairness, on every thread count, as TLC 2.19 decided it:
/// the property holds wherever either clause applies (TLC: 5 states
/// generated, 4 distinct states found, no error) and is violated by
/// stuttering where neither does (TLC: temporal properties violated).
#[test]
fn fairness_behind_a_constant_is_decided_from_the_constants_on_every_thread_count() {
    for (constants, holds) in [
        ("Flaky = FALSE\nParts = {\"b\"}\n", true),
        ("Flaky = TRUE\nParts = {}\n", true),
        ("Flaky = TRUE\nParts = {\"b\"}\n", true),
        ("Flaky = FALSE\nParts = {}\n", false),
    ] {
        let cfg: &'static str = Box::leak(
            format!("CONSTANTS\n    {constants}SPECIFICATION Spec\nINVARIANTS TypeOK\nPROPERTIES Reaches\n")
                .into_boxed_str(),
        );
        let reports: Vec<String> = THREADS
            .iter()
            .map(|&w| report(&run(GUARDED_FAIRNESS, cfg, w)))
            .collect();
        for (w, r) in THREADS.iter().zip(&reports) {
            assert_eq!(r, &reports[0], "{w} thread(s), {constants:?}");
        }
        let first = &reports[0];
        assert!(first.contains("; states 4 generated 5 depth 4"), "{first}");
        if holds {
            assert!(first.starts_with("NoError [\"Reaches\"]"), "{first}");
        } else {
            assert!(first.starts_with("Property Reaches"), "{first}");
        }
    }
}

/// A 226 by 226 grid of positions, each coordinate walked one way at a
/// time: 51,076 states in 450 layers of up to 226, long enough that the
/// search asks the solver's 1-induction at its gate (`INDUCT_GATE`,
/// 50,000 states).
const GRID_LONG: &str = r#"
---- MODULE GridLong ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ (x < 225 /\ x' = x + 1 /\ y' = y)
        \/ (y < 225 /\ y' = y + 1 /\ x' = x)
        \/ (x' = x /\ y' = y)
Spec == Init /\ [][Next]_<<x, y>>
Bound == x <= 225 /\ y <= 225
NonNeg == x >= 0 /\ y >= 0
====
"#;

/// `--induct` on every thread count: the gate is read before a layer is
/// expanded, as before a state was; what the solver proved leaves from that
/// layer on, as from that state on; and the counters are the same as on one
/// thread. The solver is stood in for, as `induct.rs` stands it in.
#[test]
fn the_solver_s_gate_fires_between_layers_with_the_same_count_on_every_thread_count() {
    let cfg = "SPECIFICATION Spec\nINVARIANT Bound\nINVARIANT NonNeg\n";
    let mut first: Option<(usize, usize, usize)> = None;
    for &w in &[1, 2, 4, 8] {
        let (v, st, asked) = tuned_induct(GRID_LONG, cfg, move |o| {
            o.workers = w;
            o.small_layer = 0;
        });
        assert!(matches!(v, Verdict::NoError { .. }), "{w}: {v:?}");
        assert_eq!(asked, 1, "{w} thread(s)");
        let at = nixie_tla_check::explicit::INDUCT_GATE;
        assert_eq!(st.states, 51_076, "{w} thread(s)");
        // The gate is read at the first layer that has the 50,000 states;
        // `Bound` is evaluated on the states before it alone.
        let fired = st.induction_at.unwrap_or(0);
        assert!(fired >= at, "{w} thread(s): {st:?}");
        let got = (fired, st.states, st.invariant_evaluations);
        assert_eq!(got.2, 2 * fired + (51_076 - fired), "{w} thread(s): {st:?}");
        if let Some(f) = first {
            assert_eq!(f, got, "{w} thread(s)");
        } else {
            first = Some(got);
        }
        assert_eq!(
            st.shared_layers > 0,
            w > 1,
            "{w} thread(s): {}",
            st.shared_layers
        );
    }
}

/// Check under `cfg` with `tune` on the options and the solver's gate in
/// force: the verdict, the counters, and how many times the gate asked.
/// A check that does not return in [`PATIENCE`] fails the test.
fn tuned_induct(
    src: &'static str,
    cfg: &'static str,
    tune: impl FnOnce(&mut Options) + Send + 'static,
) -> (Verdict, Stats, usize) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(inducted(src, cfg, tune));
    });
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|e| panic!("the search did not return in {PATIENCE:?}: {e}"))
}

type Asked = (Verdict, Stats, usize);

fn inducted(src: &'static str, cfg: &'static str, tune: impl FnOnce(&mut Options)) -> Asked {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
    let module = spec.root_module().expect("a root module");
    let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = nixie_tla_syntax::safety_form_under(
        &spec,
        module,
        &nixie_tla_syntax::check_spec(&spec),
        name,
        &constant,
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
        &spec,
        module,
        &roles,
        &config.invariants,
        &config.properties,
        &form.fairness,
        &config,
    )
    .unwrap_or_else(|e| panic!("prepares: {e}"));
    let mut opts = Options {
        check_deadlock: config.check_deadlock.unwrap_or(true),
        ..Options::default()
    };
    tune(&mut opts);
    let mut stats = Stats::default();
    let mut asked = 0;
    let v = explicit::check_inductively(&prepared, &opts, &mut stats, &mut |_| {
        asked += 1;
        vec![nixie_tla_check::explicit::Proved {
            name: "Bound".to_string(),
            with: Vec::new(),
        }]
    });
    (v, stats, asked)
}

/// An action per way of being taken: often, never, by an argument that reads
/// the state, by a disjunct written bare, and behind a constant that is off.
const COVER: &str = r#"
---- MODULE Cover ----
EXTENDS Naturals
CONSTANT On
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..1 /\ y = 0
Up(d) == x < 6 /\ x' = x + d /\ y' = y
Never(d) == x > 100 /\ x' = x - d /\ y' = y
Off == On /\ x' = 0 /\ y' = 0
Whole(z) == (z = 3 /\ y' = 1 /\ x' = x) \/ (z = 4 /\ y' = 2 /\ x' = x)
Mixed == \/ (y = 1 /\ y' = 0 /\ x' = 0)
         \/ (y = 7 /\ y' = 0 /\ x' = 0)
Dep == \E n \in 0..x : n = 2 /\ y' = 3 /\ x' = x
Next == \/ \E d \in 1..2 : Up(d) \/ Never(d)
        \/ Off
        \/ Whole(x)
        \/ Mixed
        \/ Dep
        \/ (x = 50 /\ UNCHANGED vars)
        \/ (y = 3 /\ UNCHANGED vars)
Con == x # 6
Spec == Init /\ [][Next]_vars
OK == TRUE
====
"#;

/// The coverage of the actions, against TLC 2.19's `-coverage 1` on one
/// worker, whose numbers these are: the states an action was first to reach
/// and the successors it generated, those outside the constraint among them;
/// two disjuncts of one definition apart; and an action never taken listed
/// with nothing, whether a guard keeps it from it or a constant the folding
/// removes it by. The same on every thread count.
#[test]
fn the_coverage_of_the_actions_is_tlc_s_on_every_thread_count() {
    for w in THREADS {
        let (_, s) = run(
            COVER,
            "CONSTANT On = FALSE\nSPECIFICATION Spec\nCONSTRAINT Con\nINVARIANT OK\n\
             CHECK_DEADLOCK FALSE\n",
            w,
        );
        let mut got: Vec<String> = actions(&s).trim().lines().map(str::to_string).collect();
        got.sort();
        assert_eq!(
            got,
            [
                "<Dep> 5:17",
                "<Mixed 12:14> 0:4",
                "<Mixed 13:14> 0:0",
                "<Never> 0:0",
                "<Next 20:13> 0:0",
                "<Next 21:13> 0:5",
                "<Off> 0:0",
                "<Up> 10:30",
                "<Whole> 2:7",
            ],
            "{w} thread(s)"
        );
    }
}

/// A journal and the state it folds to: an operator that goes through the
/// journal from its head in every state, over records it goes through the
/// same way.
const JOURNAL: &str = r#"
---- MODULE Journal ----
EXTENDS Naturals, Sequences
CONSTANTS N
VARIABLES now, log, up
vars == <<now, log, up>>
Zero == [sum |-> 0, last |-> 0, open |-> {}]
Does(s, r) == CASE r.kind = "add" -> [s EXCEPT !.sum = (@ + r.n) % 3, !.last = r.n]
                [] r.kind = "open" -> [s EXCEPT !.open = @ \cup {r.n}]
                [] r.kind = "shut" -> [s EXCEPT !.open = @ \ {r.n}]
RECURSIVE Do(_, _)
Do(s, rs) == IF rs = <<>> THEN s ELSE Do(Does(s, Head(rs)), Tail(rs))
RECURSIVE Fold(_, _)
Fold(s, j) == IF j = <<>> THEN s ELSE Fold(Do(s, Head(j)), Tail(j))
Rec(kind, n) == [kind |-> kind, n |-> n]
Init == now = Zero /\ log = <<>> /\ up = TRUE
Writes(rs) == now' = Do(now, rs) /\ log' = Append(log, rs)
Add(n) == up /\ Len(log) < N /\ Writes(<<Rec("add", n)>>) /\ UNCHANGED up
Open(n) == up /\ Len(log) < N /\ n \notin now.open /\ Writes(<<Rec("open", n), Rec("add", n)>>) /\ UNCHANGED up
Shut(n) == up /\ Len(log) < N /\ n \in now.open /\ Writes(<<Rec("shut", n)>>) /\ UNCHANGED up
Crash == up /\ up' = FALSE /\ now' = Zero /\ UNCHANGED log
Start == ~up /\ up' = TRUE /\ now' = Fold(Zero, log) /\ UNCHANGED log
Next == Crash \/ Start \/ \E n \in 1..2 : Add(n) \/ Open(n) \/ Shut(n)
Spec == Init /\ [][Next]_vars
FoldsBack == up => Fold(Zero, log) = now
Full == ~(up /\ Len(log) = N /\ now.sum = 1 /\ now.open = {1, 2} /\ Fold(Zero, log).last = 2)
Regained == [][up' /\ ~up => now' = Fold(Zero, log')]_vars
====
"#;

#[test]
fn a_journal_folded_in_every_state_folds_to_what_tlc_folds_it_to() {
    // TLC: `16383 states generated, 10922 distinct states found`, `The depth
    // of the complete state graph search is 8.`
    let runs = everywhere(
        JOURNAL,
        "CONSTANTS N = 6\nSPECIFICATION Spec\nINVARIANTS FoldsBack\nPROPERTY Regained\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("NoError"), "{}", reports[0]);
    assert!(
        reports[0].contains("; states 10922 generated 16383 depth 8"),
        "{}",
        reports[0]
    );
    // TLC: `Invariant Full is violated.`, by a behaviour of 7 states.
    let runs = everywhere(
        JOURNAL,
        "CONSTANTS N = 6\nSPECIFICATION Spec\nINVARIANTS FoldsBack Full\n",
    );
    agree(&runs);
    let reports = said(&runs);
    assert!(reports[0].starts_with("Invariant Full\n"), "{}", reports[0]);
    assert!(reports[0].contains("\nState 6:\n"), "{}", reports[0]);
    assert!(!reports[0].contains("\nState 7:\n"), "{}", reports[0]);
}
