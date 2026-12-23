//! The states on the disk (`--disk=DIR`) and the memory limit
//! (`--max-memory=SIZE`): a search that moves its earliest states to the
//! disk finds, counts and prints what it finds in memory, on every number
//! of threads; a limit reached is `Unknown` with the count and the reason,
//! never a verdict; the disk's files go with the run.
//!
//! The cells are those of `threads.rs` and a line of states with a step back
//! to the one before at every depth – every layer's successors are on the
//! disk by the next layer, so every merge asks it – and the disk is driven
//! by `--disk-after-states=0` (`Options::disk_after_states`), so that every
//! layer's states move as soon as the next layer's frontier is known: a
//! repeatable run, whatever the machine's memory.

use nixie_tla_check::bmc::SpecRoles;
use nixie_tla_check::explicit::{self, Options, Stats, Verdict};
use nixie_tla_syntax::{BehaviorSpec, LoadedSpec};
use std::path::PathBuf;

/// A grid of `N + 1` by `N + 1` positions and three levels, each walked one
/// way at a time, with a corner no step leaves: a deadlock, and a wide
/// frontier at every depth (`threads.rs`).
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
====
"#;

/// A line of `K + 1` states: a step on, a step back, and a reset at the
/// end. One or two states a layer, `K` layers deep, and every step back is
/// to a state the disk holds by then.
const LINE: &str = r#"
---- MODULE Line ----
EXTENDS Integers
CONSTANTS K
VARIABLE x
Init == x = 0
Next == \/ x < K /\ x' = x + 1
        \/ x > 0 /\ x' = x - 1
        \/ x = K /\ x' = 0
Spec == Init /\ [][Next]_x
Far == x < K
Holds == x <= K
NoReset == ~(x = K /\ x' = 0)
NeverResets == [][~(x = K /\ x' = 0)]_x
Bounded == x /= 150
====
"#;

/// One state reached from many parents of one layer (`threads.rs`): the
/// initial states move to the disk, and the violation's trace reads its
/// parent back.
const FANIN: &str = r#"
---- MODULE Fanin ----
EXTENDS Integers
CONSTANTS N
VARIABLE x
Init == x \in 0..N
Next == x' = 10000 + (x % 5)
Spec == Init /\ [][Next]_x
Low == x # 10000
====
"#;

/// Two states of two, and a liveness property: decided on the full graph.
const RING: &str = r#"
---- MODULE Ring ----
VARIABLE n
Init == n \in {2, 4}
Next == n' = n - 2
Spec == Init /\ [][Next]_n
Goes == n = 0 ~> n = 2
TypeOK == n \in 0..4
====
"#;

/// How long a check may take before the test calls it hung.
const PATIENCE: std::time::Duration = std::time::Duration::from_secs(120);

/// The thread counts every cell is run on, the one-threaded search first.
const THREADS: [usize; 4] = [1, 2, 3, 8];

/// Check `src` under `cfg` on `workers` threads, with `opts` to say what
/// the options add. A check that does not return in [`PATIENCE`] fails the
/// test instead of hanging the binary.
fn check(
    src: &'static str,
    cfg: &'static str,
    workers: usize,
    opts: impl FnOnce(&mut Options) + Send + 'static,
) -> (Verdict, Stats) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(src).expect("parses"));
        let module = spec.root_module().expect("a root module");
        let config = nixie_tla_syntax::parse_config(cfg).expect("config parses");
        let roles = roles_of(&spec, module, &config);
        let prepared = explicit::Spec::prepare(
            &spec,
            module,
            &roles,
            &config.invariants,
            &config.properties,
            &[],
            &config,
        )
        .unwrap_or_else(|e| panic!("prepares: {e}"));
        let mut options = Options {
            check_deadlock: config.check_deadlock.unwrap_or(true),
            workers,
            small_layer: 0,
            ..Options::default()
        };
        opts(&mut options);
        let mut stats = Stats::default();
        let verdict = explicit::check(&prepared, &options, &mut stats);
        let _ = tx.send((verdict, stats));
    });
    rx.recv_timeout(PATIENCE)
        .unwrap_or_else(|e| panic!("the search on {workers} thread(s) did not return: {e}"))
}

/// The roles of a configuration that names a `SPECIFICATION`.
fn roles_of<'a>(
    spec: &'a LoadedSpec,
    module: &'a nixie_tla_syntax::Module,
    config: &'a nixie_tla_syntax::TlcConfig,
) -> SpecRoles<'a> {
    let BehaviorSpec::Temporal(name) = &config.behavior else {
        panic!("the configuration names a SPECIFICATION");
    };
    let constant = |n: &str| match config.assignments.get(n) {
        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
        _ => None,
    };
    let form = nixie_tla_syntax::safety_form_under(
        spec,
        module,
        &nixie_tla_syntax::check_spec(spec),
        name,
        &constant,
    )
    .expect("decomposes");
    SpecRoles {
        init: form.init.clone(),
        next: form.next.clone(),
        inv: &[],
        constraints: &[],
        subscript: None,
    }
}

/// What a run says, without its timing: the verdict with the trace it
/// prints, and the counters.
fn report(v: &Verdict, s: &Stats) -> String {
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
        "{verdict}; states {} generated {} depth {} evaluations {} kept {}",
        s.states, s.generated, s.depth, s.invariant_evaluations, s.invariant_memo_hits
    )
}

/// A directory of the test's own under the system's temporary one.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("nixie-tla-disk-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    dir
}

/// What a directory holds.
fn entries(dir: &std::path::Path) -> usize {
    std::fs::read_dir(dir).map(|d| d.count()).unwrap_or(0)
}

/// The cell on every thread count, each run given its options by `opts`:
/// what it says, and what it counted.
fn everywhere(
    src: &'static str,
    cfg: &'static str,
    opts: impl Fn() -> Box<dyn FnOnce(&mut Options) + Send>,
) -> Vec<(String, Stats)> {
    THREADS
        .iter()
        .map(|&w| {
            let (v, s) = check(src, cfg, w, opts());
            (report(&v, &s), s)
        })
        .collect()
}

/// Every thread count says what one thread says, and moved what it moved.
fn agree(runs: &[(String, Stats)]) {
    for (w, (r, s)) in THREADS.iter().zip(runs) {
        assert_eq!(r, &runs[0].0, "{w} thread(s) report otherwise");
        assert_eq!(
            s.spilled, runs[0].1.spilled,
            "{w} thread(s) moved another number of states"
        );
    }
}

const LINE_300: &str = "CONSTANTS K = 300\nSPECIFICATION Spec\nINVARIANT Far\n";
const LINE_300_HOLDS: &str = "CONSTANTS K = 300\nSPECIFICATION Spec\nINVARIANT Holds\n";

/// What a run says without the invariants' counts: the verdict with its
/// trace, and the search's size. The counts are the search's own to read
/// through its memo, and a memo that forgot what moved to the disk
/// evaluates again what memory kept.
fn said(report: &str) -> &str {
    report.split("; states").next().unwrap_or(report)
}

/// The cells: a deadlock, a violated invariant at depth ten and at depth
/// three hundred on a line whose every step back is to the disk, a violated
/// action invariant, a property whose safety conjunct fails on a step, a
/// violation in one state reached from every parent of a layer, and a
/// constraint that bounds the line. Each with the states moved to the disk
/// at every layer (`--disk-after-states=0`), with a few kept besides the
/// frontier, and with a count no run reaches: one report.
#[test]
fn what_the_disk_holds_is_what_memory_held() {
    let cells: [(&'static str, &'static str, &str, usize); 8] = [
        (
            GRID,
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n",
            "Deadlock",
            20,
        ),
        (
            GRID,
            "CONSTANTS N = 5\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept Corner\n",
            "Invariant Corner",
            20,
        ),
        (LINE, LINE_300, "Invariant Far", 200),
        (
            LINE,
            "CONSTANTS K = 300\nSPECIFICATION Spec\nINVARIANT Holds\nINVARIANTS NoReset\n",
            "ActionInvariant NoReset",
            200,
        ),
        (
            LINE,
            "CONSTANTS K = 300\nSPECIFICATION Spec\nPROPERTIES NeverResets\n",
            "Safety NeverResets on a step true",
            200,
        ),
        // Found in the first layer's work: nothing has moved by then.
        (
            FANIN,
            "CONSTANTS N = 200\nSPECIFICATION Spec\nINVARIANTS Low\n",
            "Invariant Low",
            0,
        ),
        (LINE, LINE_300_HOLDS, "NoError", 200),
        (
            LINE,
            "CONSTANTS K = 300\nSPECIFICATION Spec\nINVARIANT Holds\nCONSTRAINT Bounded\n",
            "NoError",
            100,
        ),
    ];
    for (src, cfg, verdict, least_moved) in cells {
        let in_memory = everywhere(src, cfg, || Box::new(|_| {}));
        agree(&in_memory);
        let text = &in_memory[0].0;
        assert!(text.starts_with(verdict), "{verdict}: {text}");
        assert_eq!(in_memory[0].1.spilled, 0, "nothing moves without a disk");
        for after in [0, 3, 1_000_000] {
            let dir = scratch("holds");
            let on_disk = everywhere(src, cfg, || {
                let dir = dir.clone();
                Box::new(move |o: &mut Options| {
                    o.disk = Some(dir);
                    o.disk_after_states = Some(after);
                })
            });
            agree(&on_disk);
            assert_eq!(
                said(&on_disk[0].0),
                said(in_memory[0].0.as_str()),
                "after {after}"
            );
            let moved = on_disk[0].1.spilled;
            if after == 1_000_000 {
                assert_eq!(moved, 0, "a million states kept: nothing moves");
            } else {
                let floor = if after == 0 {
                    least_moved
                } else {
                    least_moved.min(1)
                };
                assert!(
                    moved >= floor,
                    "{verdict}, after {after}: {moved} states moved to the disk"
                );
            }
            // The run's directory is gone with the run.
            assert_eq!(entries(&dir), 0, "{verdict}, after {after}");
            let _ = std::fs::remove_dir_all(&dir);
        }
    }
}

/// A trace is read back from the disk as it was in memory: the violation
/// three hundred states deep prints every state of its path, and the one
/// reached from every parent of a layer prints the parent the disk holds.
#[test]
fn a_trace_is_read_back_from_the_disk() {
    let dir = scratch("trace");
    let (v, s) = check(LINE, LINE_300, 3, {
        let dir = dir.clone();
        move |o| {
            o.disk = Some(dir);
            o.disk_after_states = Some(0);
        }
    });
    let Verdict::Invariant { name, trace } = &v else {
        panic!("{v:?}");
    };
    assert_eq!(name, "Far");
    assert_eq!(trace.states.len(), 301);
    for (k, state) in trace.states.iter().enumerate() {
        let x = state
            .iter()
            .find_map(|(n, v)| (n.as_str() == "x").then_some(v))
            .expect("`x`");
        assert_eq!(x.to_string(), k.to_string(), "state {k} of the path");
    }
    assert!(s.spilled >= 200, "{}", s.spilled);
    assert_eq!(entries(&dir), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The files go with the run however it ends: a proof, a violation, and a
/// limit reached before the first state.
#[test]
fn the_disk_s_files_go_with_the_run() {
    for cfg in [LINE_300_HOLDS, LINE_300] {
        let dir = scratch("files");
        let (v, s) = check(LINE, cfg, 3, {
            let dir = dir.clone();
            move |o| {
                o.disk = Some(dir);
                o.disk_after_states = Some(0);
            }
        });
        assert!(s.spilled > 0, "{v:?}");
        assert!(s.disk_bytes > 0, "{v:?}");
        assert_eq!(entries(&dir), 0, "{v:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }
    let dir = scratch("files");
    let (v, s) = check(GRID, "CONSTANTS N = 4\nSPECIFICATION Spec\n", 1, {
        let dir = dir.clone();
        move |o| {
            o.disk = Some(dir);
            o.max_memory = Some(1);
        }
    });
    assert!(
        matches!(&v, Verdict::Unknown(why) if why.starts_with("the memory limit of 1 B")),
        "{v:?}"
    );
    assert_eq!(s.states, 0);
    assert_eq!(entries(&dir), 0, "{v:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A limit this side of the process is reached before the first state, on
/// every number of threads, with no state searched and the reason said; a
/// limit nothing reaches is not felt, and the peak is read.
#[test]
fn a_memory_limit_is_unknown_with_its_count_and_reason() {
    let cfg = "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n";
    let in_memory = everywhere(GRID, cfg, || Box::new(|_| {}));
    assert!(in_memory[0].1.peak_bytes.is_none());
    for w in THREADS {
        let (v, s) = check(GRID, cfg, w, |o| o.max_memory = Some(1));
        assert!(
            matches!(&v, Verdict::Unknown(why) if why.starts_with("the memory limit of 1 B is reached")),
            "{w} thread(s): {v:?}"
        );
        assert_eq!(s.states, 0, "{w} thread(s)");
        assert!(s.peak_bytes.is_some_and(|p| p > 1), "{w} thread(s)");
    }
    let runs = everywhere(GRID, cfg, || Box::new(|o| o.max_memory = Some(u64::MAX)));
    agree(&runs);
    assert_eq!(runs[0].0, in_memory[0].0);
    assert!(runs[0].1.peak_bytes.is_some());
}

/// A directory the run cannot make is `Unknown` by name, before the first
/// state.
#[test]
fn a_disk_that_cannot_be_used_is_unknown_by_name() {
    let scratch = scratch("not-a-dir");
    let file = scratch.join("file");
    std::fs::write(&file, b"").expect("writes");
    let (v, s) = check(GRID, "CONSTANTS N = 4\nSPECIFICATION Spec\n", 2, move |o| {
        o.disk = Some(file);
        o.disk_after_states = Some(0);
    });
    assert!(
        matches!(&v, Verdict::Unknown(why) if why.starts_with("the disk cannot be used") && why.contains("file")),
        "{v:?}"
    );
    assert_eq!(s.states, 0);
    let _ = std::fs::remove_dir_all(&scratch);
}

/// The disk is for the search that finds the states whole: a property
/// decided on the full graph, the reduction and the dump each refuse it by
/// name, before the first state.
#[test]
fn the_disk_is_refused_where_the_whole_graph_is_read() {
    // A liveness property: the graph, decided with every state at random.
    let (v, s) = check(
        RING,
        "SPECIFICATION Spec\nINVARIANTS TypeOK\nPROPERTIES Goes\n",
        1,
        |o| {
            o.disk = Some(scratch("graph"));
            o.disk_after_states = Some(0);
        },
    );
    assert!(
        matches!(&v, Verdict::Unknown(why) if why.contains("--disk=") && why.contains("full state graph")),
        "{v:?}"
    );
    assert_eq!(s.states, 0);
    // The reduction replays the search from its first state.
    let (v, _) = check(
        GRID,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n",
        1,
        |o| {
            o.disk = Some(scratch("reduce"));
            o.disk_after_states = Some(0);
            o.reduce = true;
        },
    );
    assert!(
        matches!(&v, Verdict::Unknown(why) if why.contains("reduction replays")),
        "{v:?}"
    );
    // The dump writes every state of the one thread's walk.
    let dir = scratch("dump");
    let dot = dir.join("graph.dot");
    let (v, _) = check(
        GRID,
        "CONSTANTS N = 4\nSPECIFICATION Spec\nINVARIANTS TypeOK Kept\n",
        1,
        move |o| {
            o.disk = Some(scratch("dump-disk"));
            o.disk_after_states = Some(0);
            o.dump = Some(dot);
        },
    );
    assert!(
        matches!(&v, Verdict::Unknown(why) if why.contains("dump writes every state")),
        "{v:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The memory limit is read while the specification is prepared: a limit
/// this side of what the process holds is refused there, with the limit and
/// what it held; one nothing reaches is not felt.
#[test]
fn a_limit_reached_in_the_preparation_is_refused_there() {
    let spec = LoadedSpec::single(nixie_tla_syntax::parse_file(GRID).expect("parses"));
    let module = spec.root_module().expect("a root module");
    let config =
        nixie_tla_syntax::parse_config("CONSTANTS N = 4\nSPECIFICATION Spec\n").expect("parses");
    let roles = roles_of(&spec, module, &config);
    let prepared = |limit: Option<u64>| {
        explicit::Spec::prepare_limited(limit, &spec, module, &roles, &[], &[], &[], &config)
    };
    let e = prepared(Some(1))
        .err()
        .expect("a limit of a byte is reached");
    let said = e.to_string();
    assert!(
        said.starts_with("the memory limit of 1 B is reached while lowering the specification: "),
        "{said}"
    );
    assert!(said.contains("the process holds"), "{said}");
    assert!(prepared(Some(u64::MAX)).is_ok());
    assert!(prepared(None).is_ok());
}

/// The command line: a run on the disk says what moved and where, the
/// limit reached is `Unknown`, and an option out of its place is refused
/// by name.
#[test]
fn the_command_line_says_what_moved_and_refuses_by_name() {
    struct Run {
        code: i32,
        out: String,
        err: String,
    }
    let run = |args: &[&str]| {
        let o = std::process::Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
            .args(args)
            .output()
            .expect("the binary runs");
        Run {
            code: o.status.code().unwrap_or(-1),
            out: String::from_utf8_lossy(&o.stdout).into_owned(),
            err: String::from_utf8_lossy(&o.stderr).into_owned(),
        }
    };
    let dir = scratch("cli");
    let line = dir.join("Line.tla");
    std::fs::write(&line, LINE.replace("CONSTANTS K", "K == 300"))
        .expect("writes the specification");
    let ring = dir.join("Ring.tla");
    std::fs::write(&ring, RING).expect("writes the specification");
    let (line, ring) = (
        line.to_str().expect("a path"),
        ring.to_str().expect("a path"),
    );

    // A run on the disk: what moved and where, removed at exit, and the proof.
    let disk = dir.join("disk");
    let disk_arg = format!("--disk={}", disk.display());
    let r = run(&[
        "check",
        "--engine=explicit",
        "--inv=Holds",
        &disk_arg,
        "--disk-after-states=0",
        line,
    ]);
    assert_eq!(r.code, 0, "stdout: {}\nstderr: {}", r.out, r.err);
    assert!(
        r.out.contains("state(s) moved to ")
            && r.out.contains("as the search went, ")
            && r.out.contains("; removed at exit"),
        "{}",
        r.out
    );
    assert!(
        r.out
            .contains("The outcome is: NoError (all 301 reachable state(s) explored)"),
        "{}",
        r.out
    );
    assert_eq!(entries(&disk), 0);

    // The memory limit reached: `Unknown`, exit 255, the reason said.
    let r = run(&[
        "check",
        "--engine=explicit",
        "--inv=Holds",
        "--max-memory=1K",
        line,
    ]);
    assert_eq!(r.code, 255, "stdout: {}\nstderr: {}", r.out, r.err);
    assert!(r.out.contains("The outcome is: Unknown"), "{}", r.out);
    assert!(
        r.err
            .contains("undecided: the memory limit of 1.00 KB is reached"),
        "{}",
        r.err
    );
    // A size that is not one.
    let r = run(&[
        "check",
        "--engine=explicit",
        "--inv=Holds",
        "--max-memory=lots",
        line,
    ]);
    assert_eq!(r.code, 255, "{}", r.err);
    assert!(r.err.contains("`--max-memory` needs a size"), "{}", r.err);

    // The options are the explicit engine's.
    let r = run(&["check", "--inv=Holds", "--max-memory=1G", line]);
    assert_eq!(r.code, 255, "{}", r.err);
    assert!(r.err.contains("need --engine=explicit"), "{}", r.err);
    // `--disk` needs a limit or a count; `--disk-after-states` needs `--disk`.
    let r = run(&["check", "--engine=explicit", "--inv=Holds", &disk_arg, line]);
    assert_eq!(r.code, 255, "{}", r.err);
    assert!(
        r.err.contains("--disk needs --max-memory=SIZE"),
        "{}",
        r.err
    );
    let r = run(&[
        "check",
        "--engine=explicit",
        "--inv=Holds",
        "--disk-after-states=0",
        line,
    ]);
    assert_eq!(r.code, 255, "{}", r.err);
    assert!(
        r.err.contains("--disk-after-states needs --disk=DIR"),
        "{}",
        r.err
    );
    // A property decided on the full graph refuses the disk by name.
    let r = run(&[
        "check",
        "--engine=explicit",
        "--temporal=Goes",
        &disk_arg,
        "--disk-after-states=0",
        ring,
    ]);
    assert_eq!(r.code, 255, "{}", r.err);
    assert!(r.err.contains("full state graph"), "{}", r.err);
    // The usage names them.
    let r = run(&["--help"]);
    for said in ["--max-memory=SIZE", "--disk=DIR", "--disk-after-states=N"] {
        assert!(r.err.contains(said), "{said}: {}", r.err);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
