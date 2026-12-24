//! A model read through instances of others, as a composition is written
//! (`Y == INSTANCE Mid WITH n <- t, …`, `Spec == Y!Spec`, and `K == INSTANCE
//! In WITH n <- m, …` whose invariants are checked of it), through the
//! binary: the verdicts and the states are TLC's.

use std::path::PathBuf;
use std::process::Command;

/// A directory of modules, removed when dropped.
struct Models(PathBuf);

impl Drop for Models {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn models(tag: &str, files: &[(&str, &str)]) -> Models {
    let dir = std::env::temp_dir().join(format!(
        "nixie-tla-compositions-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    for (name, body) in files {
        std::fs::write(
            dir.join(format!("{name}.tla")),
            format!("---- MODULE {name} ----\n{body}\n====\n"),
        )
        .expect("a module is written");
    }
    Models(dir)
}

impl Models {
    /// What the explicit search says of `root` under `cfg`.
    fn check(&self, root: &str, cfg: &str) -> String {
        std::fs::write(self.0.join("run.cfg"), cfg).expect("a configuration is written");
        let out = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
            .current_dir(&self.0)
            .args(["check", "--engine=explicit", "--config=run.cfg"])
            .arg(format!("{root}.tla"))
            .output()
            .expect("runs");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    }

    fn holds(&self, root: &str, cfg: &str, states: usize) {
        let out = self.check(root, cfg);
        assert!(out.contains("The outcome is: NoError"), "{cfg}\n{out}");
        assert!(
            out.contains(&format!("  {states} distinct state(s) found")),
            "{states} expected: {cfg}\n{out}"
        );
    }

    fn fails(&self, root: &str, cfg: &str) {
        let out = self.check(root, cfg);
        assert!(out.contains("The outcome is: Error"), "{cfg}\n{out}");
    }
}

/// `[a |-> 1, b |-> 1]` and `[s \in {"a", "b"} |-> 1]` are one value: equal,
/// one member of a set, a member of the same `[S -> T]`, and one state.
/// Compared by spelling, the record was in no function set folded to its
/// functions: an instance's `K!TypeOK` was reported violated by an
/// initial state that satisfies it. TLC 2.19: no error, 1 distinct state.
#[test]
fn a_record_is_the_function_it_denotes() {
    let m = models(
        "record",
        &[(
            "M",
            r#"VARIABLE x
F == [s \in {"a", "b"} |-> 1]
R == [a |-> 1, b |-> 1]
Init == x = F
Next == x' = R
Spec == Init /\ [][Next]_x
Equal == F = R /\ R = F
OneMember == R \in {F} /\ F \in {R} /\ {F} = {R}
Keyed == [f \in {F} |-> 7][R] = 7
InFunctions == x \in [{"a", "b"} -> {1}]
InRecords == x \in [a : {1}, b : {1}]
Still == [][x' = x]_x
Wrong == x \in [{"a", "b"} -> {2}]
Other == x # R"#,
        )],
    );
    m.holds(
        "M",
        "SPECIFICATION Spec\nINVARIANTS Equal OneMember Keyed InFunctions InRecords\n\
         PROPERTY Still\n",
        1,
    );
    m.fails("M", "SPECIFICATION Spec\nINVARIANT Wrong\n");
    m.fails("M", "SPECIFICATION Spec\nINVARIANT Other\n");
}

/// The model below another two: `Deep` in `Mid` in `Top`.
const DEEP: &str = r"EXTENDS Naturals
CONSTANT Most
VARIABLE n
vars == <<n>>
RECURSIVE Down(_)
Down(i) == IF i = 0 THEN 0 ELSE 1 + Down(i - 1)
Init == n = 0
Step == n < Most /\ n' = Down(n) + 1
Fairness == WF_vars(Step)
Safe == Init /\ [][Step \/ UNCHANGED vars]_vars
Spec == Safe /\ Fairness
Small == n <= Most
Reaches == <>(n = Most)";

/// `Spec == Y!Spec`: the behaviour formula of another model, its roles, its
/// subscript and its fairness read through the instance, a recursive
/// operator of its among them. TLC
/// 2.19: 4 distinct states; `Reaches` holds under `Spec` and not under
/// `Safe`.
#[test]
fn a_specification_is_another_model_s_through_an_instance() {
    let m = models(
        "spec",
        &[
            ("Deep", DEEP),
            (
                "Top",
                r"VARIABLE t
Y == INSTANCE Deep WITH n <- t, Most <- 3
Spec == Y!Spec
Safe == Y!Safe
Small == Y!Small
Never3 == t # 3
Reaches == Y!Reaches",
            ),
            ("TopChecks", "EXTENDS Top"),
        ],
    );
    for root in ["Top", "TopChecks"] {
        m.holds(
            root,
            "SPECIFICATION Spec\nINVARIANT Small\nPROPERTY Reaches\n",
            4,
        );
        m.fails(root, "SPECIFICATION Safe\nPROPERTY Reaches\n");
        m.fails(root, "SPECIFICATION Spec\nINVARIANT Never3\n");
    }
}

/// A specification two instances deep keeps both substitutions, and each
/// instance is found where it is declared: `Mid` and `Top` both name one
/// `K`, of different modules over the same variable, and neither is the
/// other's. TLC 2.19: 4 distinct states, no error.
#[test]
fn an_instance_s_name_is_its_module_s_own() {
    let m = models(
        "nested",
        &[
            ("Deep", DEEP),
            (
                "Mid",
                r"EXTENDS Naturals
CONSTANT Bound
VARIABLE v
K == INSTANCE Deep WITH n <- v, Most <- Bound + 1
Spec == K!Spec
Fair == K!Safe /\ K!Fairness
Tag == K!Small",
            ),
            ("Other", "EXTENDS Naturals\nVARIABLE v\nSmall == v >= 100"),
            (
                "Top",
                r"VARIABLE v
K == INSTANCE Other
Y == INSTANCE Mid WITH Bound <- 2
Spec == Y!Spec
Fair == Y!Fair
Small == Y!Tag
Large == K!Small
NotLarge == ~K!Small
Reaches == <>(v = 3)",
            ),
        ],
    );
    for spec in ["Spec", "Fair"] {
        m.holds(
            "Top",
            &format!("SPECIFICATION {spec}\nINVARIANTS Small NotLarge\nPROPERTY Reaches\n"),
            4,
        );
        m.fails("Top", &format!("SPECIFICATION {spec}\nINVARIANT Large\n"));
    }
}

/// `K!Fairness => Q` with two conditions in `K!Fairness`: each is read
/// through `K`. TLC 2.19: `Owed` holds, `Q` alone does not.
#[test]
fn an_antecedent_s_fairness_conditions_are_each_read_through_the_instance() {
    let m = models(
        "antecedent",
        &[
            (
                "Base",
                r"EXTENDS Naturals
VARIABLE n
Up == n = 0 /\ n' = 1
On == n = 1 /\ n' = 2
Fairness == /\ WF_n(Up)
            /\ WF_n(On)",
            ),
            (
                "Top",
                r"VARIABLE t
K == INSTANCE Base WITH n <- t
Spec == t = 0 /\ [][K!Up \/ K!On]_t
Q == <>(t = 2)
Owed == K!Fairness => Q",
            ),
        ],
    );
    let cfg = |p: &str| format!("SPECIFICATION Spec\nPROPERTY {p}\nCHECK_DEADLOCK FALSE\n");
    m.holds("Top", &cfg("Owed"), 3);
    m.fails("Top", &cfg("Q"));
}

/// The steps of a next-state action read through an instance are named as
/// TLC names them: SANY wraps the whole of it in one substitution, whose
/// definitions TLC's walk does not enter. TLC 2.19 labels all 3 edges
/// `UnnamedAction`.
#[test]
fn the_steps_of_an_instanced_specification_are_unnamed_as_tlc_has_them() {
    let m = models(
        "names",
        &[
            (
                "Base",
                r"EXTENDS Naturals
VARIABLE n
A == n < 2 /\ n' = n + 1
B(i) == n = i /\ n' = 0
Next == A \/ \E i \in {2} : B(i)
Spec == n = 0 /\ [][Next]_n",
            ),
            (
                "Top",
                "VARIABLE t\nY == INSTANCE Base WITH n <- t\nSpec == Y!Spec",
            ),
        ],
    );
    std::fs::write(m.0.join("run.cfg"), "SPECIFICATION Spec\n").expect("written");
    let out = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
        .current_dir(&m.0)
        .args(["check", "--engine=explicit", "--config=run.cfg"])
        .args(["--dump=out.dot", "Top.tla"])
        .output()
        .expect("runs");
    assert!(out.status.success(), "{out:?}");
    let dot = std::fs::read_to_string(m.0.join("out.dot")).expect("a dump");
    assert_eq!(dot.matches("label=\"UnnamedAction\"").count(), 3, "{dot}");
    assert_eq!(dot.matches("->").count(), 3, "{dot}");
}

/// Inside an instance a name is the instanced module's: of a module it
/// extends, a function it defines, a member of its unnamed instance, an
/// infix symbol, a definition that substitutes for a constant implicitly –
/// whatever the root, or a binder or a `LET` around the use, calls by the
/// same name. Each read the root's, and `Y!Implicit = 100`, which TLC
/// reports violated, was reported to hold. TLC 2.19: every `I_` holds, and
/// `Wrong` is violated.
#[test]
fn a_name_inside_an_instance_is_never_the_root_s() {
    let m = models(
        "scope",
        &[
            (
                "In",
                "EXTENDS Naturals\nCONSTANT Most\nVARIABLE n\nVal == n + Most\nPlus(i) == n + i",
            ),
            (
                "Common",
                "EXTENDS Naturals\nCONSTANT Cc\nExt == 7\nArg(i) == i + 1\nUses == Cc + 1\n\
                 RECURSIVE Up(_)\nUp(i) == IF i = 0 THEN 0 ELSE Cc + Up(i - 1)\n\
                 a ++ b == a + b + 1",
            ),
            (
                "Mid",
                r"EXTENDS Common
VARIABLE n
Most == 5
K == INSTANCE In
INSTANCE In
F[i \in {1}] == 5
Implicit == K!Val
Open == Val
OpenArg == Plus(1)
Fn == F[1]
Name == Ext
App == Arg(1)
Const == Uses
Rec == Up(2)
Infix == 1 ++ 1
Local == LET Loc == Ext IN Loc",
            ),
            (
                "Top",
                r"EXTENDS Naturals
VARIABLE t
Most == 100
Val == 100
Plus(i) == 100
F == [i \in {1} |-> 100]
Ext == 100
Arg(i) == 100
Uses == 100
Up(i) == 100
a ++ b == 100
Y == INSTANCE Mid WITH n <- t, Cc <- 3
Spec == t = 0 /\ [][t' = t]_t
I_Implicit == Y!Implicit = 5
I_Open == Y!Open = 5
I_OpenArg == Y!OpenArg = 1
I_Fn == Y!Fn = 5
I_Name == Y!Name = 7
I_App == Y!App = 2
I_Const == Y!Const = 4
I_Rec == Y!Rec = 6
I_Infix == Y!Infix = 3
I_Local == Y!Local = 7
I_Bound == \A Loc \in {100} : LET K1 == Loc IN Y!Local = 7 /\ K1 = 100
I_Root == F[1] = 100 /\ Up(2) = 100 /\ 1 ++ 1 = 100 /\ Val = 100
Wrong == Y!Implicit = 100",
            ),
            (
                // Names of the instanced module's, bound around the use.
                "Around",
                r"EXTENDS Naturals
VARIABLE t
Y == INSTANCE Mid WITH n <- t, Cc <- 3
Spec == t = 0 /\ [][t' = t]_t
I_Binder == \A Ext \in {100}, Cc \in {9} : Y!Name = 7 /\ Y!Const = 4 /\ Ext = 100 /\ Cc = 9
I_Let == LET Ext == 100
             Most == 100
         IN Y!Name = 7 /\ Y!Implicit = 5 /\ Ext + Most = 200",
            ),
        ],
    );
    for i in [
        "Implicit", "Open", "OpenArg", "Fn", "Name", "App", "Const", "Rec", "Infix", "Local",
        "Bound", "Root",
    ] {
        m.holds("Top", &format!("SPECIFICATION Spec\nINVARIANT I_{i}\n"), 1);
    }
    m.fails("Top", "SPECIFICATION Spec\nINVARIANT Wrong\n");
    for i in ["Binder", "Let"] {
        m.holds(
            "Around",
            &format!("SPECIFICATION Spec\nINVARIANT I_{i}\n"),
            1,
        );
    }
}

/// An operator substituted for a declared one (`WITH Good <- Mine`) means
/// what it means where it is written: `Mine` reads the root's `Ext` and
/// `Loc`, though the instanced module has its own, and one given on to a
/// further instance is still the root's. A `LAMBDA` reads the binder around
/// its `LET`. TLC 2.19: every `I_` holds.
#[test]
fn a_substituted_operator_is_read_where_it_is_written() {
    let m = models(
        "operator",
        &[
            (
                "Op",
                "EXTENDS Naturals\nCONSTANT Good(_)\nExt == 7\nLoc(i) == i\nVal == Good(1)\n\
                 Own == Good(Ext)",
            ),
            (
                "Via",
                "EXTENDS Naturals\nCONSTANT Good(_)\nExt == 9\nLoc(i) == 0\n\
                 Twice(i) == Good(i) + Ext\nP == INSTANCE Op\nQ == INSTANCE Op WITH Good <- Twice\n\
                 Passed == P!Own\nWrapped == Q!Own",
            ),
            (
                "Top",
                r"EXTENDS Naturals
VARIABLE t
Ext == 100
Loc(i) == i + 1000
Mine(i) == i + Ext
Nested(i) == Loc(i)
Y == INSTANCE Op WITH Good <- Mine
W == INSTANCE Op WITH Good <- Nested
V == INSTANCE Via WITH Good <- Mine
Spec == t = 0 /\ [][t' = t]_t
I_Value == Y!Val = 101 /\ Y!Own = 107
I_Call == W!Val = 1001
I_Passed == V!Passed = 107
I_Wrapped == V!Wrapped = 116
I_Lambda == \A k \in {5} : LET Z == INSTANCE Op WITH Good <- LAMBDA i : i + k IN Z!Val = 6",
            ),
        ],
    );
    for i in ["Value", "Call", "Passed", "Wrapped", "Lambda"] {
        m.holds("Top", &format!("SPECIFICATION Spec\nINVARIANT I_{i}\n"), 1);
    }
}

/// `UNCHANGED <<kept, c>>` with `kept` a tuple, through an instance that
/// replaces a variable of `kept` by an expression: the variables beside it
/// are assigned, as TLC 2.19 assigns them. Read as one equation of `kept`, it
/// assigned none of them and the search stopped, undecided.
#[test]
fn a_tuple_in_an_unchanged_is_taken_apart_under_a_substitution() {
    let inner = "EXTENDS Naturals
VARIABLES n, a, b, c
kept == <<a, b>>
Step == n < 2 /\\ n' = n + 1 /\\ UNCHANGED <<kept, c>>";
    for b in ["0", "y + 1", "<<y, z>>", "x - x", "x"] {
        let top = format!(
            "EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
I == INSTANCE Inner WITH n <- x, a <- y, b <- {b}, c <- z
Init == x = 0 /\\ y = 0 /\\ z = 0
Next == I!Step
Spec == Init /\\ [][Next]_vars
Fair == Spec /\\ WF_vars(I!Step)
On == x < 2 <=> ENABLED I!Step
Still == y = 0 /\\ z = 0
Below == x < 2
Ends == <>(x = 2)"
        );
        let m = models("unchanged", &[("Inner", inner), ("Top", &top)]);
        let run = |spec: &str, rest: &str| {
            format!("SPECIFICATION {spec}\nCHECK_DEADLOCK FALSE\n{rest}\n")
        };
        if b == "x" {
            // `b` moves with the step, which its `UNCHANGED` then forbids:
            // TLC finds the initial state alone.
            let out = m.check("Top", &run("Spec", "INVARIANTS Still Below"));
            assert!(out.contains("The outcome is: NoError"), "{out}");
            m.fails("Top", &run("Spec", "INVARIANT On"));
            m.fails("Top", &run("Fair", "PROPERTY Ends"));
            continue;
        }
        m.holds("Top", &run("Spec", "INVARIANTS On Still"), 3);
        m.holds("Top", &run("Fair", "PROPERTY Ends"), 3);
        m.fails("Top", &run("Spec", "INVARIANT Below"));
        m.fails("Top", &run("Spec", "PROPERTY Ends"));
    }
}

/// An action is said to be never taken only by a search that saw every
/// state: one that stopped may have stopped at that very action.
#[test]
fn an_action_is_never_taken_only_where_the_search_was_complete() {
    let m = models(
        "coverage",
        &[(
            "M",
            "EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Up == x < 2 /\\ x' = x + 1 /\\ y' = y
Off == x > 5 /\\ UNCHANGED <<x, y>>
Bad == x = 1 /\\ x' = y' /\\ y' = x'
Small == x <= 2
Fine == Up \\/ Off
Stuck == Up \\/ Bad",
        )],
    );
    let run = |next: &str| {
        std::fs::write(
            m.0.join("run.cfg"),
            format!("INIT Init\nNEXT {next}\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n"),
        )
        .expect("a configuration is written");
        let out = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
            .current_dir(&m.0)
            .args([
                "check",
                "--engine=explicit",
                "--coverage",
                "--no-values",
                "--config=run.cfg",
                "M.tla",
            ])
            .output()
            .expect("runs");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    let fine = run("Fine");
    assert!(fine.contains("The outcome is: NoError"), "{fine}");
    assert!(fine.contains("– never taken"), "{fine}");
    let stuck = run("Stuck");
    assert!(stuck.contains("The outcome is: Unknown"), "{stuck}");
    assert!(
        stuck.contains("– not taken before the search ended"),
        "{stuck}"
    );
    assert!(!stuck.contains("never taken"), "{stuck}");
}

/// A fairness over a set that a constant chooses is instantiated at every
/// value the set may have, and an instance outside it is assumed of nothing:
/// its action, which reads a function outside its domain, is not evaluated.
/// TLC 2.19: `NoneGo` is violated and `AllGo` holds, with 16 distinct states
/// for two threads and 64 for three.
#[test]
fn a_fairness_outside_its_domain_is_not_evaluated() {
    let m = models(
        "chosen",
        &[(
            "M",
            r#"EXTENDS Naturals
CONSTANT Third
Threads == IF Third THEN {"a", "b", "c"} ELSE {"a", "b"}
VARIABLE st
Init == st = [t \in Threads |-> 0]
Go(t) == st[t] < 3 /\ st' = [st EXCEPT ![t] = @ + 1]
Next == \E t \in Threads : Go(t)
Spec == Init /\ [][Next]_st /\ \A t \in Threads : WF_st(Go(t))
Some == Init /\ [][Next]_st /\ WF_st(Go("a"))
AllGo == \A t \in Threads : <>[](st[t] >= 1)
NoneGo == <>[](\A t \in Threads : st[t] = 0)"#,
        )],
    );
    for (third, states) in [("FALSE", 16), ("TRUE", 64)] {
        let run = |spec: &str, property: &str| {
            format!(
                "CONSTANT Third = {third}\nSPECIFICATION {spec}\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n"
            )
        };
        m.holds("M", &run("Spec", "AllGo"), states);
        m.fails("M", &run("Spec", "NoneGo"));
        m.fails("M", &run("Some", "AllGo"));
    }
}

/// A configuration that replaces a fairness conjunct by `TRUE` drops it, and
/// one that replaces it by `FALSE` leaves no behaviour. TLC 2.19: `Grows` is
/// violated by stuttering under the first.
#[test]
fn a_conjunct_replaced_by_true_is_dropped() {
    let m = models(
        "true",
        &[(
            "M",
            r"EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 3 /\ n' = n + 1
Fairness == WF_n(Next)
MutTrue == TRUE
Spec == Init /\ [][Next]_n /\ Fairness
Written == TRUE /\ Init /\ [][Next]_n /\ WF_n(Next)
Grows == <>(n = 3)
Small == n <= 3
Zero == n = 0",
        )],
    );
    let grows = "PROPERTY Grows\nCHECK_DEADLOCK FALSE\n";
    m.holds("M", &format!("SPECIFICATION Spec\n{grows}"), 4);
    m.holds("M", &format!("SPECIFICATION Written\n{grows}"), 4);
    let mutant = "CONSTANT Fairness <- MutTrue\nSPECIFICATION Spec\n";
    m.fails("M", &format!("{mutant}{grows}"));
    m.fails(
        "M",
        &format!("{mutant}INVARIANT Zero\nCHECK_DEADLOCK FALSE\n"),
    );
}

/// What no parser of TLA+ takes is refused, by what is wrong with it: a module
/// that does not parse, a name outside its binder, a variable asked of an
/// instance.
#[test]
fn what_is_no_specification_is_refused_by_its_cause() {
    let m = models(
        "refused",
        &[
            ("Bad", "R == [\"k\" |-> 1]"),
            ("In", "VARIABLE x\nInit == x = 0"),
            (
                "Imports",
                "EXTENDS Bad\nVARIABLE v\nInit == v = 0\nNext == v' = v",
            ),
            (
                "Domain",
                "VARIABLE v\nInit == v = {1, 2}\nTypeOK == v = {1, 2}\n\
                 Next == \\E t \\in v, u \\in v \\ {t} : v' = v",
            ),
            (
                "Member",
                "VARIABLE v\nI == INSTANCE In WITH x <- v\nInit == v = 0\nNext == v' = I!x",
            ),
        ],
    );
    let cfg = "INIT Init\nNEXT Next\n";
    for (root, causes) in [
        ("Imports", &["module Bad does not parse", "Bad.tla: 2:"][..]),
        ("Domain", &["unknown operator `t`", "of module Domain"]),
        ("Member", &["is declared by module `In`"]),
    ] {
        let out = m.check(root, cfg);
        for cause in causes {
            assert!(out.contains(cause), "{root}: {cause}\n{out}");
        }
        assert!(!out.contains("no text found"), "{root}\n{out}");
        assert!(!out.contains("The outcome is: NoError"), "{root}\n{out}");
    }
}
