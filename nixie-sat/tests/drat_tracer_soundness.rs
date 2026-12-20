//! Soundness pins for #226, under the crate's DRAT tracer.
//!
//! Two findings on the CNF nixie blasts for `QF_BV/Sage2/bench_4683.smt2`,
//! both with `Solver::enable_drat_proof`:
//!
//! 1. **A model of nothing went out as `sat`.**  Under that tracer the
//!    elimination dropped every resolvent with a level-0 literal in it – the
//!    unit ids it asked for are kept under an LRAT tracer alone, and a
//!    missing one was taken as a reason to drop the clause – while it
//!    retired both parents.  On one run 12,743 resolvents went that way, the
//!    reconstruction of the eliminated variables never completed, and
//!    nothing checked it: the net was a `debug_assert!` on an exit the main
//!    `solve` path never takes.  A release build answered `sat` with a
//!    model that violated 871 original clauses of an unsatisfiable formula.
//! 2. **The proof of a traced solve was not checkable, even where the
//!    verdict was right.**  Three hyper-binary learners and elimination's
//!    own unit resolvents added clauses with no line, vivification rewrote
//!    learned clauses in place, failed-literal probing forced level-0 facts
//!    with no line, and one strengthening logged its deletion after the
//!    rewrite, so it deleted the clause it had just added.  The XOR classes
//!    also reached the gate-congruence closure in the iteration order of a
//!    `HashMap` (seeded per process), so no two runs wrote the same proof.
//!
//! The proofs are replayed here by a forward RUP checker written for these
//! tests, since `drat-trim` is not part of the gates; it honours deletions
//! and agrees with `drat-trim -f -U` on these fixtures.
//!
//! The fixtures, named by content (FNV-1a over the decompressed bytes):
//!
//! | file | plain | clauses | verdict | on the tree without the fix |
//! |---|---:|---:|---|---|
//! | `c7552.cnf.xz` (ISCAS-85, satcomp2025) | 156,408 B | 11,076 | unsat | a proof the checker refuses |
//! | `sage2_bench_4683_elim_model.cnf.xz` | 146,806 B | 9,309 | sat | a model violating 10 clauses |
//! | `sage2_bench_4683_elim_false_sat.cnf.xz` | 211,751 B | 13,804 | unsat | `sat`, a model violating 26 |
//!
//! The two `bench_4683` fixtures are clause-minimized cuts of that CNF
//! (147,543 variables; z3 `simplify`, then `NIXIE_DUMP_CNF`), each keeping
//! the property it pins.

use nixie_sat::{ConfigPreset, DimacsParser, LBool, Solver, SolverResult};

const C7552: Fixture = Fixture {
    path: "nixie-sat/tests/fixtures/c7552.cnf.xz",
    variables: 4_004,
    hash: 0x03f5_c97b_14a8_7ded,
};
const SAGE2_ELIM_MODEL: Fixture = Fixture {
    path: "nixie-sat/tests/fixtures/sage2_bench_4683_elim_model.cnf.xz",
    variables: 147_543,
    hash: 0xb35a_fcf6_f549_a376,
};
const SAGE2_ELIM_FALSE_SAT: Fixture = Fixture {
    path: "nixie-sat/tests/fixtures/sage2_bench_4683_elim_false_sat.cnf.xz",
    variables: 147_543,
    hash: 0x7e8b_02da_7986_1581,
};

/// A tracked fixture: where it is, how many variables it declares, and a
/// hash of its content, so a file replaced under the same name fails here.
struct Fixture {
    path: &'static str,
    variables: usize,
    hash: u64,
}

/// FNV-1a over the bytes.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

fn fixture(fixture: &Fixture) -> String {
    let text = nixie_testcorpus::read(fixture.path);
    assert_eq!(
        fnv1a(text.as_bytes()),
        fixture.hash,
        "{} is not the file this pin was written against",
        fixture.path
    );
    text
}

// ======== a forward RUP checker ========

/// Every clause of a DIMACS text (the header and the comments skipped).
fn dimacs_clauses(text: &str) -> Vec<Vec<i32>> {
    let mut clauses = Vec::new();
    let mut current = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') || line.starts_with('p') {
            continue;
        }
        for token in line.split_whitespace() {
            if let Ok(literal) = token.parse::<i32>() {
                if literal == 0 {
                    clauses.push(core::mem::take(&mut current));
                } else {
                    current.push(literal);
                }
            }
        }
    }
    clauses
}

/// A forward RUP checker over DIMACS clauses: what a DRAT checker holds,
/// replayed line by line.  Additions must be RUP on what precedes them,
/// deletions must name a clause the checker holds.
#[derive(Default)]
struct RupChecker {
    clauses: Vec<Vec<i32>>,
    active: Vec<bool>,
    /// Literal code -> the clauses holding it.
    occurrences: Vec<Vec<usize>>,
    /// The active unit clauses, to propagate with no assumption at all.
    units: Vec<i32>,
    /// 0 unassigned, 1 true, −1 false, by variable.
    value: Vec<i8>,
}

impl RupChecker {
    fn new(num_vars: usize, formula: &str) -> Self {
        let mut checker = Self {
            occurrences: vec![Vec::new(); 2 * num_vars + 2],
            value: vec![0; num_vars + 1],
            ..Self::default()
        };
        for clause in dimacs_clauses(formula) {
            checker.add(&clause);
        }
        checker
    }

    fn code(literal: i32) -> usize {
        2 * literal.unsigned_abs() as usize + usize::from(literal < 0)
    }

    fn add(&mut self, lits: &[i32]) {
        let id = self.clauses.len();
        self.clauses.push(lits.to_vec());
        self.active.push(true);
        for &l in lits {
            self.occurrences[Self::code(l)].push(id);
        }
        if let [unit] = lits {
            self.units.push(*unit);
        }
    }

    fn delete(&mut self, lits: &[i32]) -> bool {
        let mut key = lits.to_vec();
        key.sort_unstable();
        let code = Self::code(key[0]);
        for i in 0..self.occurrences[code].len() {
            let id = self.occurrences[code][i];
            if self.active[id] && {
                let mut held = self.clauses[id].clone();
                held.sort_unstable();
                held == key
            } {
                self.active[id] = false;
                if key.len() == 1 {
                    self.units.retain(|&u| u != key[0]);
                }
                return true;
            }
        }
        false
    }

    /// 1 when `literal` reads true, −1 when false, 0 when unassigned.
    fn reads(&self, literal: i32) -> i8 {
        let value = self.value[literal.unsigned_abs() as usize];
        if value == 0 {
            0
        } else if (value == 1) == (literal > 0) {
            1
        } else {
            -1
        }
    }

    /// Assume the negation of `lits` and propagate.  `true` on a conflict.
    fn rup(&mut self, lits: &[i32]) -> bool {
        let mut queue: Vec<i32> = Vec::new();
        let mut assigned: Vec<usize> = Vec::new();
        for &l in lits {
            let var = l.unsigned_abs() as usize;
            if self.value[var] == 0 {
                self.value[var] = if l > 0 { -1 } else { 1 };
                assigned.push(var);
            }
            queue.push(-l);
        }
        // Propagation is set off by an assignment, so the unit clauses on
        // record are assigned first: an empty assumption still meets them,
        // and one of them contradicting an assumption is the conflict.
        let mut conflict = false;
        for i in 0..self.units.len() {
            let unit = self.units[i];
            match self.reads(unit) {
                -1 => {
                    conflict = true;
                    break;
                }
                0 => {
                    let var = unit.unsigned_abs() as usize;
                    self.value[var] = if unit > 0 { 1 } else { -1 };
                    assigned.push(var);
                }
                _ => {}
            }
            queue.push(unit);
        }
        if !conflict {
            conflict = self.propagate(&mut queue, &mut assigned);
        }
        for var in assigned {
            self.value[var] = 0;
        }
        conflict
    }

    fn propagate(&mut self, queue: &mut Vec<i32>, assigned: &mut Vec<usize>) -> bool {
        let mut next = 0;
        while next < queue.len() {
            let literal = queue[next];
            next += 1;
            if self.reads(literal) == -1 {
                // A unit on record contradicts what was assumed.
                return true;
            }
            let code = Self::code(-literal);
            for k in 0..self.occurrences[code].len() {
                let id = self.occurrences[code][k];
                if !self.active[id] {
                    continue;
                }
                let mut unassigned: Option<i32> = None;
                let mut open = 0;
                let mut satisfied = false;
                for &l in &self.clauses[id] {
                    match self.reads(l) {
                        1 => {
                            satisfied = true;
                            break;
                        }
                        0 => {
                            open += 1;
                            if open > 1 {
                                break;
                            }
                            unassigned = Some(l);
                        }
                        _ => {}
                    }
                }
                if satisfied || open > 1 {
                    continue;
                }
                let Some(unit) = unassigned else {
                    return true;
                };
                let var = unit.unsigned_abs() as usize;
                self.value[var] = if unit > 0 { 1 } else { -1 };
                assigned.push(var);
                queue.push(unit);
            }
        }
        false
    }

    /// Replay a text DRAT proof: the number of additions and whether the
    /// last of them is the empty clause; or the first line that is not RUP
    /// or the first deletion of a clause the checker does not hold.
    fn check(&mut self, proof: &str) -> Result<(usize, bool), String> {
        let mut additions = 0;
        let mut ends_with_empty_clause = false;
        for (index, line) in proof.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let deletion = line.trim_start().starts_with('d');
            let lits: Vec<i32> = line
                .split_whitespace()
                .filter(|t| *t != "d")
                .filter_map(|t| t.parse::<i32>().ok())
                .filter(|&l| l != 0)
                .collect();
            if deletion {
                if !self.delete(&lits) {
                    return Err(format!(
                        "line {}: a deletion of a clause the checker does not hold: {lits:?}",
                        index + 1
                    ));
                }
            } else {
                if !self.rup(&lits) {
                    return Err(format!("line {}: not RUP: {lits:?}", index + 1));
                }
                additions += 1;
                ends_with_empty_clause = lits.is_empty();
                self.add(&lits);
            }
        }
        Ok((additions, ends_with_empty_clause))
    }
}

// ======== the solves ========

/// The directory a test writes its proof to, removed when it goes out of
/// scope – on a passing test and on a panicking one alike, so a failing pin
/// leaves nothing behind in the temporary directory.
struct ProofDir(std::path::PathBuf);

impl ProofDir {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "nixie_sat_drat_tracer_{:?}_{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&path).expect("create the proof directory");
        Self(path)
    }
}

impl Drop for ProofDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A traced solve of `instance` under the CaDiCaL preset with the elimination
/// clock at `elim_interval` conflicts: the verdict, the proof's text and the
/// model.
fn traced_solve(instance: &Fixture, elim_interval: u64) -> (SolverResult, String, Vec<LBool>) {
    let dir = ProofDir::new();
    let proof = dir.0.join("proof.drat");
    let mut config = ConfigPreset::CaDiCaL.config();
    config.elim_interval = elim_interval;
    let mut solver = Solver::with_config(config);
    solver
        .enable_drat_proof(&proof)
        .expect("open the DRAT proof");
    let mut parser = DimacsParser::new();
    parser
        .parse_reader(
            std::io::BufReader::new(fixture(instance).as_bytes()),
            &mut solver,
        )
        .expect("parse the fixture");
    let result = solver.solve();
    // A `sat` leaves the last lines in the writer's buffer: only the empty
    // clause finalizes the file.
    solver.flush_proof();
    let text = std::fs::read_to_string(&proof).expect("read the DRAT proof");
    (result, text, solver.model().to_vec())
}

/// Whether the last line of a text DRAT proof is the empty clause.
fn ends_with_empty_clause(proof: &str) -> bool {
    proof
        .lines()
        .map(str::trim)
        .rfind(|line| !line.is_empty())
        .is_some_and(|line| line == "0")
}

fn satisfied_by(clause: &[i32], model: &[LBool]) -> bool {
    clause.iter().any(|&l| {
        let value = model[l.unsigned_abs() as usize - 1];
        (l > 0) == (value == LBool::True)
    })
}

#[test]
fn c7552_traced_proof_is_rup_checkable() {
    let (result, proof, _) = traced_solve(&C7552, 2_000);
    assert_eq!(result, SolverResult::Unsat);
    let formula = fixture(&C7552);
    let mut checker = RupChecker::new(C7552.variables, &formula);
    let (additions, ends_with_empty_clause) = checker
        .check(&proof)
        .unwrap_or_else(|message| panic!("the traced proof of c7552 does not check: {message}"));
    assert!(
        ends_with_empty_clause,
        "the proof ends with the empty clause"
    );
    assert!(
        additions > 1_000,
        "a nontrivial proof: {additions} additions"
    );
}

#[test]
fn bench_4683_elimination_publishes_a_model_of_the_formula() {
    // On this cut the formula is satisfiable and the base build still
    // handed out a model that violated ten of its clauses: the elimination
    // had dropped the resolvents, the reconstruction did not complete, and
    // nothing looked.
    let (result, proof, model) = traced_solve(&SAGE2_ELIM_MODEL, 1_000);
    assert_eq!(result, SolverResult::Sat);
    let formula = fixture(&SAGE2_ELIM_MODEL);
    let violated: Vec<Vec<i32>> = dimacs_clauses(&formula)
        .into_iter()
        .filter(|clause| !satisfied_by(clause, &model))
        .collect();
    assert!(
        violated.is_empty(),
        "the published model violates {} of the formula's clauses; the first: {:?}",
        violated.len(),
        violated.first()
    );
    let mut checker = RupChecker::new(SAGE2_ELIM_MODEL.variables, &formula);
    checker
        .check(&proof)
        .unwrap_or_else(|message| panic!("the traced proof up to `sat` does not check: {message}"));
}

#[test]
fn bench_4683_elimination_does_not_answer_sat_on_an_unsatisfiable_formula() {
    // The finding as filed: the base build answered `sat` on this cut with
    // a model that violated 26 of its clauses (in a debug build it dies
    // earlier, on a clause of the closure that carries a repeated literal).
    let (result, proof, _) = traced_solve(&SAGE2_ELIM_FALSE_SAT, 1_000);
    assert_eq!(result, SolverResult::Unsat);
    assert!(
        ends_with_empty_clause(&proof),
        "the proof ends with the empty clause"
    );
}
