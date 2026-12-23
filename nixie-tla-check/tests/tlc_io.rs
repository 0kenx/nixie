//! `check --compat=tlc` against saved outputs of TLC 2.19 (`tests/tlc_io`):
//! each `MODULE.CASE.out` is what `tlc -workers 1 [-coverage 1] -config
//! MODULE.CASE.cfg MODULE.tla` wrote, its exit code on the last line, with
//! what no two runs of TLC share taken out ([`common`]) and the rows of the
//! expressions inside each action, which this checker does not count.
//!
//! Through the binary: the order of names TLC has is set once per process.

use std::path::{Path, PathBuf};
use std::process::Command;

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/tlc_io")
}

/// `line` without its times: every `YYYY-MM-DD HH:MM:SS`.
fn timeless(line: &str) -> String {
    let shape = b"dddd-dd-dd dd:dd:dd";
    let bytes = line.as_bytes();
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let time = bytes.get(i..i + shape.len()).is_some_and(|w| {
            w.iter().zip(shape).all(|(c, s)| match s {
                b'd' => c.is_ascii_digit(),
                s => c == s,
            })
        });
        if time {
            out.extend(b"<T>");
            i += shape.len();
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).expect("whole characters were kept")
}

/// What two runs of TLC share of a report: no banner, no times, no lengths of
/// time, no directories.
fn common(report: &str) -> String {
    let mut out = String::new();
    for line in report.lines() {
        if line.starts_with("Running breadth-first search") {
            continue;
        }
        let mut line = timeless(line);
        for start in ["Finished in ", "Finished checking temporal properties in "] {
            if line.starts_with(start)
                && let Some(at) = line.find(" at ")
            {
                line = format!("{start}<D>{}", &line[at..]);
            }
        }
        if let Some(path) = line.strip_prefix("Parsing file ") {
            let name = path.rsplit('/').next().unwrap_or(path);
            line = format!("Parsing file {name}");
        }
        out.push_str(&line);
        out.push('\n');
    }
    out
}

fn report(args: &[&str]) -> String {
    let o = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
        .current_dir(dir())
        .args(["check", "--compat=tlc"])
        .args(args)
        .output()
        .expect("the binary runs");
    let code = o.status.code().expect("an exit code");
    common(&format!(
        "{}exit {code}\n",
        String::from_utf8_lossy(&o.stdout)
    ))
}

#[test]
fn a_run_is_reported_as_tlc_reports_it() {
    let mut cases = 0;
    let mut wrong = Vec::new();
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir())
        .expect("the cases")
        .map(|f| f.expect("a file").path())
        .filter(|p| p.extension().is_some_and(|e| e == "out"))
        .collect();
    files.sort();
    for file in files {
        let case = file.file_stem().and_then(|s| s.to_str()).expect("a name");
        let module = case.split('.').next().unwrap_or(case);
        let tlc = std::fs::read_to_string(&file).expect("reads");
        let config = format!("--config={case}.cfg");
        let spec = format!("{module}.tla");
        let mut args = vec![config.as_str()];
        if tlc.contains("The coverage statistics") {
            args.push("--coverage");
        }
        args.push(&spec);
        let ours = report(&args);
        let tlc = common(&tlc);
        cases += 1;
        if ours != tlc {
            let at = ours
                .lines()
                .zip(tlc.lines())
                .position(|(a, b)| a != b)
                .unwrap_or_else(|| ours.lines().count().min(tlc.lines().count()));
            wrong.push(format!(
                "{case}, line {}:\n  TLC   {:?}\n  nixie {:?}",
                at + 1,
                tlc.lines().nth(at),
                ours.lines().nth(at)
            ));
        }
    }
    assert!(cases >= 38, "only {cases} cases were found");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// TLC reads the configuration before it parses anything.
#[test]
fn a_configuration_that_is_not_there_ends_the_run_as_in_tlc() {
    let ours = report(&["--config=absent.cfg", "W.tla"]);
    assert_eq!(
        ours,
        "TLC2 Version 2.19 of 08 August 2024 (rev: 5a47802)\n\
         Error: TLC threw an unexpected exception.\n\
         This was probably caused by an error in the spec or model.\n\
         See the User Output or TLC Console for clues to what happened.\n\
         The exception was a tlc2.tool.ConfigFileException\n\
         : TLC encountered the following error when trying to read the configuration file \
         absent.cfg:\n\
         File not found.\n\
         Finished in <D> at (<T>)\n\
         exit 255\n"
    );
}

/// What TLC takes from its configuration is not taken from the command line.
#[test]
fn an_option_tlc_has_no_place_for_is_refused_by_name() {
    let o = Command::new(env!("CARGO_BIN_EXE_nixie-tla"))
        .current_dir(dir())
        .args(["check", "--compat=tlc", "--inv=Ok", "W.tla"])
        .output()
        .expect("the binary runs");
    assert_eq!(o.status.code(), Some(255));
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(said.contains("--inv"), "{said}");
}
