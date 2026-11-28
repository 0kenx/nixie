//! Shared loader for the test inputs the integration tests read: the
//! external SMT/SAT corpora (`satcomp2024/`, `satcomp2025/`, `smt-lib/`,
//! `satlib/`, `precompile/`) and the tracked fixtures under
//! `<crate>/tests/fixtures/`.
//!
//! This is the one way a test obtains its input (`docs/CORPORA.md`). The
//! external corpora are **gitignored external data** (see `.gitignore`:
//! they are multi-hundred-thousand-file trees that are deliberately not
//! tracked), which means **git worktrees do not contain them** – only
//! the primary checkout has them on disk.  A test that reads a corpus file
//! from a worktree therefore used to fail in one of three confusing ways:
//! a cryptic `No such file or directory` panic that looked like a solver
//! regression (this exact shape once sent a debugging session into a
//! multi-hour bisect), a *vacuous pass* from a quiet early-return, or an
//! `Unknown` verdict that failed downstream assertions.
//!
//! This crate makes the failure mode uniform and actionable:
//!
//! * [`read`] / [`read_bytes`] / [`require_path`] – the default: **fail
//!   loudly** with a `[corpus-missing]` diagnosis that detects linked
//!   worktrees, prints the exact `ln -s` command to import the corpus from
//!   the primary checkout, and names the opt-out.  A soundness test that
//!   cannot run its input must never report success.
//! * `NIXIE_CORPUS_MISSING=skip` – an explicit, per-run opt-out: tests
//!   written with [`read_or_skip!`] print a visible per-file note and
//!   return early (the test then shows as *passed*, so reserve this for
//!   environments that intentionally run corpus-less).
//!
//! A file whose name ends in `.xz` is decompressed on read ([`read_bytes`]
//! returns its content, [`read`] that content as text), so a tracked
//! fixture can be stored compressed – the repository keeps no file over
//! 1 MB outside `docs/` – and the SAT Competition's `.cnf.xz` instances
//! can be read where they were fetched, without a decompression step.
//! [`require_path`], which hands a *path* to a parser, is for plain files
//! only; for a compressed one, read the bytes and parse from a reader.
//!
//! All path resolution is relative to the workspace root (the parent of
//! this crate's directory), so the helper works identically from any
//! workspace member's integration tests.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Environment variable that turns loud failure into a visible skip:
/// `NIXIE_CORPUS_MISSING=skip`.
pub const SKIP_ENV: &str = "NIXIE_CORPUS_MISSING";

/// Workspace root (this crate's parent directory), computed once.
pub fn repo_root() -> &'static Path {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    ROOT.get_or_init(|| {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."))
    })
}

/// Absolute path of a corpus file `rel` (relative to the workspace root).
#[must_use]
pub fn corpus_path(rel: &str) -> PathBuf {
    repo_root().join(rel.trim_start_matches('/'))
}

/// Resolve `rel` to an existing corpus file, falling back to the primary
/// checkout when this checkout is a linked worktree that lacks it.
///
/// The gitignored external corpora (satcomp*, smt-lib, satlib) are only
/// materialised in the primary checkout; a linked worktree used to fail
/// every corpus test with `[corpus-missing]` until the operator symlinked
/// the roots by hand. Since a worktree shares the primary's repository,
/// reading the primary's copy is exactly equivalent to that symlink – so
/// the reader now does it automatically. Returns `None` only when the file
/// exists in neither checkout (the loud diagnosis covers both paths).
fn resolve_existing(rel: &str) -> Option<PathBuf> {
    let rel = rel.trim_start_matches('/');
    let local = repo_root().join(rel);
    if local.is_file() {
        return Some(local);
    }
    let primary = linked_worktree_primary(repo_root())?;
    let there = primary.join(rel);
    there.is_file().then_some(there)
}

/// Whether the operator asked for visible-skips instead of loud failure.
#[must_use]
pub fn skip_requested() -> bool {
    std::env::var(SKIP_ENV).as_deref() == Ok("skip")
}

/// The gitignored external corpus roots (see `docs/CORPORA.md`); every
/// other path the loader resolves is a tracked fixture.
pub const CORPUS_ROOTS: [&str; 5] = [
    "satcomp2024",
    "satcomp2025",
    "smt-lib",
    "satlib",
    "precompile",
];

/// Whether `rel` names a file of an external corpus (as opposed to a
/// tracked fixture).
#[must_use]
pub fn is_external(rel: &str) -> bool {
    let root = rel.trim_start_matches('/').split('/').next().unwrap_or("");
    CORPUS_ROOTS.contains(&root)
}

/// How a load failed: the file is absent, or present but unreadable
/// (I/O error, a corrupt `.xz` stream, invalid UTF-8).
enum LoadError {
    Missing,
    Io(String),
}

fn load(rel: &str) -> Result<Vec<u8>, LoadError> {
    let Some(path) = resolve_existing(rel) else {
        return Err(LoadError::Missing);
    };
    let bytes =
        std::fs::read(&path).map_err(|e| LoadError::Io(format!("{}: {e}", path.display())))?;
    if path.extension().is_some_and(|e| e == "xz") {
        let mut cursor = &bytes[..];
        oxiarc_lzma::xz::decompress(&mut cursor)
            .map_err(|e| LoadError::Io(format!("{}: not a valid xz stream: {e}", path.display())))
    } else {
        Ok(bytes)
    }
}

/// An absent file: never a silent `None`.  An external corpus file fails
/// with the loud `[corpus-missing]` diagnosis; a tracked fixture can only
/// be missing in a broken checkout, and says so.
fn absent(rel: &str) -> ! {
    if !is_external(rel) {
        panic!(
            "[fixture-missing] {rel} is tracked in git, so this checkout is broken:\n  {}",
            corpus_path(rel).display()
        );
    }
    panic!("{}", missing_diagnosis(rel, &corpus_path(rel)))
}

fn skipped(rel: &str) -> Option<Vec<u8>> {
    eprintln!(
        "[corpus-skip] {rel}: not present in this (or the primary) checkout ({SKIP_ENV}=skip)"
    );
    None
}

/// Read a file's content as bytes, or `None` when absent (and skipping was
/// requested).  A `.xz` file is decompressed.
///
/// When the file is absent and skipping was *not* requested this panics
/// with the loud `[corpus-missing]` diagnosis (see [`read`]).
#[must_use]
pub fn read_bytes_opt(rel: &str) -> Option<Vec<u8>> {
    match load(rel) {
        Ok(bytes) => Some(bytes),
        Err(LoadError::Missing) if is_external(rel) && skip_requested() => skipped(rel),
        Err(LoadError::Missing) => absent(rel),
        Err(LoadError::Io(msg)) => panic!("[corpus-error] reading {rel}: {msg}"),
    }
}

/// Read a file's content as bytes, failing loudly (and actionably) when
/// absent.  A `.xz` file is decompressed.
///
/// # Panics
///
/// With a `[corpus-missing]` message when an external corpus file is not
/// present – including worktree detection and the exact symlink command to
/// fix it – unless `NIXIE_CORPUS_MISSING=skip`, in which case this still
/// panics: use [`read_or_skip!`] for the visible-skip form.
pub fn read_bytes(rel: &str) -> Vec<u8> {
    let Some(bytes) = read_bytes_opt(rel) else {
        absent(rel)
    };
    bytes
}

/// Read a file as text, or `None` when absent (and skipping was requested).
///
/// When the file is absent and skipping was *not* requested this panics
/// with the loud `[corpus-missing]` diagnosis (see [`read`]).
#[must_use]
pub fn read_opt(rel: &str) -> Option<String> {
    let bytes = read_bytes_opt(rel)?;
    Some(text_of(rel, bytes))
}

/// Read a file as UTF-8 text, failing loudly (and actionably) when absent.
/// A `.xz` file is decompressed first.
///
/// # Panics
///
/// With a `[corpus-missing]` message when the file is not present –
/// including worktree detection and the exact symlink command to fix it –
/// unless `NIXIE_CORPUS_MISSING=skip`, in which case this still panics:
/// use [`read_or_skip!`] for the visible-skip form.
pub fn read(rel: &str) -> String {
    text_of(rel, read_bytes(rel))
}

fn text_of(rel: &str, bytes: Vec<u8>) -> String {
    String::from_utf8(bytes)
        .unwrap_or_else(|e| panic!("[corpus-error] {rel} is not UTF-8 text: {e}"))
}

/// Path of a plain (uncompressed) file as a `String`, failing loudly when
/// absent (for parsers that take a path, e.g. `DimacsParser::parse_file`).
/// A `.xz` file has no plain path to hand out: read it with [`read`] and
/// parse from a reader.
///
/// # Panics
///
/// Same diagnosis as [`read`].
pub fn require_path(rel: &str) -> String {
    if let Some(path) = resolve_existing(rel) {
        return path.to_string_lossy().into_owned();
    }
    absent(rel)
}

/// Read a corpus file or visibly skip the current test.
///
/// Expands to an expression of type `String`: the file's content when
/// present; when absent, prints a `[corpus-skip]` note (only under
/// `NIXIE_CORPUS_MISSING=skip`) and `return`s from the enclosing test –
/// which must therefore return `()`.
#[macro_export]
macro_rules! read_or_skip {
    ($rel:expr) => {
        match $crate::read_opt($rel) {
            Some(text) => text,
            None => return,
        }
    };
}

/// The loud, actionable missing-file diagnosis.
fn missing_diagnosis(rel: &str, path: &Path) -> String {
    let root = repo_root();
    let mut msg = String::new();
    msg.push_str("[corpus-missing] external corpus file not present:\n  ");
    msg.push_str(&path.display().to_string());
    msg.push_str("\n\nThe SMT/SAT corpora (satcomp2024, satcomp2025, smt-lib, satlib) are\ngitignored external data; a linked worktree reads them through from\nits primary checkout automatically, so this file is missing in BOTH.\nWhere each corpus comes from, and how to fetch it, is documented once:\n  docs/CORPORA.md\n");
    if let Some(primary) = linked_worktree_primary(root) {
        let corpus_root = rel.split('/').next().unwrap_or(rel);
        msg.push_str(&format!(
            "\nThis checkout is a linked worktree; its primary checkout is:\n  {}\nThe corpus root `{corpus_root}` is missing here{}.\n\nFix (from the worktree root):\n  ln -s {}/{} {}/{}\n",
            primary.display(),
            if primary.join(corpus_root).is_dir() {
                " but present in the primary checkout"
            } else {
                " (and not present in the primary checkout either)"
            },
            primary.display(),
            corpus_root,
            root.display(),
            corpus_root,
        ));
    } else {
        msg.push_str("\nThis checkout is not a linked worktree; place the corpus root\n(satcomp2024/satcomp2025/smt-lib/satlib) at the workspace root, or run\nthe tests from the checkout that has the corpora on disk.\n");
    }
    msg.push_str(&format!(
        "\nTo run corpus-dependent tests without the corpora (each prints a\nvisible [corpus-skip] note and returns early), set:\n  {SKIP_ENV}=skip"
    ));
    msg
}

/// If `root` is a linked git worktree, resolve its primary checkout's
/// root directory (best effort; `None` when not a worktree or anything is
/// unexpected – diagnostics then fall back to the generic message).
fn linked_worktree_primary(root: &Path) -> Option<PathBuf> {
    let dot_git = root.join(".git");
    if !dot_git.is_file() {
        return None; // primary checkout (or not a git repo): no `.git` file
    }
    let git_link = std::fs::read_to_string(&dot_git).ok()?;
    let gitdir = git_link.strip_prefix("gitdir:")?.trim();
    let gitdir = Path::new(gitdir);
    // `<primary>/.git/worktrees/<name>/commondir` holds the common dir
    // (relative to gitdir), which is `<primary>/.git`.
    let common_raw = std::fs::read_to_string(gitdir.join("commondir")).ok()?;
    let common_raw = common_raw.trim();
    let common = if Path::new(common_raw).is_absolute() {
        PathBuf::from(common_raw)
    } else {
        gitdir.join(common_raw)
    };
    // Canonicalise away the `worktrees/<name>/../..` hops.
    let common = common.canonicalize().unwrap_or(common);
    common.parent().map(Path::to_path_buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIXTURE: &str = "nixie-testcorpus/tests/fixtures/hello.txt";
    const FIXTURE_XZ: &str = "nixie-testcorpus/tests/fixtures/hello.txt.xz";

    #[test]
    fn reads_present_file() {
        assert_eq!(read(FIXTURE).trim(), "corpus fixture");
        assert_eq!(
            read_opt(FIXTURE).map(|s| s.trim().to_string()).as_deref(),
            Some("corpus fixture")
        );
        assert!(require_path(FIXTURE).ends_with("hello.txt"));
    }

    #[test]
    fn reads_xz_compressed_file_transparently() {
        // `hello.txt.xz` is `xz -9` of `hello.txt`; the loader hands back
        // the content, so a fixture can be stored compressed.
        assert_eq!(read(FIXTURE_XZ).trim(), "corpus fixture");
        assert_eq!(read_bytes(FIXTURE_XZ), read_bytes(FIXTURE));
        assert!(require_path(FIXTURE_XZ).ends_with("hello.txt.xz"));
    }

    #[test]
    fn external_and_tracked_paths_are_told_apart() {
        assert!(is_external("smt-lib/non-incremental/QF_LIA/x.smt2"));
        assert!(is_external("/satcomp2024/bench/x.cnf"));
        assert!(!is_external("nixie-sat/tests/fixtures/x.cnf.xz"));
        assert!(!is_external("hello.txt"));
    }

    #[test]
    fn missing_tracked_fixture_names_a_broken_checkout() {
        let result = std::panic::catch_unwind(|| read("nixie-sat/tests/fixtures/nope.cnf.xz"));
        let msg = match result {
            Err(payload) => payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default(),
            Ok(_) => panic!("read() must panic on a missing fixture"),
        };
        assert!(msg.contains("[fixture-missing]"), "message: {msg}");
        assert!(msg.contains("tracked in git"), "message: {msg}");
    }

    #[test]
    fn missing_file_panics_with_actionable_diagnosis() {
        let result = std::panic::catch_unwind(|| read("smt-lib/definitely/not/here.smt2"));
        let msg = match result {
            Err(payload) => payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default(),
            Ok(_) => panic!("read() must panic on a missing corpus file"),
        };
        assert!(msg.contains("[corpus-missing]"), "message: {msg}");
        assert!(msg.contains("NIXIE_CORPUS_MISSING=skip"), "message: {msg}");
        assert!(
            msg.contains("worktree") || msg.contains("workspace root"),
            "message: {msg}"
        );
    }

    #[test]
    fn missing_path_require_panics_loudly() {
        let result = std::panic::catch_unwind(|| require_path("satcomp2024/nope.cnf"));
        assert!(result.is_err(), "require_path() must panic on missing file");
    }

    #[test]
    fn corpus_path_is_root_relative() {
        let p = corpus_path("satcomp2024/bench/x.cnf");
        assert!(p.starts_with(repo_root()));
        assert!(p.ends_with("satcomp2024/bench/x.cnf"));
    }

    #[test]
    fn skip_env_not_set_in_tests() {
        // nextest runs each test in its own process, so asserting the
        // *unset* default here also documents the default policy.
        assert!(!skip_requested());
    }

    #[test]
    fn read_or_skip_macro_yields_content() {
        // In-process: with the file present the macro is just read().
        let text: String = read_or_skip!(FIXTURE);
        assert_eq!(text.trim(), "corpus fixture");
    }
}
