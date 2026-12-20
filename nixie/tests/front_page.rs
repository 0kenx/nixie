//! The README's first sentence, held to the tree (issue #253).
//!
//! > A satisfiability-modulo-theories (SMT) solver written in pure Rust:
//! > every library crate has no C, C++ or Fortran dependency, no FFI and no
//! > linked solver.
//!
//! Nothing counted before this test: the claim was true, and nothing would
//! have said so had a crate with a `build.rs` that calls `cc` joined the
//! solver's graph.  Two halves:
//!
//! 1. **The graph.**  `cargo tree` of the `nixie` crate, every feature,
//!    normal and build edges: no package may be one of the crates that
//!    compile or bind native code.  The README goes on to name the C the
//!    workspace does compile – the allocators of its two binaries (mimalloc)
//!    and the `nixie` binary's profiling feature (pprof) – so in the whole
//!    workspace's graph those crates may appear only under those.
//! 2. **The binary.**  This test's own executable links the library stack;
//!    its dynamic section may need the C library, the math library and the
//!    GCC runtime, and nothing else – a linked solver, a C++ or a Fortran
//!    runtime would be a `NEEDED` entry.  The dynamic string table is read
//!    too, for the names those runtimes export.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The crates that compile or bind native code.
const NATIVE_CODE_CRATES: &[&str] = &["cc", "cmake", "bindgen", "nasm", "pkg-config"];

/// The packages the README names as the workspace's C, and what depends on
/// them: a native-code crate may appear in the workspace's graph only with
/// every dependent of its inversion in this set.
const THE_BINARIES_C: &[&str] = &[
    "mimalloc",
    "mimalloc-sys",
    "libmimalloc-sys",
    "pprof",
    "findshlibs",
    "nixie-cli",
    "nixie-tla-check",
];

/// What an executable of the library stack may need beyond the loader.
const SYSTEM_LIBRARIES: &[&str] = &["libc.so.6", "libm.so.6", "libgcc_s.so.1"];

/// Names no system library exports: the C++ and Fortran runtimes, and the
/// solvers a wrapper would link.  (`__cxa_atexit` and `__cxa_finalize` are
/// the C library's and are not listed.)
const FOREIGN_RUNTIMES: &[&str] = &[
    "__cxa_throw",
    "__cxa_begin_catch",
    "__cxa_allocate_exception",
    "__gfortran",
    "_gfortran",
    "_ZNSt", // libstdc++'s `std::` namespace, legacy mangling
    "_ZNKSt",
    "z3_",
    "clang_",
    "LLVM",
    "sqlite3_",
    "SSL_",
    "CRYPTO_",
];

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the crate sits in the workspace")
        .to_path_buf()
}

/// Every package of a `cargo tree`, as `name` without its version.
fn packages(args: &[&str]) -> Vec<String> {
    let out = Command::new("cargo")
        .current_dir(workspace_root())
        .args(["tree", "--prefix", "none", "--no-dedupe"])
        .args(args)
        .output()
        .expect("cargo is on PATH where the tests run");
    assert!(
        out.status.success(),
        "cargo tree {} failed:\n{}",
        args.join(" "),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| line.trim_end_matches(" (*)").trim())
        .filter_map(|line| line.split_once(' ').map(|(name, _)| name.to_string()))
        .collect()
}

#[test]
fn the_solver_graph_compiles_no_native_code() {
    let graph = packages(&["-p", "nixie", "--all-features", "-e", "normal,build"]);
    let native: Vec<&str> = NATIVE_CODE_CRATES
        .iter()
        .copied()
        .filter(|crate_name| graph.iter().any(|p| p == crate_name))
        .collect();
    assert!(
        native.is_empty(),
        "the README says the solver has no C, C++ or Fortran dependency; its graph names {native:?}"
    );
}

#[test]
fn the_workspace_compiles_c_only_where_the_readme_says() {
    let graph = packages(&["--workspace", "--all-features", "-e", "normal,build"]);
    for crate_name in NATIVE_CODE_CRATES {
        if !graph.iter().any(|p| p == crate_name) {
            continue;
        }
        // The crate is in the graph: every package that depends on it,
        // transitively, must be one of the README's two.
        let dependents = packages(&[
            "--workspace",
            "--all-features",
            "-e",
            "normal,build",
            "-i",
            crate_name,
        ]);
        let unnamed: Vec<String> = dependents
            .into_iter()
            .filter(|p| p != crate_name && !THE_BINARIES_C.contains(&p.as_str()))
            .collect();
        assert!(
            unnamed.is_empty(),
            "`{crate_name}` is in the workspace's graph under {unnamed:?}: the README \
             names only the binaries' allocator and profiling feature as the C it compiles"
        );
    }
}

// ======== the dynamic section of the running executable ========

struct Dynamic {
    needed: Vec<String>,
    strings: Vec<u8>,
}

/// Read an ELF64 executable's `DT_NEEDED` entries and its dynamic string
/// table.  `None` for a file that is not ELF64.
fn elf_dynamic(bytes: &[u8]) -> Option<Dynamic> {
    if bytes.get(..4)? != b"\x7fELF" || *bytes.get(4)? != 2 || *bytes.get(5)? != 1 {
        return None;
    }
    let u16_at = |at: usize| Some(u16::from_le_bytes(bytes.get(at..at + 2)?.try_into().ok()?));
    let u32_at = |at: usize| Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?));
    let u64_at = |at: usize| Some(u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?));
    let phoff = u64_at(0x20)? as usize;
    let phentsize = u16_at(0x36)? as usize;
    let phnum = u16_at(0x38)? as usize;
    let mut loads: Vec<(usize, usize, usize)> = Vec::new(); // vaddr, offset, filesz
    let mut dynamic: Option<(usize, usize)> = None; // offset, filesz
    for index in 0..phnum {
        let at = phoff + index * phentsize;
        let kind = u32_at(at)?;
        match kind {
            1 => loads.push((
                u64_at(at + 0x10)? as usize,
                u64_at(at + 0x08)? as usize,
                u64_at(at + 0x20)? as usize,
            )),
            2 => dynamic = Some((u64_at(at + 0x08)? as usize, u64_at(at + 0x20)? as usize)),
            _ => {}
        }
    }
    let to_offset = |vaddr: usize| -> Option<usize> {
        let (start, offset, _filesz) = *loads
            .iter()
            .find(|(start, _, filesz)| vaddr >= *start && vaddr < *start + *filesz)?;
        Some(offset + vaddr - start)
    };
    let (offset, filesz) = dynamic?;
    let mut needed = Vec::new();
    let mut strtab: Option<usize> = None;
    let mut strsz = 0usize;
    let entries = bytes.get(offset..offset + filesz)?;
    for entry in entries.as_chunks::<16>().0 {
        let tag = i64::from_le_bytes(entry[0..8].try_into().ok()?);
        let value = u64::from_le_bytes(entry[8..16].try_into().ok()?);
        match tag {
            0 => break,
            1 => needed.push(value as usize),
            5 => strtab = Some(value as usize),
            10 => strsz = value as usize,
            _ => {}
        }
    }
    let strings = bytes
        .get(to_offset(strtab?)?..to_offset(strtab?)? + strsz)?
        .to_vec();
    let c_string = |at: usize| -> Option<String> {
        let rest = strings.get(at..)?;
        let end = rest.iter().position(|&b| b == 0)?;
        Some(String::from_utf8_lossy(&rest[..end]).into_owned())
    };
    Some(Dynamic {
        needed: needed
            .into_iter()
            .map(c_string)
            .collect::<Option<Vec<_>>>()?,
        strings,
    })
}

#[test]
fn the_library_stack_links_only_the_system_libraries() {
    let executable = std::env::current_exe().expect("this test's executable");
    let bytes = std::fs::read(&executable).expect("read the executable");
    let Some(dynamic) = elf_dynamic(&bytes) else {
        // Not an ELF64 executable (macOS, Windows, wasm): this half has no
        // input here.  It is said aloud, and the graph half still ran.
        eprintln!(
            "front-page: {} is not an ELF64 executable; the dynamic-section check did not run",
            executable.display()
        );
        return;
    };
    // A dynamically linked executable on Linux always needs the C library:
    // its absence here would mean the section was misread, not that the
    // binary is purer than promised.
    assert!(
        dynamic.needed.iter().any(|lib| lib.starts_with("libc.")),
        "the dynamic section lists no C library: {:?}",
        dynamic.needed
    );
    let foreign: Vec<&str> = dynamic
        .needed
        .iter()
        .map(String::as_str)
        .filter(|lib| !SYSTEM_LIBRARIES.contains(lib) && !lib.starts_with("ld-linux"))
        .collect();
    assert!(
        foreign.is_empty(),
        "the README says no linked solver and no FFI; the binary needs {foreign:?}"
    );
    let runtime: Vec<&str> = FOREIGN_RUNTIMES
        .iter()
        .copied()
        .filter(|name| {
            dynamic
                .strings
                .windows(name.len())
                .any(|w| w == name.as_bytes())
        })
        .collect();
    assert!(
        runtime.is_empty(),
        "a foreign runtime is named in the dynamic string table: {runtime:?}"
    );
}
