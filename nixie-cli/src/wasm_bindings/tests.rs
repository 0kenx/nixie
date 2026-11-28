//! `tests`: tests for `wasm_bindings`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_generate_typescript_types() {
    let types = generate_typescript_types();
    assert!(types.contains("export class WasmSolver"));
    assert!(types.contains("export enum WasmErrorKind"));
    assert!(types.contains("checkSat(): SatResult"));
}

#[test]
fn test_get_all_examples() {
    let examples = get_all_examples();
    assert!(!examples.is_empty());
    assert!(examples.iter().any(|(name, _)| *name == "basic.mjs"));
}

#[test]
fn test_write_typescript_types() {
    let path = std::env::temp_dir().join(format!("nixie_test_types_{}.d.ts", std::process::id()));
    let result = write_typescript_types(&path);
    assert!(result.is_ok());

    let contents = fs::read_to_string(&path).expect("test operation should succeed");
    assert!(contents.contains("WasmSolver"));

    let _ = fs::remove_file(&path);
}

#[test]
fn test_write_examples() {
    let dir = std::env::temp_dir().join(format!("nixie_test_examples_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);

    let result = write_examples(&dir);
    assert!(result.is_ok());

    assert!(dir.join("basic.mjs").exists());
    assert!(dir.join("incremental.mjs").exists());
    assert!(dir.join("error_handling.ts").exists());
    assert!(dir.join("bitvectors.mjs").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_format_wasm_help() {
    let help = format_wasm_help();
    assert!(help.contains("npm install @0kenx/nixie"));
    assert!(help.contains("WasmSolver"));
}
