//! # Error Handling Example
//!
//! This example demonstrates Nixie's error handling system.
//! It covers:
//! - Error types and variants
//! - Result handling
//! - Parse errors
//! - Source locations
//! - Statistics for debugging
//!
//! ## Error Handling Philosophy
//! - Errors are values (Result<T, E>)
//! - Rich context for debugging
//!
//! ## See Also
//! - [`NixieError`](nixie_core::error::NixieError) for error types

use nixie_core::ast::TermManager;
use nixie_core::error::{NixieError, Result, SourceLocation, SourceSpan};
use nixie_core::smtlib::parse_script;
use nixie_core::statistics::Statistics;

fn main() {
    println!("=== Nixie Core: Error Handling ===\n");

    // ======== Example 1: Basic Error Types ========
    println!("--- Example 1: NixieError Variants ---");

    // Create different error types
    let parse_err = NixieError::ParseError {
        position: 10,
        message: "Unexpected token ')'".to_string(),
    };
    let type_err = NixieError::SortMismatchSimple {
        expected: "Int".to_string(),
        found: "Bool".to_string(),
    };
    let unsupported_err = NixieError::Unsupported("Non-linear arithmetic".to_string());
    let internal_err = NixieError::Internal("Unexpected state".to_string());

    println!("Parse error: {}", parse_err);
    println!("Type error: {}", type_err);
    println!("Unsupported: {}", unsupported_err);
    println!("Internal error: {}", internal_err);

    // ======== Example 2: Parse Error Handling ========
    println!("\n--- Example 2: Parse Error Handling ---");

    let mut tm = TermManager::new();
    let malformed = "(assert (and x))"; // Missing second argument

    match parse_script(malformed, &mut tm) {
        Ok(_) => println!("Unexpected success"),
        Err(e) => {
            println!("Parse error detected:");
            println!("  Error: {}", e);
        }
    }

    // ======== Example 3: Result Type Usage ========
    println!("\n--- Example 3: Result Type Usage ---");

    fn safe_divide(a: i32, b: i32) -> Result<i32> {
        if b == 0 {
            Err(NixieError::Internal("Division by zero".to_string()))
        } else {
            Ok(a / b)
        }
    }

    match safe_divide(10, 2) {
        Ok(result) => println!("10 / 2 = {}", result),
        Err(e) => println!("Error: {}", e),
    }

    match safe_divide(10, 0) {
        Ok(result) => println!("10 / 0 = {}", result),
        Err(e) => println!("10 / 0 = Error: {}", e),
    }

    // ======== Example 4: Error Propagation ========
    println!("\n--- Example 4: Error Propagation ---");

    fn inner_operation() -> Result<i32> {
        Err(NixieError::Internal("Inner failure".to_string()))
    }

    fn outer_operation() -> Result<i32> {
        let value = inner_operation()?; // ? propagates the error
        Ok(value * 2)
    }

    match outer_operation() {
        Ok(v) => println!("Success: {}", v),
        Err(e) => {
            println!("Error propagated from inner operation:");
            println!("  {}", e);
        }
    }

    // ======== Example 5: Valid Parsing ========
    println!("\n--- Example 5: Successful Parsing ---");

    let valid_input = r#"
        (set-logic QF_LIA)
        (declare-const x Int)
        (assert (>= x 0))
        (check-sat)
    "#;

    let mut tm2 = TermManager::new();
    match parse_script(valid_input, &mut tm2) {
        Ok(commands) => {
            println!("Parsed {} commands successfully:", commands.len());
            for (i, cmd) in commands.iter().enumerate() {
                println!("  {}: {:?}", i + 1, cmd);
            }
        }
        Err(e) => {
            println!("Parse error: {}", e);
        }
    }

    // ======== Example 6: Custom Error Handling ========
    println!("\n--- Example 6: Custom Error Handling ---");

    #[derive(Debug)]
    enum CustomError {
        InvalidConfiguration(String),
        OutOfRange(String),
    }

    impl std::fmt::Display for CustomError {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            match self {
                CustomError::InvalidConfiguration(msg) => {
                    write!(f, "Invalid configuration: {}", msg)
                }
                CustomError::OutOfRange(msg) => {
                    write!(f, "Out of range: {}", msg)
                }
            }
        }
    }

    impl std::error::Error for CustomError {}

    fn check_value(value: i32) -> std::result::Result<(), CustomError> {
        if value < 0 {
            Err(CustomError::InvalidConfiguration(
                "Value must be non-negative".to_string(),
            ))
        } else if value > 100 {
            Err(CustomError::OutOfRange("Value must be <= 100".to_string()))
        } else {
            Ok(())
        }
    }

    match check_value(-5) {
        Ok(()) => println!("Value OK"),
        Err(e) => println!("Error: {}", e),
    }

    match check_value(150) {
        Ok(()) => println!("Value OK"),
        Err(e) => println!("Error: {}", e),
    }

    match check_value(50) {
        Ok(()) => println!("Value 50 is OK"),
        Err(e) => println!("Error: {}", e),
    }

    // ======== Example 7: Source Location ========
    println!("\n--- Example 7: Source Location ---");

    let loc1 = SourceLocation::new(5, 12, 50);
    let loc2 = SourceLocation::new(5, 20, 58);
    let span = SourceSpan::new(loc1, loc2);

    println!("Source location: {}", loc1);
    println!("Source span: {}", span);

    // ======== Example 8: Statistics Tracking ========
    println!("\n--- Example 8: Statistics for Debugging ---");

    let mut stats = Statistics::new();

    // Simulate solver activity
    for _ in 0..50 {
        stats.inc_decisions();
        stats.inc_propagations();
        if stats.decisions.is_multiple_of(5) {
            stats.inc_conflicts();
        }
    }

    println!("Statistics after simulation:");
    println!("  Decisions: {}", stats.decisions);
    println!("  Propagations: {}", stats.propagations);
    println!("  Conflicts: {}", stats.conflicts);
    println!(
        "  Conflict ratio: {:.2}%",
        (stats.conflicts as f64 / stats.decisions as f64) * 100.0
    );

    println!("\n=== Example Complete ===");
    println!("\nKey Takeaways:");
    println!("  1. Use Result<T, E> for all fallible operations");
    println!("  2. NixieError provides specific error variants");
    println!("  3. Statistics show where a search spends its work");
    println!("  5. Error propagation with ? operator is idiomatic");
    println!("  6. Custom errors implement std::error::Error trait");
}
