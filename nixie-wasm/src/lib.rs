//! Nixie WASM - WebAssembly bindings for Nixie SMT Solver
//!
//! Provides JavaScript/TypeScript bindings for running Nixie in the browser.

#![forbid(unsafe_code)]
#![warn(missing_docs)]

mod async_utils;
mod pool;
mod string_utils;

pub mod js_api;
pub mod lazy_loader;
pub mod module_registry;
pub mod optimize;

use nixie_solver::Context;
use std::fmt;
use wasm_bindgen::prelude::*;

/// Error types for WASM API
#[wasm_bindgen]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WasmErrorKind {
    /// Parse error in SMT-LIB2 script
    ParseError,
    /// Invalid sort name
    InvalidSort,
    /// No model available (check-sat not called or result was unsat)
    NoModel,
    /// No unsat core available
    NoUnsatCore,
    /// No proof available
    NoProof,
    /// Solver is in an invalid state for this operation
    InvalidState,
    /// Invalid input or argument
    InvalidInput,
    /// Operation not supported
    NotSupported,
    /// Unknown error
    Unknown,
}

impl fmt::Display for WasmErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ParseError => write!(f, "ParseError"),
            Self::InvalidSort => write!(f, "InvalidSort"),
            Self::NoModel => write!(f, "NoModel"),
            Self::NoUnsatCore => write!(f, "NoUnsatCore"),
            Self::NoProof => write!(f, "NoProof"),
            Self::InvalidState => write!(f, "InvalidState"),
            Self::InvalidInput => write!(f, "InvalidInput"),
            Self::NotSupported => write!(f, "NotSupported"),
            Self::Unknown => write!(f, "Unknown"),
        }
    }
}

/// Error type for WASM operations
#[derive(Debug, Clone)]
pub struct WasmError {
    kind: WasmErrorKind,
    message: String,
}

impl WasmError {
    /// Create a new error
    pub fn new(kind: WasmErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }

    /// Get error kind
    pub fn kind(&self) -> WasmErrorKind {
        self.kind
    }

    /// Get error message
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for WasmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind, self.message)
    }
}

impl From<WasmError> for JsValue {
    fn from(err: WasmError) -> Self {
        let obj = js_sys::Object::new();
        let _ = js_sys::Reflect::set(&obj, &"kind".into(), &err.kind.to_string().into());
        let _ = js_sys::Reflect::set(&obj, &"message".into(), &err.message.into());
        obj.into()
    }
}

/// WASM-accessible SMT solver
///
/// This is the main interface for using Nixie from JavaScript/TypeScript.
/// It provides a high-level API for SMT solving operations.
///
/// # Example (JavaScript)
///
/// ```javascript
/// const solver = new WasmSolver();
/// solver.setLogic("QF_LIA");
/// solver.declareConst("x", "Int");
/// solver.assertFormula("(> x 0)");
/// const result = solver.checkSat(); // "sat"
/// const model = solver.getModel();
/// console.log(model.x.value); // prints the value of x
/// ```
#[wasm_bindgen]
pub struct WasmSolver {
    ctx: Context,
    /// Last check-sat result
    last_result: Option<String>,
    /// Cancellation flag
    cancelled: bool,
}

impl Default for WasmSolver {
    fn default() -> Self {
        Self::new()
    }
}

/// Initialize panic hook for better error messages in WASM
///
/// This function is automatically called when the WASM module is loaded.
/// It configures better error messages for panics that occur in the WASM code.
#[wasm_bindgen(start)]
pub fn init() {
    console_error_panic_hook::set_once();
}

/// Get the version of Nixie WASM
///
/// Returns the current version string of the Nixie WASM library.
///
/// # Returns
///
/// A version string in semver format (e.g., "0.2.3")
///
/// # Example (JavaScript)
///
/// ```javascript
/// import { version } from '@0kenx/nixie';
/// console.log(`Nixie WASM version: ${version()}`);
/// ```
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

#[cfg(all(test, target_arch = "wasm32"))]
mod tests;
