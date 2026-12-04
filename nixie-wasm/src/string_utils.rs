//! Optimized string handling for WASM
//!
//! This module provides efficient string conversion between JavaScript and Rust
//! using TextEncoder/TextDecoder patterns and zero-copy techniques where possible.

/// Join a vector of strings efficiently
///
/// This is optimized for the common case of joining SMT-LIB2 output lines.
pub fn join_strings(strings: &[String], separator: &str) -> String {
    if strings.is_empty() {
        return String::new();
    }

    if strings.len() == 1 {
        return strings[0].clone();
    }

    // Pre-calculate capacity to avoid reallocations
    let total_len: usize = strings.iter().map(|s| s.len()).sum();
    let sep_len = separator.len() * (strings.len() - 1);
    let capacity = total_len + sep_len;

    let mut result = String::with_capacity(capacity);

    for (i, s) in strings.iter().enumerate() {
        if i > 0 {
            result.push_str(separator);
        }
        result.push_str(s);
    }

    result
}

/// Join a vector of strings with newlines
///
/// This is a common operation when building SMT-LIB2 output.
#[inline]
pub fn join_lines(strings: &[String]) -> String {
    join_strings(strings, "\n")
}

/// Trim whitespace efficiently
///
/// This is a simple wrapper but helps document intent.
#[inline]
pub fn trim(s: &str) -> &str {
    s.trim()
}

/// Check if a string is effectively empty (empty or all whitespace)
#[inline]
pub fn is_effectively_empty(s: &str) -> bool {
    trim(s).is_empty()
}

#[cfg(test)]
mod tests;
