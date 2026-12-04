//! UNSAT core extraction and minimization
//!
//! This module provides functionality for extracting and minimizing UNSAT cores,
//! which are minimal subsets of assertions that are still unsatisfiable.

use std::io::Write;

/// Generate proof tree in DOT format for GraphViz
pub fn generate_proof_dot<W: Write>(proof: &str, mut writer: W) -> Result<(), String> {
    writeln!(writer, "digraph proof {{")
        .map_err(|e| format!("Failed to write DOT header: {}", e))?;
    writeln!(writer, "  rankdir=TB;").map_err(|e| format!("Failed to write rankdir: {}", e))?;
    writeln!(writer, "  node [shape=box, style=rounded];")
        .map_err(|e| format!("Failed to write node style: {}", e))?;

    // Parse proof and generate nodes/edges
    // This is a simplified implementation
    let mut node_id = 0;
    let mut node_stack: Vec<usize> = Vec::new();

    for line in proof.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with(';') {
            continue;
        }

        // Detect proof steps
        if trimmed.contains("step") || trimmed.contains("assume") {
            let label = if trimmed.len() > 50 {
                format!("{}...", &trimmed[..47])
            } else {
                trimmed.to_string()
            };

            writeln!(
                writer,
                "  n{} [label=\"{}\"];",
                node_id,
                label.replace('"', "\\\"")
            )
            .map_err(|e| format!("Failed to write node: {}", e))?;

            // Create edge from parent if there is one
            if let Some(&parent_id) = node_stack.last() {
                writeln!(writer, "  n{} -> n{};", parent_id, node_id)
                    .map_err(|e| format!("Failed to write edge: {}", e))?;
            }

            if trimmed.contains('(') && !trimmed.contains(')') {
                // Opening a new scope
                node_stack.push(node_id);
            } else if trimmed.contains(')') && !trimmed.contains('(') {
                // Closing a scope
                node_stack.pop();
            }

            node_id += 1;
        }
    }

    writeln!(writer, "}}").map_err(|e| format!("Failed to write DOT footer: {}", e))?;

    Ok(())
}

#[cfg(test)]
mod tests;
