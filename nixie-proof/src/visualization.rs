//! Proof visualization utilities.
//!
//! This module provides tools for visualizing proof trees in various formats,
//! including DOT (Graphviz), ASCII art, and structured text.
//!
//! # Cost of each format
//!
//! Every renderer here walks the proof with an explicit heap stack, so none
//! of them is bounded by the call stack. What they differ in is how many bytes
//! they emit and how much each pending work item retains, as a function of the
//! proof's depth `d`:
//!
//! | Format | Output bytes | Retained per pending frame |
//! |---|---|---|
//! | [`VisualizationFormat::Dot`] | Theta(nodes + edges) | O(1) |
//! | [`VisualizationFormat::IndentedText`] | Theta(d^2) | O(1) |
//! | [`VisualizationFormat::Json`] | Theta(d^2) | O(1) |
//! | [`VisualizationFormat::AsciiTree`] | Theta(d^2) | O(d) |
//!
//! The right-hand column is per *frame*; the live heap is that times the stack
//! height. Three of the walks stack one frame per node whose turn has not come
//! yet, so their height is the number of un-rendered siblings along the current
//! path – Theta(1) on a chain, Theta(d) on a binary tree of depth `d`, O(nodes)
//! in general. [`VisualizationFormat::Json`] also stacks the closing `}` and
//! `]` of every ancestor still open, so its height is Theta(d) in every shape.
//!
//! `AsciiTree` is the one format whose live heap is superlinear in the depth:
//! on a branching proof it holds Theta(d) frames each owning its own O(d)
//! prefix, i.e. Theta(d^2) live. The other three hold O(1) per frame in every
//! shape, so `Json` is Theta(d) live and the other two are O(nodes).
//!
//! The quadratic *output* of the three tree formats is inherent to
//! indent-by-depth rendering: a node `d` levels down prefixes every line it
//! emits with `2*d` characters. That is output volume only – a caller
//! streaming to a file or a pipe never holds it – and the only way to bound it
//! is to cap the indent, which changes the rendered format. The cost is
//! documented here rather than silently changed.
//!
//! `AsciiTree`'s extra live cost is not a plain indent and cannot be
//! reconstructed from the depth: its prefix records, for each ancestor,
//! whether that ancestor was a last child (`" "` vs `"\u{2502}"`), so each
//! stacked frame owns its own grown copy. `Json` used to be quadratic-live for
//! a different and avoidable reason – its delimiters were pre-rendered
//! `String`s stacked below the child, which made even a *chain* quadratic; see
//! the `JsonFrame` enum below.
//!
//! [`VisualizationFormat::Dot`] additionally keeps a `visited` set of every
//! node it has emitted, so it is Theta(nodes) live regardless of shape – that
//! set is what lets it render the DAG once instead of re-expanding it.
//!
//! On a heavily *shared* DAG the three tree formats repeat each shared premise
//! once per path reaching it, which is exponential in the worst case.
//! [`VisualizationFormat::Dot`] renders the DAG itself and does not.

use crate::proof::{Proof, ProofNode, ProofNodeId, ProofStep};
use std::collections::HashSet;
use std::fmt::Write as FmtWrite;
use std::io::{self, Write};

/// Visualization format for proofs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisualizationFormat {
    /// DOT format for Graphviz.
    Dot,
    /// ASCII tree format.
    AsciiTree,
    /// Indented text format.
    IndentedText,
    /// JSON format.
    Json,
}

/// A structural delimiter line emitted by the iterative JSON writer.
///
/// Only the delimiter *token* is stored; the indentation is rendered at pop
/// time from the frame's indent level (see [`JsonFrame::Delim`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum JsonDelim {
    /// `[`-array terminator closing a `"premises"` list.
    CloseBracket,
    /// Premise object terminator followed by another premise.
    CloseBraceComma,
    /// Premise object terminator for the last premise in a list.
    CloseBrace,
    /// Premise object opener.
    OpenBrace,
}

impl JsonDelim {
    /// The delimiter token, without any indentation.
    fn token(self) -> &'static str {
        match self {
            Self::CloseBracket => "]",
            Self::CloseBraceComma => "},",
            Self::CloseBrace => "}",
            Self::OpenBrace => "{",
        }
    }
}

/// Work item for the iterative JSON writer.
///
/// Every variant is `Copy` and fixed-size on purpose: a frame must not own an
/// indent-bearing `String`. The delimiters used to be materialized eagerly
/// with the full indent baked in and pushed *below* the child frame, so a
/// chain of depth d kept three O(d)-length strings alive per ancestor level –
/// Theta(d^2) live heap (~14 GB at depth 60,000), which no output sink could
/// avoid. Storing `(indent, kind)` makes the retained stack Theta(d).
#[derive(Debug, Clone, Copy)]
enum JsonFrame {
    /// Render the node's object body at the given indent/depth.
    Node {
        /// Node to render.
        id: ProofNodeId,
        /// Indentation level for the node's keys.
        indent: usize,
        /// Distance from the visualization root (for `max_depth`).
        depth: usize,
    },
    /// Emit a structural line (brace, bracket, separator) at `indent`.
    Delim {
        /// Indentation level for the delimiter token.
        indent: usize,
        /// Which delimiter to emit.
        kind: JsonDelim,
    },
}

/// A `JsonFrame` that owned a `String` would reintroduce the Theta(depth^2)
/// live heap described above, and an owned field is exactly what makes a frame
/// need dropping. Pinned here so the regression cannot compile.
const _: () = assert!(!std::mem::needs_drop::<JsonFrame>());

/// Proof visualizer.
#[derive(Debug)]
pub struct ProofVisualizer {
    /// Maximum depth to visualize (None = unlimited).
    max_depth: Option<usize>,
    /// Whether to show node IDs.
    show_ids: bool,
    /// Whether to show full conclusions (or truncate).
    show_full_conclusions: bool,
    /// Maximum conclusion length (if not showing full).
    max_conclusion_length: usize,
}

impl ProofVisualizer {
    /// Create a new proof visualizer with default settings.
    #[must_use]
    pub fn new() -> Self {
        Self {
            max_depth: None,
            show_ids: true,
            show_full_conclusions: false,
            max_conclusion_length: 40,
        }
    }

    /// Set the maximum depth to visualize.
    pub fn with_max_depth(mut self, depth: usize) -> Self {
        self.max_depth = Some(depth);
        self
    }

    /// Set whether to show node IDs.
    pub fn with_show_ids(mut self, show: bool) -> Self {
        self.show_ids = show;
        self
    }

    /// Set whether to show full conclusions.
    pub fn with_full_conclusions(mut self, show: bool) -> Self {
        self.show_full_conclusions = show;
        self
    }

    /// Visualize a proof in the specified format.
    pub fn visualize<W: Write>(
        &self,
        proof: &Proof,
        format: VisualizationFormat,
        writer: &mut W,
    ) -> io::Result<()> {
        match format {
            VisualizationFormat::Dot => self.visualize_dot(proof, writer),
            VisualizationFormat::AsciiTree => self.visualize_ascii_tree(proof, writer),
            VisualizationFormat::IndentedText => self.visualize_indented(proof, writer),
            VisualizationFormat::Json => self.visualize_json(proof, writer),
        }
    }

    /// Visualize proof as DOT format for Graphviz.
    fn visualize_dot<W: Write>(&self, proof: &Proof, writer: &mut W) -> io::Result<()> {
        writeln!(writer, "digraph Proof {{")?;
        writeln!(writer, "  rankdir=BT;")?;
        writeln!(writer, "  node [shape=box];")?;

        // Write nodes
        let mut visited = HashSet::new();
        if let Some(root) = proof.root() {
            self.write_dot_nodes(proof, root, writer, &mut visited, 0)?;
        }

        writeln!(writer, "}}")?;
        Ok(())
    }

    /// Emit the DOT node/edge lines for the sub-DAG rooted at `node_id`.
    ///
    /// Iterative (explicit heap stack): proof DAGs are routinely far deeper than
    /// the call stack can accommodate, and the `max_depth` cap is `None` by
    /// default so it cannot be relied on as a bound.
    fn write_dot_nodes<W: Write>(
        &self,
        proof: &Proof,
        node_id: ProofNodeId,
        writer: &mut W,
        visited: &mut HashSet<ProofNodeId>,
        depth: usize,
    ) -> io::Result<()> {
        // (node, node it is a premise of, depth)
        let mut stack: Vec<(ProofNodeId, Option<ProofNodeId>, usize)> =
            vec![(node_id, None, depth)];

        while let Some((current, parent, current_depth)) = stack.pop() {
            // The edge is written before the child is expanded, and regardless
            // of whether the child turns out to be already-visited or capped.
            if let Some(parent_id) = parent {
                writeln!(writer, "  {} -> {};", current.0, parent_id.0)?;
            }

            if visited.contains(&current) {
                continue;
            }
            if let Some(max_depth) = self.max_depth
                && current_depth >= max_depth
            {
                continue;
            }

            visited.insert(current);

            let Some(node) = proof.get_node(current) else {
                continue;
            };

            let label = escape_dot_label(&self.format_node_label(node));
            let color = match &node.step {
                ProofStep::Axiom { .. } => "lightblue",
                ProofStep::Inference { .. } => "lightgreen",
            };

            writeln!(
                writer,
                "  {} [label=\"{}\", fillcolor={}, style=filled];",
                current.0, label, color
            )?;

            // Write edges to premises, leftmost first (hence reversed pushes)
            if let ProofStep::Inference { premises, .. } = &node.step {
                stack.extend(
                    premises
                        .iter()
                        .rev()
                        .map(|&premise_id| (premise_id, Some(current), current_depth + 1)),
                );
            }
        }

        Ok(())
    }

    /// Visualize proof as ASCII tree.
    ///
    /// This is a *tree* rendering: a premise shared by several inferences is
    /// printed once under each of them, exactly as the recursive version did.
    /// On a heavily shared proof DAG that output is exponentially large – use
    /// [`VisualizationFormat::Dot`], which renders the DAG itself, instead.
    fn visualize_ascii_tree<W: Write>(&self, proof: &Proof, writer: &mut W) -> io::Result<()> {
        if let Some(root) = proof.root() {
            self.write_ascii_node(proof, root, writer, String::new(), true, 0)?;
        }
        Ok(())
    }

    /// Iterative (explicit heap stack) ASCII-tree rendering.
    fn write_ascii_node<W: Write>(
        &self,
        proof: &Proof,
        node_id: ProofNodeId,
        writer: &mut W,
        prefix: String,
        is_last: bool,
        depth: usize,
    ) -> io::Result<()> {
        // (node, prefix for that node's own line, is_last, depth)
        let mut stack: Vec<(ProofNodeId, String, bool, usize)> =
            vec![(node_id, prefix, is_last, depth)];

        while let Some((current, current_prefix, current_is_last, current_depth)) = stack.pop() {
            if let Some(max_depth) = self.max_depth
                && current_depth >= max_depth
            {
                continue;
            }

            let Some(node) = proof.get_node(current) else {
                continue;
            };

            let connector = if current_is_last { "└─" } else { "├─" };
            let label = self.format_node_label(node);

            writeln!(writer, "{}{} {}", current_prefix, connector, label)?;

            if let ProofStep::Inference { premises, .. } = &node.step {
                let new_prefix = format!(
                    "{}{}  ",
                    current_prefix,
                    if current_is_last { " " } else { "│" }
                );

                let last_index = premises.len().saturating_sub(1);
                stack.extend(premises.iter().enumerate().rev().map(|(i, &premise_id)| {
                    (
                        premise_id,
                        new_prefix.clone(),
                        i == last_index,
                        current_depth + 1,
                    )
                }));
            }
        }

        Ok(())
    }

    /// Visualize proof as indented text.
    ///
    /// Like the ASCII tree, this is a tree rendering and repeats shared premises.
    fn visualize_indented<W: Write>(&self, proof: &Proof, writer: &mut W) -> io::Result<()> {
        if let Some(root) = proof.root() {
            self.write_indented_node(proof, root, writer, 0, 0)?;
        }
        Ok(())
    }

    /// Iterative (explicit heap stack) indented-text rendering.
    fn write_indented_node<W: Write>(
        &self,
        proof: &Proof,
        node_id: ProofNodeId,
        writer: &mut W,
        indent: usize,
        depth: usize,
    ) -> io::Result<()> {
        // (node, indent level, depth)
        let mut stack: Vec<(ProofNodeId, usize, usize)> = vec![(node_id, indent, depth)];

        while let Some((current, current_indent, current_depth)) = stack.pop() {
            if let Some(max_depth) = self.max_depth
                && current_depth >= max_depth
            {
                continue;
            }

            let Some(node) = proof.get_node(current) else {
                continue;
            };

            let indent_str = "  ".repeat(current_indent);
            let label = self.format_node_label(node);

            writeln!(writer, "{}{}", indent_str, label)?;

            if let ProofStep::Inference { premises, .. } = &node.step {
                stack.extend(
                    premises
                        .iter()
                        .rev()
                        .map(|&premise_id| (premise_id, current_indent + 1, current_depth + 1)),
                );
            }
        }

        Ok(())
    }

    /// Visualize proof as JSON.
    fn visualize_json<W: Write>(&self, proof: &Proof, writer: &mut W) -> io::Result<()> {
        writeln!(writer, "{{")?;
        writeln!(writer, "  \"type\": \"proof\",")?;
        writeln!(writer, "  \"node_count\": {},", proof.node_count())?;
        writeln!(writer, "  \"depth\": {},", proof.depth())?;
        writeln!(writer, "  \"root\": {{")?;

        if let Some(root) = proof.root() {
            self.write_json_node(proof, root, writer, 2, 0)?;
        }

        writeln!(writer, "  }}")?;
        writeln!(writer, "}}")?;
        Ok(())
    }

    /// Iterative (explicit heap stack) JSON rendering.
    ///
    /// Depth truncation and dangling premises are both reported *in* the JSON
    /// rather than by silently emitting a partial object: a node cut off by
    /// `max_depth` becomes `{"truncated": true}`, and the trailing-comma
    /// bookkeeping counts only the premises actually emitted, so the output is
    /// always parseable.
    ///
    /// The stack keeps the closing `}` and `]` of every ancestor still open, so
    /// it is Theta(depth) frames deep even on a chain. Each frame is O(1) –
    /// a delimiter carries an indent *level*, not a rendered indent string (see
    /// [`JsonDelim`]) – so the live heap is Theta(depth), not Theta(depth^2).
    /// The output remains Theta(depth^2) bytes, as for every indent-by-depth
    /// format here.
    fn write_json_node<W: Write>(
        &self,
        proof: &Proof,
        node_id: ProofNodeId,
        writer: &mut W,
        indent: usize,
        depth: usize,
    ) -> io::Result<()> {
        let mut stack = vec![JsonFrame::Node {
            id: node_id,
            indent,
            depth,
        }];

        while let Some(frame) = stack.pop() {
            let (current, current_indent, current_depth) = match frame {
                JsonFrame::Delim { indent, kind } => {
                    // The indent is rendered here, not stored in the frame.
                    writeln!(writer, "{}{}", "  ".repeat(indent), kind.token())?;
                    continue;
                }
                JsonFrame::Node { id, indent, depth } => (id, indent, depth),
            };

            let indent_str = "  ".repeat(current_indent);

            if let Some(max_depth) = self.max_depth
                && current_depth >= max_depth
            {
                writeln!(writer, "{}\"truncated\": true", indent_str)?;
                continue;
            }

            let Some(node) = proof.get_node(current) else {
                writeln!(writer, "{}\"missing\": true", indent_str)?;
                continue;
            };

            if self.show_ids {
                writeln!(writer, "{}\"id\": \"{}\",", indent_str, node.id)?;
            }

            match &node.step {
                ProofStep::Axiom { conclusion } => {
                    writeln!(writer, "{}\"type\": \"axiom\",", indent_str)?;
                    writeln!(
                        writer,
                        "{}\"conclusion\": \"{}\"",
                        indent_str,
                        escape_json(conclusion)
                    )?;
                }
                ProofStep::Inference {
                    rule,
                    premises,
                    conclusion,
                    ..
                } => {
                    writeln!(writer, "{}\"type\": \"inference\",", indent_str)?;
                    writeln!(writer, "{}\"rule\": \"{}\",", indent_str, escape_json(rule))?;
                    writeln!(
                        writer,
                        "{}\"conclusion\": \"{}\",",
                        indent_str,
                        escape_json(conclusion)
                    )?;

                    // Only premises that resolve to a node are emitted, and the
                    // comma bookkeeping is over that emitted set.
                    let present: Vec<ProofNodeId> = premises
                        .iter()
                        .copied()
                        .filter(|&id| proof.get_node(id).is_some())
                        .collect();

                    if !present.is_empty() {
                        writeln!(writer, "{}\"premises\": [", indent_str)?;
                        let last_index = present.len().saturating_sub(1);
                        stack.push(JsonFrame::Delim {
                            indent: current_indent,
                            kind: JsonDelim::CloseBracket,
                        });
                        for (i, &premise_id) in present.iter().enumerate().rev() {
                            let close = if i < last_index {
                                JsonDelim::CloseBraceComma
                            } else {
                                JsonDelim::CloseBrace
                            };
                            stack.push(JsonFrame::Delim {
                                indent: current_indent + 1,
                                kind: close,
                            });
                            stack.push(JsonFrame::Node {
                                id: premise_id,
                                indent: current_indent + 2,
                                depth: current_depth + 1,
                            });
                            stack.push(JsonFrame::Delim {
                                indent: current_indent + 1,
                                kind: JsonDelim::OpenBrace,
                            });
                        }
                    }
                }
            }
        }

        Ok(())
    }

    /// Format a node label for display.
    fn format_node_label(&self, node: &ProofNode) -> String {
        let mut label = String::new();

        if self.show_ids {
            let _ = write!(label, "{}: ", node.id);
        }

        match &node.step {
            ProofStep::Axiom { conclusion } => {
                let _ = write!(label, "axiom ");
                label.push_str(&self.format_conclusion(conclusion));
            }
            ProofStep::Inference {
                rule, conclusion, ..
            } => {
                let _ = write!(label, "{} ", rule);
                label.push_str(&self.format_conclusion(conclusion));
            }
        }

        label
    }

    /// Format a conclusion, possibly truncating it.
    fn format_conclusion(&self, conclusion: &str) -> String {
        if self.show_full_conclusions || conclusion.len() <= self.max_conclusion_length {
            conclusion.to_string()
        } else {
            format!("{}...", &conclusion[..self.max_conclusion_length])
        }
    }
}

impl Default for ProofVisualizer {
    fn default() -> Self {
        Self::new()
    }
}

/// Escape a string for JSON output.
fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
        .replace('\t', "\\t")
}

/// Escape a string for use inside a double-quoted DOT (Graphviz) label.
///
/// A DOT quoted string ends at the first unescaped `"`, and `\` is itself
/// the escape introducer that would otherwise change the meaning of the
/// character after it. `write_dot_nodes` embeds free-form proof text (a
/// conclusion or a rule name, neither validated against DOT's grammar)
/// directly into `label="..."`; without this, a `"` in that text ended the
/// attribute early and corrupted the rest of the graph description (and any
/// premises/edges written after it).
fn escape_dot_label(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

#[cfg(test)]
mod tests;
