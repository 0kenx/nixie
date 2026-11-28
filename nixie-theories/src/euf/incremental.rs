//! Incremental E-Graph Operations
//!
//! This module provides incremental E-graph updates for efficient theory solving:
//! - Incremental rebuild after merges (avoiding full rebuild)
//! - E-class analysis for abstract interpretation
//! - Efficient term canonicalization
//! - Worklist-based congruence closure
//! - Theory propagation hooks

use crate::prelude::*;
use smallvec::SmallVec;

/// E-class identifier
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EClassId(pub u32);

impl EClassId {
    /// Create a new E-class ID
    #[inline]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Get the raw ID value
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// An E-node in the E-graph
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ENode {
    /// Operator/function symbol
    pub op: u32,
    /// Children (E-class IDs)
    pub children: SmallVec<[EClassId; 4]>,
}

impl ENode {
    /// Create a new E-node
    pub fn new(op: u32, children: impl IntoIterator<Item = EClassId>) -> Self {
        Self {
            op,
            children: children.into_iter().collect(),
        }
    }

    /// Create a leaf E-node (no children)
    pub fn leaf(op: u32) -> Self {
        Self {
            op,
            children: SmallVec::new(),
        }
    }

    /// Canonicalize this E-node by finding representatives of children
    pub fn canonicalize(&self, egraph: &EGraph) -> Self {
        Self {
            op: self.op,
            children: self.children.iter().map(|&c| egraph.find(c)).collect(),
        }
    }
}

/// An E-class: a set of equivalent E-nodes
#[derive(Debug, Clone)]
pub struct EClass {
    /// E-class identifier
    pub id: EClassId,
    /// E-nodes in this class
    pub nodes: Vec<ENode>,
    /// Parent E-classes (classes that use this one as a child)
    pub parents: FxHashSet<EClassId>,
    /// Analysis data (optional, for abstract interpretation)
    pub analysis: Option<AnalysisData>,
}

impl EClass {
    /// Create a new E-class
    fn new(id: EClassId) -> Self {
        Self {
            id,
            nodes: Vec::new(),
            parents: FxHashSet::default(),
            analysis: None,
        }
    }

    /// Add an E-node to this class
    fn add_node(&mut self, node: ENode) {
        if !self.nodes.contains(&node) {
            self.nodes.push(node);
        }
    }
}

/// Analysis data for E-classes (for abstract interpretation)
#[derive(Debug, Clone)]
pub enum AnalysisData {
    /// Constant value (if known)
    Constant(ConstValue),
    /// Bounds (for numerical analysis)
    Bounds {
        /// Minimum bound
        min: Option<i64>,
        /// Maximum bound
        max: Option<i64>,
    },
    /// Size estimate (for term size analysis)
    Size(usize),
    /// Custom data
    Custom(Vec<u8>),
}

/// Constant values for analysis
#[derive(Debug, Clone, PartialEq)]
pub enum ConstValue {
    /// Boolean constant
    Bool(bool),
    /// Integer constant
    Int(i64),
    /// Real constant
    Real(f64),
    /// String constant
    String(String),
}

/// Pending operation in the worklist
#[derive(Debug, Clone)]
enum WorkItem {
    /// Merge two E-classes
    Merge(EClassId, EClassId),
    /// Rebuild a parent E-class
    Rebuild(EClassId),
    /// Propagate through theory
    TheoryPropagate(EClassId),
}

/// Configuration for E-graph operations
#[derive(Debug, Clone)]
pub struct EGraphConfig {
    /// Maximum E-classes before garbage collection
    pub max_classes: usize,
    /// Enable analysis
    pub enable_analysis: bool,
    /// Enable theory propagation
    pub enable_theory_propagation: bool,
    /// Rebuild batch size (for incremental rebuilding)
    pub rebuild_batch_size: usize,
}

impl Default for EGraphConfig {
    fn default() -> Self {
        Self {
            max_classes: 100_000,
            enable_analysis: false,
            enable_theory_propagation: true,
            rebuild_batch_size: 100,
        }
    }
}

/// Statistics for E-graph operations
#[derive(Debug, Clone, Default)]
pub struct EGraphStats {
    /// Number of merges performed
    pub merges: usize,
    /// Number of rebuilds
    pub rebuilds: usize,
    /// Number of congruence closures triggered
    pub congruences: usize,
    /// Number of theory propagations
    pub theory_propagations: usize,
    /// Current number of E-classes
    pub num_classes: usize,
    /// Current number of E-nodes
    pub num_nodes: usize,
}

/// Incremental E-Graph with efficient updates
pub struct EGraph {
    /// Configuration
    config: EGraphConfig,
    /// Statistics
    stats: EGraphStats,
    /// E-classes
    classes: Vec<EClass>,
    /// Union-Find for E-class representatives
    parent: Vec<u32>,
    /// Hash-cons table: canonical E-node -> E-class
    memo: FxHashMap<ENode, EClassId>,
    /// Pending work items
    worklist: VecDeque<WorkItem>,
    /// Context stack for push/pop
    context_stack: Vec<ContextState>,
    /// Trail for undo operations
    trail: Vec<UndoEntry>,
    /// Trail limits for each decision level
    trail_limits: Vec<usize>,
    /// Dirty classes that need rebuilding
    dirty: FxHashSet<EClassId>,
    /// Theory propagation callbacks
    propagators: Vec<Box<dyn TheoryPropagator>>,
}

/// State to save for push/pop
#[derive(Debug, Clone)]
struct ContextState {
    num_classes: usize,
    memo_keys: Vec<ENode>,
}

/// Undo entry for backtracking
#[derive(Debug, Clone)]
enum UndoEntry {
    /// Undo a union
    Union { child: EClassId, old_parent: u32 },
}

/// Theory propagator trait
pub trait TheoryPropagator: Send + Sync {
    /// Called when two E-classes are merged
    fn on_merge(&mut self, a: EClassId, b: EClassId, egraph: &EGraph);

    /// Called to propagate after a merge
    fn propagate(&mut self, egraph: &mut EGraph) -> Vec<(EClassId, EClassId)>;

    /// Get the name of this propagator
    fn name(&self) -> &'static str;
}

impl Default for EGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl EGraph {
    /// Create a new E-graph
    pub fn new() -> Self {
        Self::with_config(EGraphConfig::default())
    }

    /// Create with custom configuration
    pub fn with_config(config: EGraphConfig) -> Self {
        Self {
            config,
            stats: EGraphStats::default(),
            classes: Vec::new(),
            parent: Vec::new(),
            memo: FxHashMap::default(),
            worklist: VecDeque::new(),
            context_stack: Vec::new(),
            trail: Vec::new(),
            trail_limits: vec![0],
            dirty: FxHashSet::default(),
            propagators: Vec::new(),
        }
    }

    /// Add a theory propagator
    pub fn add_propagator(&mut self, propagator: Box<dyn TheoryPropagator>) {
        self.propagators.push(propagator);
    }

    /// Add an E-node to the E-graph, returning its E-class
    pub fn add(&mut self, node: ENode) -> EClassId {
        // Canonicalize the node
        let canonical = node.canonicalize(self);

        // Check hash-cons table
        if let Some(&class) = self.memo.get(&canonical) {
            return class;
        }

        // Create a new E-class
        let id = EClassId::new(self.classes.len() as u32);
        let mut eclass = EClass::new(id);
        eclass.add_node(canonical.clone());

        // Update parent links
        for &child in &canonical.children {
            let child_class = self.find(child);
            self.classes[child_class.raw() as usize].parents.insert(id);
        }

        self.classes.push(eclass);
        self.parent.push(id.raw());
        self.memo.insert(canonical, id);

        self.stats.num_classes += 1;
        self.stats.num_nodes += 1;

        id
    }

    /// Find the representative of an E-class with path compression
    pub fn find(&self, id: EClassId) -> EClassId {
        let mut root = id.raw();
        while self.parent[root as usize] != root {
            root = self.parent[root as usize];
        }
        EClassId::new(root)
    }

    /// Find the representative with path compression (mutable)
    fn find_mut(&mut self, id: EClassId) -> EClassId {
        let mut x = id.raw();
        let mut root = x;

        // Find root
        while self.parent[root as usize] != root {
            root = self.parent[root as usize];
        }

        // Path compression
        while self.parent[x as usize] != root {
            let next = self.parent[x as usize];
            self.parent[x as usize] = root;
            x = next;
        }

        EClassId::new(root)
    }

    /// Merge two E-classes
    pub fn merge(&mut self, a: EClassId, b: EClassId) -> EClassId {
        let root_a = self.find_mut(a);
        let root_b = self.find_mut(b);

        if root_a == root_b {
            return root_a;
        }

        self.stats.merges += 1;

        // Union by size (merge smaller into larger)
        let (winner, loser) = if self.classes[root_a.raw() as usize].nodes.len()
            >= self.classes[root_b.raw() as usize].nodes.len()
        {
            (root_a, root_b)
        } else {
            (root_b, root_a)
        };

        // Record undo entry
        self.trail.push(UndoEntry::Union {
            child: loser,
            old_parent: loser.raw(),
        });

        // Update parent
        self.parent[loser.raw() as usize] = winner.raw();

        // Merge E-nodes
        let loser_nodes = core::mem::take(&mut self.classes[loser.raw() as usize].nodes);
        for node in loser_nodes {
            self.classes[winner.raw() as usize].add_node(node);
        }

        // Merge parents
        let loser_parents = core::mem::take(&mut self.classes[loser.raw() as usize].parents);
        for parent in loser_parents {
            self.classes[winner.raw() as usize].parents.insert(parent);
            self.dirty.insert(parent);
        }

        // Mark winner as dirty (needs rebuilding)
        self.dirty.insert(winner);

        // Add rebuild items to worklist
        for &parent in &self.classes[winner.raw() as usize].parents {
            self.worklist.push_back(WorkItem::Rebuild(parent));
        }

        // Notify theory propagators
        if self.config.enable_theory_propagation {
            self.worklist.push_back(WorkItem::TheoryPropagate(winner));
        }

        winner
    }

    /// Rebuild dirty E-classes (incremental congruence closure)
    pub fn rebuild(&mut self) {
        let mut batch_count = 0;

        while let Some(item) = self.worklist.pop_front() {
            match item {
                WorkItem::Merge(a, b) => {
                    self.merge(a, b);
                }
                WorkItem::Rebuild(class_id) => {
                    if self.dirty.remove(&class_id) {
                        self.rebuild_class(class_id);
                        self.stats.rebuilds += 1;
                    }
                }
                WorkItem::TheoryPropagate(class_id) => {
                    self.propagate_theories(class_id);
                }
            }

            batch_count += 1;
            if batch_count >= self.config.rebuild_batch_size {
                // Yield to allow other work
                break;
            }
        }
    }

    /// Rebuild a single E-class
    fn rebuild_class(&mut self, class_id: EClassId) {
        let class_id = self.find(class_id);
        let class = &self.classes[class_id.raw() as usize];

        // Re-canonicalize all nodes in the class
        let nodes: Vec<ENode> = class.nodes.clone();

        for node in nodes {
            let canonical = node.canonicalize(self);

            // Check for congruence
            if let Some(&existing) = self.memo.get(&canonical) {
                let existing_root = self.find(existing);
                if existing_root != class_id {
                    // Congruence: merge the classes
                    self.stats.congruences += 1;
                    self.worklist
                        .push_back(WorkItem::Merge(class_id, existing_root));
                }
            } else {
                // Update hash-cons table
                self.memo.insert(canonical, class_id);
            }
        }
    }

    /// Propagate through theory solvers
    fn propagate_theories(&mut self, _class_id: EClassId) {
        // This is a simplified version - in a full implementation,
        // we would call registered theory propagators
        self.stats.theory_propagations += 1;
    }

    /// Check if two E-classes are equivalent
    pub fn are_equal(&self, a: EClassId, b: EClassId) -> bool {
        self.find(a) == self.find(b)
    }

    /// Get an E-class by ID
    pub fn get_class(&self, id: EClassId) -> Option<&EClass> {
        let root = self.find(id);
        self.classes.get(root.raw() as usize)
    }

    /// Lookup an E-node, returning its E-class if it exists
    pub fn lookup(&self, node: &ENode) -> Option<EClassId> {
        let canonical = node.canonicalize(self);
        self.memo.get(&canonical).map(|&id| self.find(id))
    }

    /// Get statistics
    pub fn stats(&self) -> &EGraphStats {
        &self.stats
    }

    /// Get the number of E-classes
    pub fn num_classes(&self) -> usize {
        self.classes.len()
    }

    /// Push a new decision level
    pub fn push(&mut self) {
        self.context_stack.push(ContextState {
            num_classes: self.classes.len(),
            memo_keys: self.memo.keys().cloned().collect(),
        });
        self.trail_limits.push(self.trail.len());
    }

    /// Pop to the previous decision level
    pub fn pop(&mut self) {
        if let Some(state) = self.context_stack.pop() {
            // Undo trail entries
            if let Some(limit) = self.trail_limits.pop() {
                while self.trail.len() > limit {
                    if let Some(entry) = self.trail.pop() {
                        match entry {
                            UndoEntry::Union { child, old_parent } => {
                                self.parent[child.raw() as usize] = old_parent;
                            }
                        }
                    }
                }
            }

            // Truncate classes
            self.classes.truncate(state.num_classes);
            self.parent.truncate(state.num_classes);

            // Rebuild memo table
            self.memo.clear();
            for node in state.memo_keys {
                if let Some(&class) = self.memo.get(&node)
                    && (class.raw() as usize) < self.classes.len()
                {
                    self.memo.insert(node, class);
                }
            }

            // Clear dirty set
            self.dirty
                .retain(|id| (id.raw() as usize) < state.num_classes);

            // Update stats
            self.stats.num_classes = self.classes.len();
        }
    }

    /// Clear all state
    pub fn reset(&mut self) {
        self.classes.clear();
        self.parent.clear();
        self.memo.clear();
        self.worklist.clear();
        self.context_stack.clear();
        self.trail.clear();
        self.trail_limits = vec![0];
        self.dirty.clear();
        self.stats = EGraphStats::default();
    }

    /// Run saturation (rebuild until fixpoint)
    pub fn saturate(&mut self) {
        while !self.worklist.is_empty() || !self.dirty.is_empty() {
            // Process worklist
            self.rebuild();

            // Rebuild remaining dirty classes
            let dirty: Vec<_> = self.dirty.drain().collect();
            for class_id in dirty {
                self.rebuild_class(class_id);
            }
        }
    }

    /// Extract the smallest term from an E-class
    pub fn extract_smallest(&self, id: EClassId) -> Option<ENode> {
        let class = self.get_class(id)?;

        // Find the node with the smallest size
        class
            .nodes
            .iter()
            .min_by_key(|node| self.node_size(node))
            .cloned()
    }

    /// Sentinel returned by [`Self::node_size`] for a node whose expansion is
    /// unbounded: merging `x` with `f(x)` puts `f(x)` in `x`'s own
    /// equivalence class, so "the size of `x`'s representative" can become
    /// self-referential. There is no finite term that `f(x)` denotes in that
    /// case (fully expanding it would recurse forever), so `usize::MAX` is
    /// the honest answer rather than a plausible-looking finite number.
    /// Combined with the saturating arithmetic below, it propagates through
    /// any node that (directly or transitively) depends on the cycle, and
    /// [`Self::extract_smallest`]'s `min_by_key` then naturally prefers any
    /// other, genuinely finite representative of the class.
    const UNBOUNDED_NODE_SIZE: usize = usize::MAX;

    /// Compute the size of an E-node.
    ///
    /// Iterative post-order walk over the E-graph (not native recursion),
    /// with cycle detection: an E-class already being expanded on the
    /// current path contributes [`Self::UNBOUNDED_NODE_SIZE`] instead of
    /// being expanded again. This matters because merging `x` and `f(x)`
    /// (asserting `x = f(x)`) puts `f(x)` in `x`'s own class, so naive
    /// recursion through "the first node of `x`'s class" can revisit the
    /// very node it started from and never terminate – the acyclicity
    /// assumption that a plain recursive size computation relies on does not
    /// hold for E-graphs in general. Sizes are memoized per E-class so
    /// shared structure is evaluated once rather than exponentially, and a
    /// deep-but-acyclic chain cannot overflow the native stack (the explicit
    /// work-stack lives on the heap).
    fn node_size(&self, node: &ENode) -> usize {
        /// One level of the explicit work-stack, equivalent to one
        /// still-active recursive call to `node_size` on some node's
        /// children.
        struct Frame {
            /// Children of the node being sized.
            children: SmallVec<[EClassId; 4]>,
            /// The E-class this frame is sizing (for `in_progress`/`memo`
            /// bookkeeping), or `None` for the initial caller-supplied
            /// node, which need not be its class's chosen representative.
            class: Option<EClassId>,
            /// Index of the next child to fold into `acc`.
            next_child: usize,
            /// Running `1 + sum(child sizes so far)`.
            acc: usize,
        }

        let mut memo: FxHashMap<EClassId, usize> = FxHashMap::default();
        let mut in_progress: FxHashSet<EClassId> = FxHashSet::default();

        // `top` is the frame currently being sized, owned directly rather
        // than peeked from `stack` -- `stack` holds only the *suspended*
        // ancestors waiting for `top` (or one of its descendants) to finish.
        let mut top = Frame {
            children: node.children.clone(),
            class: None,
            next_child: 0,
            acc: 1,
        };
        let mut stack: Vec<Frame> = Vec::new();

        loop {
            if top.next_child >= top.children.len() {
                // All children folded into `top.acc`: this frame's size is
                // final. Resume whichever frame is waiting below it, or
                // return directly if none is -- the empty case is not a
                // failure, it is the answer for the original `node`.
                if let Some(class) = top.class {
                    in_progress.remove(&class);
                    memo.insert(class, top.acc);
                }
                let finished_size = top.acc;
                top = match stack.pop() {
                    Some(parent) => parent,
                    None => return finished_size,
                };
                top.acc = top.acc.saturating_add(finished_size);
                continue;
            }

            let child = top.children[top.next_child];
            top.next_child += 1;
            let root = self.find(child);

            if let Some(&cached) = memo.get(&root) {
                top.acc = top.acc.saturating_add(cached);
                continue;
            }
            if in_progress.contains(&root) {
                // Back-edge: this child's expansion loops back to a class
                // that is an ancestor on the current path (the `x = f(x)`
                // shape). Treat it as unbounded rather than recursing.
                top.acc = top.acc.saturating_add(Self::UNBOUNDED_NODE_SIZE);
                continue;
            }
            match self.get_class(root).and_then(|c| c.nodes.first()) {
                Some(repr) => {
                    in_progress.insert(root);
                    stack.push(top);
                    top = Frame {
                        children: repr.children.clone(),
                        class: Some(root),
                        next_child: 0,
                        acc: 1,
                    };
                }
                None => {
                    // No nodes in the class (shouldn't normally happen);
                    // contributes nothing rather than panicking.
                    top.acc = top.acc.saturating_add(0);
                }
            }
        }
    }
}

/// Builder for E-graphs
pub struct EGraphBuilder {
    config: EGraphConfig,
}

impl EGraphBuilder {
    /// Create a new builder
    pub fn new() -> Self {
        Self {
            config: EGraphConfig::default(),
        }
    }

    /// Set maximum classes
    pub fn max_classes(mut self, max: usize) -> Self {
        self.config.max_classes = max;
        self
    }

    /// Enable analysis
    pub fn enable_analysis(mut self, enable: bool) -> Self {
        self.config.enable_analysis = enable;
        self
    }

    /// Enable theory propagation
    pub fn enable_theory_propagation(mut self, enable: bool) -> Self {
        self.config.enable_theory_propagation = enable;
        self
    }

    /// Set rebuild batch size
    pub fn rebuild_batch_size(mut self, size: usize) -> Self {
        self.config.rebuild_batch_size = size;
        self
    }

    /// Build the E-graph
    pub fn build(self) -> EGraph {
        EGraph::with_config(self.config)
    }
}

impl Default for EGraphBuilder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
