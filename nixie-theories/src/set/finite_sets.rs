//! Finite Set Enumeration
//!
//! Handles finite set enumeration and model generation

use super::{SetConflict, SetVar, SetVarId};

/// One suspended branch of the iterative subset enumeration.
struct SubsetFrame {
    /// Index of the next candidate to decide on.
    start: usize,
    /// Length the shared prefix must be rewound to before this branch runs.
    prefix_len: usize,
    /// Candidate this branch appends to the prefix, if any.
    include: Option<u32>,
}
use crate::prelude::*;

/// Set element (for enumeration)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SetElement(pub u32);

impl SetElement {
    /// Create a new set element
    pub fn new(value: u32) -> Self {
        Self(value)
    }

    /// Get the value
    pub fn value(&self) -> u32 {
        self.0
    }
}

/// Enumerated set (concrete representation)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumSet {
    /// Elements in the set
    pub elements: FxHashSet<u32>,
    /// Is this set infinite?
    pub infinite: bool,
}

impl EnumSet {
    /// Create an empty set
    pub fn empty() -> Self {
        Self {
            elements: FxHashSet::default(),
            infinite: false,
        }
    }

    /// Create a singleton set
    pub fn singleton(elem: u32) -> Self {
        let mut elements = FxHashSet::default();
        elements.insert(elem);
        Self {
            elements,
            infinite: false,
        }
    }

    /// Create a set from elements
    pub fn from_elements(elements: FxHashSet<u32>) -> Self {
        Self {
            elements,
            infinite: false,
        }
    }

    /// Create a set from a range
    pub fn from_range(start: u32, end: u32) -> Self {
        let mut elements = FxHashSet::default();
        for i in start..end {
            elements.insert(i);
        }
        Self {
            elements,
            infinite: false,
        }
    }

    /// Check if the set is empty
    pub fn is_empty(&self) -> bool {
        !self.infinite && self.elements.is_empty()
    }

    /// Get the cardinality
    pub fn cardinality(&self) -> Option<usize> {
        if self.infinite {
            None
        } else {
            Some(self.elements.len())
        }
    }

    /// Check if an element is in the set
    pub fn contains(&self, elem: u32) -> bool {
        self.elements.contains(&elem)
    }

    /// Add an element to the set
    pub fn insert(&mut self, elem: u32) {
        if !self.infinite {
            self.elements.insert(elem);
        }
    }

    /// Remove an element from the set
    pub fn remove(&mut self, elem: u32) {
        self.elements.remove(&elem);
    }

    /// Compute union with another set
    pub fn union(&self, other: &EnumSet) -> EnumSet {
        if self.infinite || other.infinite {
            return EnumSet {
                elements: FxHashSet::default(),
                infinite: true,
            };
        }

        let mut result = self.elements.clone();
        result.extend(&other.elements);
        EnumSet {
            elements: result,
            infinite: false,
        }
    }

    /// Compute intersection with another set
    pub fn intersection(&self, other: &EnumSet) -> EnumSet {
        let elements = self
            .elements
            .intersection(&other.elements)
            .copied()
            .collect();
        EnumSet {
            elements,
            infinite: false,
        }
    }

    /// Compute difference with another set
    pub fn difference(&self, other: &EnumSet) -> EnumSet {
        let elements = self.elements.difference(&other.elements).copied().collect();
        EnumSet {
            elements,
            infinite: self.infinite && !other.infinite,
        }
    }

    /// Check if this is a subset of another set
    pub fn is_subset(&self, other: &EnumSet) -> bool {
        if self.infinite && !other.infinite {
            return false;
        }
        self.elements.is_subset(&other.elements)
    }

    /// Convert to a sorted vector
    pub fn to_sorted_vec(&self) -> Vec<u32> {
        let mut v: Vec<u32> = self.elements.iter().copied().collect();
        v.sort_unstable();
        v
    }
}

/// Set enumeration configuration
#[derive(Debug, Clone)]
pub struct SetEnumConfig {
    /// Maximum set size for enumeration
    pub max_size: usize,
    /// Universe size (if finite)
    pub universe_size: Option<usize>,
    /// Enumerate all models or just one
    pub enumerate_all: bool,
}

impl Default for SetEnumConfig {
    fn default() -> Self {
        Self {
            max_size: 100,
            universe_size: None,
            enumerate_all: false,
        }
    }
}

/// Set enumeration result
pub type SetEnumResult<T> = Result<T, SetConflict>;

/// Set enumeration statistics
#[derive(Debug, Clone, Default)]
pub struct SetEnumStats {
    /// Number of sets enumerated
    pub num_enumerated: usize,
    /// Number of models found
    pub num_models: usize,
    /// Total elements considered
    pub total_elements: usize,
}

/// Finite set enumerator
#[derive(Debug)]
pub struct FiniteSetEnumerator {
    /// Configuration
    config: SetEnumConfig,
    /// Statistics
    stats: SetEnumStats,
    /// Universe of elements
    universe: FxHashSet<u32>,
    /// Enumerated sets
    enumerated: FxHashMap<SetVarId, EnumSet>,
}

impl FiniteSetEnumerator {
    /// Create a new enumerator
    pub fn new(config: SetEnumConfig) -> Self {
        let universe = if let Some(size) = config.universe_size {
            (0..size as u32).collect()
        } else {
            FxHashSet::default()
        };

        Self {
            config,
            stats: SetEnumStats::default(),
            universe,
            enumerated: FxHashMap::default(),
        }
    }

    /// Set the universe of elements
    pub fn set_universe(&mut self, universe: FxHashSet<u32>) {
        self.universe = universe;
    }

    /// Add an element to the universe
    pub fn add_to_universe(&mut self, elem: u32) {
        self.universe.insert(elem);
    }

    /// Enumerate a set variable
    pub fn enumerate(&mut self, var: &SetVar) -> SetEnumResult<EnumSet> {
        self.stats.num_enumerated += 1;

        // Start with must_members
        let mut result = EnumSet::from_elements(var.must_members.clone());

        // Check cardinality constraints
        let (lower, upper) = var.cardinality_bounds();

        if lower as usize > self.config.max_size {
            return Err(SetConflict {
                literals: vec![],
                reason: format!(
                    "Set cardinality {} exceeds maximum {}",
                    lower, self.config.max_size
                ),
                proof_steps: vec![],
            });
        }

        // If we have exact cardinality
        if let Some(exact) = upper
            && exact == lower
        {
            // Cardinality is exactly determined
            if result.elements.len() as i64 == exact {
                return Ok(result);
            }

            // Need to add more elements
            let needed = exact as usize - result.elements.len();
            let candidates = self.get_candidates(var);

            if candidates.len() < needed {
                return Err(SetConflict {
                    literals: vec![],
                    reason: format!(
                        "Cannot satisfy cardinality: need {} more elements but only {} candidates",
                        needed,
                        candidates.len()
                    ),
                    proof_steps: vec![],
                });
            }

            // Add the first 'needed' candidates
            for &elem in candidates.iter().take(needed) {
                result.insert(elem);
            }

            return Ok(result);
        }

        // If we have may_members, use them
        if let Some(may) = &var.may_members {
            for &elem in may {
                if !var.must_not_members.contains(&elem) {
                    result.insert(elem);

                    // Check if we've reached the upper bound
                    if let Some(u) = upper
                        && result.elements.len() >= u as usize
                    {
                        break;
                    }
                }
            }
        }

        self.enumerated.insert(var.id, result.clone());
        Ok(result)
    }

    /// Get candidate elements for a set variable
    fn get_candidates(&self, var: &SetVar) -> Vec<u32> {
        if let Some(may) = &var.may_members {
            may.difference(&var.must_members).copied().collect()
        } else {
            self.universe
                .difference(&var.must_members)
                .filter(|e| !var.must_not_members.contains(*e))
                .copied()
                .collect()
        }
    }

    /// Enumerate all possible sets for a variable
    pub fn enumerate_all(&mut self, var: &SetVar) -> SetEnumResult<Vec<EnumSet>> {
        let must = &var.must_members;
        let _must_not = &var.must_not_members;
        let (lower, upper) = var.cardinality_bounds();

        let candidates = self.get_candidates(var);

        if candidates.len() + must.len() < lower as usize {
            return Err(SetConflict {
                literals: vec![],
                reason: "Cannot satisfy lower cardinality bound".to_string(),
                proof_steps: vec![],
            });
        }

        let mut results = Vec::new();

        // Generate all subsets of candidates
        let min_additional = (lower as usize).saturating_sub(must.len());
        let max_additional = upper
            .map(|u| (u as usize).saturating_sub(must.len()))
            .unwrap_or(candidates.len())
            .min(candidates.len());

        for size in min_additional..=max_additional {
            self.generate_subsets(&candidates, size, must, &mut results);

            if results.len() >= self.config.max_size {
                break;
            }
        }

        self.stats.num_models = results.len();
        Ok(results)
    }

    fn generate_subsets(
        &self,
        candidates: &[u32],
        size: usize,
        must: &FxHashSet<u32>,
        results: &mut Vec<EnumSet>,
    ) {
        self.generate_subsets_rec(candidates, size, 0, &mut Vec::new(), must, results);
    }

    /// Enumerate every `size`-subset of `candidates`, include-branch first
    ///
    /// Explicit stack, not recursion: the depth is `candidates.len()`, i.e. the
    /// size of a caller-supplied domain, and the function returns nothing --
    /// there is no channel on which a depth cap could report that subsets were
    /// dropped, so a truncated enumeration would silently under-approximate the
    /// model set. Frames carry the position the shared `current` prefix must be
    /// rewound to, which reproduces the recursive push/pop exactly.
    fn generate_subsets_rec(
        &self,
        candidates: &[u32],
        size: usize,
        start: usize,
        current: &mut Vec<u32>,
        must: &FxHashSet<u32>,
        results: &mut Vec<EnumSet>,
    ) {
        let entry_len = current.len();
        let mut stack: Vec<SubsetFrame> = vec![SubsetFrame {
            start,
            prefix_len: entry_len,
            include: None,
        }];

        while let Some(frame) = stack.pop() {
            current.truncate(frame.prefix_len);
            if let Some(element) = frame.include {
                current.push(element);
            }

            if current.len() == size {
                let mut elements = must.clone();
                elements.extend(current.iter());
                results.push(EnumSet::from_elements(elements));
                continue;
            }

            let Some(&candidate) = candidates.get(frame.start) else {
                continue;
            };

            let prefix_len = current.len();
            // Pushed in reverse: the include branch is explored first, exactly
            // as the recursive version did.
            stack.push(SubsetFrame {
                start: frame.start + 1,
                prefix_len,
                include: None,
            });
            stack.push(SubsetFrame {
                start: frame.start + 1,
                prefix_len,
                include: Some(candidate),
            });
        }

        current.truncate(entry_len);
    }

    /// Check if an enumerated set satisfies all constraints
    pub fn verify(&self, set: &EnumSet, var: &SetVar) -> bool {
        // Check must members
        for &elem in &var.must_members {
            if !set.contains(elem) {
                return false;
            }
        }

        // Check must not members
        for &elem in &var.must_not_members {
            if set.contains(elem) {
                return false;
            }
        }

        // Check cardinality
        let (lower, upper) = var.cardinality_bounds();
        let card = set.cardinality().unwrap_or(usize::MAX) as i64;

        if card < lower {
            return false;
        }

        if let Some(u) = upper
            && card > u
        {
            return false;
        }

        true
    }

    /// Get enumerated set for a variable
    pub fn get_enumerated(&self, var: SetVarId) -> Option<&EnumSet> {
        self.enumerated.get(&var)
    }

    /// Get statistics
    pub fn stats(&self) -> &SetEnumStats {
        &self.stats
    }

    /// Reset the enumerator
    pub fn reset(&mut self) {
        self.enumerated.clear();
        self.stats = SetEnumStats::default();
    }
}

#[cfg(test)]
mod tests;
