//! LRU (Least Recently Used) cache: a bounded map with LRU eviction, the
//! simplifier's memo (`nixie-core`).  Issue #130 merged the two per-crate
//! copies into one; its second consumer, the EUF explanation cache, left in
//! issue #146 (the proof-forest walk explains without a cache), which is why
//! the module is `pub(crate)` and its statistics are test-only.

use crate::prelude::*;
use core::hash::Hash;

/// A node in the LRU doubly-linked list
#[derive(Debug)]
struct Node<K, V> {
    key: K,
    value: V,
    prev: Option<usize>,
    next: Option<usize>,
}

/// LRU cache with bounded size
#[derive(Debug)]
pub struct LruCache<K, V>
where
    K: Eq + Hash + Clone,
    V: Clone,
{
    /// Maximum capacity (0 = unlimited)
    capacity: usize,
    /// Map from key to node index
    map: FxHashMap<K, usize>,
    /// Storage for nodes
    nodes: Vec<Node<K, V>>,
    /// Index of most recently used item (head)
    head: Option<usize>,
    /// Index of least recently used item (tail)
    tail: Option<usize>,
    /// Free list for reusing slots
    free_list: Vec<usize>,
    /// Statistics
    hits: usize,
    misses: usize,
    evictions: usize,
}

impl<K, V> LruCache<K, V>
where
    K: Eq + Hash + Clone,
    V: Clone,
{
    /// Create a new LRU cache with given capacity
    /// Capacity of 0 means unlimited (no eviction)
    #[must_use]
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity,
            map: FxHashMap::default(),
            nodes: Vec::new(),
            head: None,
            tail: None,
            free_list: Vec::new(),
            hits: 0,
            misses: 0,
            evictions: 0,
        }
    }

    /// Get the current number of items
    #[cfg(test)]
    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// Get cache statistics: `(hits, misses, evictions)`.
    #[cfg(test)]
    #[must_use]
    pub fn stats(&self) -> (usize, usize, usize) {
        (self.hits, self.misses, self.evictions)
    }

    /// Get a value from the cache (also updates LRU order and hit/miss stats)
    pub fn get(&mut self, key: &K) -> Option<&V> {
        if let Some(&idx) = self.map.get(key) {
            self.hits += 1;
            self.move_to_front(idx);
            Some(&self.nodes[idx].value)
        } else {
            self.misses += 1;
            None
        }
    }

    /// Get a clone of the value under `key`, for a caller that keeps it
    /// past its next mutation of the cache.
    pub(crate) fn get_cloned(&mut self, key: &K) -> Option<V> {
        self.get(key).cloned()
    }

    /// Insert a key-value pair into the cache
    /// Returns true if this is a new insertion, false if it was an update
    pub fn insert(&mut self, key: K, value: V) -> bool {
        // Check if key already exists
        if let Some(&idx) = self.map.get(&key) {
            // Update existing entry
            self.nodes[idx].value = value;
            self.move_to_front(idx);
            return false;
        }

        // Check if we need to evict (only if capacity is non-zero)
        if self.capacity > 0 && self.map.len() >= self.capacity {
            self.evict_lru();
        }

        // Allocate new node
        let idx = if let Some(free_idx) = self.free_list.pop() {
            self.nodes[free_idx] = Node {
                key: key.clone(),
                value,
                prev: None,
                next: self.head,
            };
            free_idx
        } else {
            let idx = self.nodes.len();
            self.nodes.push(Node {
                key: key.clone(),
                value,
                prev: None,
                next: self.head,
            });
            idx
        };

        // Update head
        if let Some(old_head) = self.head {
            self.nodes[old_head].prev = Some(idx);
        }
        self.head = Some(idx);

        // Update tail if this is the first node
        if self.tail.is_none() {
            self.tail = Some(idx);
        }

        self.map.insert(key, idx);
        true
    }

    /// Remove a key from the cache
    pub fn remove(&mut self, key: &K) -> Option<V> {
        if let Some(idx) = self.map.remove(key) {
            // Copy node data before modifications
            let value = self.nodes[idx].value.clone();
            let prev = self.nodes[idx].prev;
            let next = self.nodes[idx].next;

            // Update links
            if let Some(prev_idx) = prev {
                self.nodes[prev_idx].next = next;
            } else {
                // This was the head
                self.head = next;
            }

            if let Some(next_idx) = next {
                self.nodes[next_idx].prev = prev;
            } else {
                // This was the tail
                self.tail = prev;
            }

            // Add to free list
            self.free_list.push(idx);

            Some(value)
        } else {
            None
        }
    }

    /// Clear all entries and reset the statistics: a cache as newly built.
    #[cfg(test)]
    pub fn clear(&mut self) {
        self.map.clear();
        self.nodes.clear();
        self.free_list.clear();
        self.head = None;
        self.tail = None;
        self.hits = 0;
        self.misses = 0;
        self.evictions = 0;
    }

    /// Retain only elements that satisfy the predicate
    #[cfg(test)]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&K, &V) -> bool,
    {
        let keys_to_remove: Vec<K> = self
            .map
            .iter()
            .filter(|(k, idx)| !f(k, &self.nodes[**idx].value))
            .map(|(k, _)| k.clone())
            .collect();

        for key in keys_to_remove {
            self.remove(&key);
        }
    }

    /// Move a node to the front (most recently used)
    fn move_to_front(&mut self, idx: usize) {
        // Already at front?
        if Some(idx) == self.head {
            return;
        }

        // Copy the node's links before modifying
        let prev = self.nodes[idx].prev;
        let next = self.nodes[idx].next;

        // Remove from current position
        if let Some(prev_idx) = prev {
            self.nodes[prev_idx].next = next;
        }
        if let Some(next_idx) = next {
            self.nodes[next_idx].prev = prev;
        }

        // Update tail if needed
        if Some(idx) == self.tail {
            self.tail = prev;
        }

        // Insert at front
        self.nodes[idx].prev = None;
        self.nodes[idx].next = self.head;

        if let Some(old_head) = self.head {
            self.nodes[old_head].prev = Some(idx);
        }
        self.head = Some(idx);
    }

    /// Evict the least recently used item
    fn evict_lru(&mut self) {
        if let Some(tail_idx) = self.tail {
            let key = self.nodes[tail_idx].key.clone();
            self.remove(&key);
            self.evictions += 1;
        }
    }
}

#[cfg(test)]
mod tests;
