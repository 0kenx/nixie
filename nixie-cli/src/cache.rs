//! Result caching for SMT solver
//!
//! Caches solver results to speed up repeated queries

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::time::SystemTime;

/// Cache entry for a solver result
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CacheEntry {
    /// Input hash (SHA256 of the problem)
    pub input_hash: String,
    /// Solver result
    pub result: String,
    /// Timestamp when cached
    pub timestamp: u64,
    /// Execution time in milliseconds
    pub time_ms: u128,
    /// Solver version
    pub solver_version: String,
    /// Last access timestamp (for LRU eviction)
    #[serde(default)]
    pub last_access: u64,
}

/// Seconds since the Unix epoch by the system clock.
///
/// # Errors
///
/// Returns an error naming the clock when it reads a time before the epoch.
pub(crate) fn unix_time_secs() -> Result<u64, String> {
    SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map(|elapsed| elapsed.as_secs())
        .map_err(|e| format!("the system clock reads a time before the Unix epoch ({e})"))
}

/// Result cache manager
pub struct ResultCache {
    /// Cache directory
    cache_dir: PathBuf,
    /// In-memory cache
    memory_cache: HashMap<String, CacheEntry>,
    /// Maximum cache size (number of entries)
    max_entries: usize,
}

impl ResultCache {
    /// Create a new result cache
    pub fn new(cache_dir: Option<PathBuf>) -> Self {
        let cache_dir = cache_dir.unwrap_or_else(|| {
            let mut dir = dirs::home_dir().unwrap_or_else(|| PathBuf::from("."));
            dir.push(".nixie");
            dir.push("cache");
            dir
        });

        // Create cache directory if it doesn't exist
        let _ = fs::create_dir_all(&cache_dir);

        Self {
            cache_dir,
            memory_cache: HashMap::new(),
            max_entries: 1000,
        }
    }

    /// Compute hash of input
    fn hash_input(input: &str) -> String {
        use std::collections::hash_map::DefaultHasher;
        use std::hash::{Hash, Hasher};

        let mut hasher = DefaultHasher::new();
        input.hash(&mut hasher);
        format!("{:x}", hasher.finish())
    }

    /// Get cache file path for a hash
    fn cache_file_path(&self, hash: &str) -> PathBuf {
        let mut path = self.cache_dir.clone();
        path.push(format!("{}.json", hash));
        path
    }

    /// Check if result is cached (updates LRU access time)
    ///
    /// # Errors
    ///
    /// Returns an error when the system clock reads a time before the Unix
    /// epoch, which leaves no access time to record.
    pub fn get(&mut self, input: &str) -> Result<Option<CacheEntry>, String> {
        let hash = Self::hash_input(input);
        let now = unix_time_secs()?;

        // Check memory cache first
        if let Some(entry) = self.memory_cache.get_mut(&hash) {
            // Update last access time for LRU
            entry.last_access = now;
            return Ok(Some(entry.clone()));
        }

        // Check disk cache
        let cache_file = self.cache_file_path(&hash);
        if cache_file.exists()
            && let Ok(contents) = fs::read_to_string(&cache_file)
            && let Ok(mut entry) = serde_json::from_str::<CacheEntry>(&contents)
        {
            // Update last access time for LRU
            entry.last_access = now;

            // Add to memory cache with LRU eviction if needed
            self.insert_with_lru_eviction(hash, entry.clone());
            return Ok(Some(entry));
        }

        Ok(None)
    }

    /// Insert entry with LRU eviction if cache is full
    fn insert_with_lru_eviction(&mut self, hash: String, entry: CacheEntry) {
        if self.memory_cache.len() >= self.max_entries {
            // Find and remove least recently used entry
            if let Some(lru_key) = self.find_lru_entry() {
                self.memory_cache.remove(&lru_key);
            }
        }
        self.memory_cache.insert(hash, entry);
    }

    /// Find the least recently used entry key
    fn find_lru_entry(&self) -> Option<String> {
        self.memory_cache
            .iter()
            .min_by_key(|(_, entry)| entry.last_access)
            .map(|(key, _)| key.clone())
    }

    /// Store result in cache
    ///
    /// # Errors
    ///
    /// Returns an error when the system clock reads a time before the Unix
    /// epoch, which leaves no timestamp to store; nothing is cached then.
    pub fn put(&mut self, input: &str, result: &str, time_ms: u128) -> Result<(), String> {
        let hash = Self::hash_input(input);
        let now = unix_time_secs()?;

        let entry = CacheEntry {
            input_hash: hash.clone(),
            result: result.to_string(),
            timestamp: now,
            time_ms,
            solver_version: env!("CARGO_PKG_VERSION").to_string(),
            last_access: now,
        };

        // Store in memory cache with LRU eviction
        self.insert_with_lru_eviction(hash.clone(), entry.clone());

        // Store in disk cache
        let cache_file = self.cache_file_path(&hash);
        if let Ok(json) = serde_json::to_string_pretty(&entry) {
            let _ = fs::write(cache_file, json);
        }
        Ok(())
    }
}

/// Benchmark tracking for performance comparison
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BenchmarkEntry {
    /// Problem identifier
    pub problem: String,
    /// Result (sat/unsat/unknown)
    pub result: String,
    /// Execution time in milliseconds
    pub time_ms: u128,
    /// Memory used in bytes
    pub memory_bytes: u64,
    /// Number of decisions
    pub decisions: u64,
    /// Number of conflicts
    pub conflicts: u64,
    /// Timestamp
    pub timestamp: u64,
    /// Solver version
    pub solver_version: String,
}

/// Benchmark tracker
pub struct BenchmarkTracker {
    /// Benchmark file path
    file_path: PathBuf,
    /// Benchmark entries
    entries: Vec<BenchmarkEntry>,
}

impl BenchmarkTracker {
    /// Create a new benchmark tracker
    pub fn new(file_path: PathBuf) -> Self {
        let entries = if file_path.exists() {
            if let Ok(contents) = fs::read_to_string(&file_path) {
                serde_json::from_str(&contents).unwrap_or_else(|_| Vec::new())
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };

        Self { file_path, entries }
    }

    /// Add a benchmark entry
    pub fn add_entry(&mut self, entry: BenchmarkEntry) {
        self.entries.push(entry);
    }

    /// Save benchmarks to file
    pub fn save(&self) -> Result<(), String> {
        let json = serde_json::to_string_pretty(&self.entries)
            .map_err(|e| format!("Failed to serialize benchmarks: {}", e))?;
        fs::write(&self.file_path, json)
            .map_err(|e| format!("Failed to write benchmarks: {}", e))?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
