//! Benchmark file discovery and loading
//!
//! This module provides functionality to discover and load SMT-LIB2 benchmark files
//! organized by logic (e.g., QF_LIA, QF_BV, QF_UF).

use crate::logic_detector::{StructuralFeatures, extract_structural_features};
use lru::LruCache;
use nixie_time::SystemTime;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use thiserror::Error;
use walkdir::WalkDir;

/// Default capacity of the parse cache (number of distinct files).
pub const DEFAULT_PARSE_CACHE_CAPACITY: usize = 1024;

/// Error type for loader operations
#[derive(Error, Debug)]
pub enum LoaderError {
    /// IO error when reading files
    #[error("IO error: {0}")]
    Io(#[from] std::io::Error),
    /// Walk directory error
    #[error("Directory walk error: {0}")]
    WalkDir(#[from] walkdir::Error),
    /// Invalid benchmark file
    #[error("Invalid benchmark file: {0}")]
    InvalidBenchmark(String),
}

/// Result type for loader operations
pub type LoaderResult<T> = Result<T, LoaderError>;

/// Metadata extracted from a benchmark file
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BenchmarkMeta {
    /// Path to the benchmark file
    pub path: PathBuf,
    /// Logic specified in the file (e.g., QF_LIA)
    pub logic: Option<String>,
    /// Expected status if known (sat, unsat, or unknown)
    pub expected_status: Option<ExpectedStatus>,
    /// File size in bytes
    pub file_size: u64,
    /// Category derived from directory structure
    pub category: Option<String>,
    /// Structural features extracted from the SMT-LIB source.
    ///
    /// `None` when the file has not been read yet (e.g., during
    /// path-only discovery). Populated by the loader when the file
    /// content is available.
    #[serde(skip)]
    pub structural_features: Option<StructuralFeatures>,
}

/// Expected benchmark result status
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExpectedStatus {
    /// Expected to be satisfiable
    Sat,
    /// Expected to be unsatisfiable
    Unsat,
    /// Status unknown
    Unknown,
}

impl ExpectedStatus {
    /// Parse status from string
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_lowercase().as_str() {
            "sat" => Some(Self::Sat),
            "unsat" => Some(Self::Unsat),
            "unknown" => Some(Self::Unknown),
            _ => None,
        }
    }

    /// Convert to SMT-COMP format string
    #[must_use]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Sat => "sat",
            Self::Unsat => "unsat",
            Self::Unknown => "unknown",
        }
    }
}

/// A loaded benchmark with its content
#[derive(Debug, Clone)]
pub struct Benchmark {
    /// Metadata about the benchmark
    pub meta: BenchmarkMeta,
    /// Raw content of the benchmark file
    pub content: String,
}

/// Configuration for the benchmark loader
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoaderConfig {
    /// Root directory to search for benchmarks
    pub root_dir: PathBuf,
    /// File extension to look for (default: ".smt2")
    pub extension: String,
    /// Maximum file size to load (in bytes, default: 10MB)
    pub max_file_size: u64,
    /// Filter by specific logics (empty means all)
    pub logic_filter: Vec<String>,
    /// Maximum number of files to load (0 means unlimited)
    pub max_files: usize,
    /// Recursive search in subdirectories
    pub recursive: bool,
}

impl Default for LoaderConfig {
    fn default() -> Self {
        Self {
            root_dir: PathBuf::from("."),
            extension: ".smt2".to_string(),
            max_file_size: 10 * 1024 * 1024, // 10MB
            logic_filter: Vec::new(),
            max_files: 0, // unlimited
            recursive: true,
        }
    }
}

impl LoaderConfig {
    /// Create a new config with the given root directory
    #[must_use]
    pub fn new(root_dir: impl Into<PathBuf>) -> Self {
        Self {
            root_dir: root_dir.into(),
            ..Default::default()
        }
    }

    /// Set the extension filter
    #[must_use]
    pub fn with_extension(mut self, ext: impl Into<String>) -> Self {
        self.extension = ext.into();
        self
    }

    /// Set the maximum file size
    #[must_use]
    pub fn with_max_file_size(mut self, size: u64) -> Self {
        self.max_file_size = size;
        self
    }

    /// Set the logic filter
    #[must_use]
    pub fn with_logics(mut self, logics: Vec<String>) -> Self {
        self.logic_filter = logics;
        self
    }

    /// Set the maximum number of files
    #[must_use]
    pub fn with_max_files(mut self, max: usize) -> Self {
        self.max_files = max;
        self
    }

    /// Set whether to search recursively
    #[must_use]
    pub fn with_recursive(mut self, recursive: bool) -> Self {
        self.recursive = recursive;
        self
    }
}

/// Benchmark loader for discovering and loading SMT-LIB2 files
pub struct Loader {
    config: LoaderConfig,
    cache: Option<Arc<ParseCache>>,
}

impl Loader {
    /// Create a new loader with the given configuration
    #[must_use]
    pub fn new(config: LoaderConfig) -> Self {
        Self {
            config,
            cache: None,
        }
    }

    /// Create a loader with default configuration for the given directory
    #[must_use]
    pub fn for_directory(dir: impl Into<PathBuf>) -> Self {
        Self::new(LoaderConfig::new(dir))
    }

    /// Attach a parse-result cache to this loader.
    ///
    /// When a cache is attached, calls to [`Loader::load`], [`Loader::load_file`]
    /// and [`Loader::load_cached`] will consult and populate the cache. The
    /// cache is keyed on path and validated against file `mtime` + `file_size`
    /// to avoid returning stale content after the underlying file is modified.
    ///
    /// The same [`ParseCache`] may be shared between many [`Loader`]s.
    #[must_use]
    pub fn with_cache(mut self, cache: Arc<ParseCache>) -> Self {
        self.cache = Some(cache);
        self
    }

    /// Returns the attached cache, if any.
    #[must_use]
    pub fn cache(&self) -> Option<&Arc<ParseCache>> {
        self.cache.as_ref()
    }

    /// Discover all benchmark files matching the configuration
    pub fn discover(&self) -> LoaderResult<Vec<BenchmarkMeta>> {
        let mut benchmarks = Vec::new();
        let mut walker = WalkDir::new(&self.config.root_dir);

        if !self.config.recursive {
            walker = walker.max_depth(1);
        }

        for entry in walker {
            let entry = entry?;
            let path = entry.path();

            // Check if it's a file with the right extension
            if !path.is_file() {
                continue;
            }
            if path
                .extension()
                .is_none_or(|ext| ext != self.config.extension.trim_start_matches('.'))
            {
                continue;
            }

            // Check file size
            let metadata = fs::metadata(path)?;
            if metadata.len() > self.config.max_file_size {
                continue;
            }

            // Extract metadata from path and file
            let meta = self.extract_metadata(path, metadata.len())?;

            // Apply logic filter
            if !self.config.logic_filter.is_empty() {
                if let Some(ref logic) = meta.logic {
                    if !self.config.logic_filter.contains(logic) {
                        continue;
                    }
                } else {
                    continue; // Skip files without logic if filter is set
                }
            }

            benchmarks.push(meta);

            // Check max files limit
            if self.config.max_files > 0 && benchmarks.len() >= self.config.max_files {
                break;
            }
        }

        Ok(benchmarks)
    }

    /// Discover and group benchmarks by logic
    pub fn discover_by_logic(&self) -> LoaderResult<HashMap<String, Vec<BenchmarkMeta>>> {
        let benchmarks = self.discover()?;
        let mut by_logic: HashMap<String, Vec<BenchmarkMeta>> = HashMap::new();

        for bench in benchmarks {
            let logic = bench.logic.clone().unwrap_or_else(|| "UNKNOWN".to_string());
            by_logic.entry(logic).or_default().push(bench);
        }

        Ok(by_logic)
    }

    /// Load a benchmark file given its metadata.
    ///
    /// If a cache is attached via [`Loader::with_cache`], this consults the
    /// cache first and only re-reads the file on a miss. The returned
    /// [`Benchmark`] is cloned out of the cached `Arc` to preserve the
    /// existing by-value API; callers that want to share the `Arc` (e.g., for
    /// pointer-identity checks or to skip cloning the file content) should
    /// use [`Loader::load_cached`] instead.
    pub fn load(&self, meta: &BenchmarkMeta) -> LoaderResult<Benchmark> {
        let shared = self.load_cached(meta)?;
        Ok((*shared).clone())
    }

    /// Load a benchmark file directly from path.
    ///
    /// Honors the attached cache, if any.
    pub fn load_file(&self, path: impl AsRef<Path>) -> LoaderResult<Benchmark> {
        let path = path.as_ref();
        let metadata = fs::metadata(path)?;
        let meta = self.extract_metadata(path, metadata.len())?;
        self.load(&meta)
    }

    /// Load a benchmark and return the shared [`Arc<Benchmark>`].
    ///
    /// When a cache is attached and hits, the returned `Arc` points to the
    /// same allocation as the cached entry – callers can compare pointer
    /// identity via [`Arc::ptr_eq`] to verify a cache hit. Misses (or absence
    /// of a cache) produce a fresh `Arc` wrapping the newly parsed benchmark;
    /// the fresh value is inserted into the cache when one is present.
    ///
    /// Cache validity is checked against the file's current `mtime` and size;
    /// a mismatch (or an `mtime` that the platform cannot report) triggers a
    /// fresh read. In the latter case, the freshly loaded benchmark is not
    /// written back into the cache so subsequent calls do not thrash.
    pub fn load_cached(&self, meta: &BenchmarkMeta) -> LoaderResult<Arc<Benchmark>> {
        let path = meta.path.as_path();

        if let Some(cache) = self.cache.as_ref()
            && let Some(key) = cache_key_for(path)
            && let Some(hit) = cache.get(path, key.mtime, key.size)
        {
            return Ok(hit);
        }

        let content = fs::read_to_string(path)?;
        let mut loaded_meta = meta.clone();
        loaded_meta.structural_features = Some(extract_structural_features(&content));
        let benchmark = Arc::new(Benchmark {
            meta: loaded_meta,
            content,
        });

        if let Some(cache) = self.cache.as_ref()
            && let Some(key) = cache_key_for(path)
        {
            cache.insert(
                path.to_path_buf(),
                key.mtime,
                key.size,
                Arc::clone(&benchmark),
            );
        }

        Ok(benchmark)
    }

    /// Extract metadata from a benchmark file
    fn extract_metadata(&self, path: &Path, file_size: u64) -> LoaderResult<BenchmarkMeta> {
        // Read content once for logic detection, status extraction, and structural
        // feature extraction, to avoid re-reading the file multiple times.
        let content = fs::read_to_string(path).ok();

        let logic = self.extract_logic_from_path_with_content(path, content.as_deref());
        let category = self.extract_category_from_path(path);

        // For expected status, try to extract from filename or read file header.
        let expected_status = self.extract_expected_status_with_content(path, content.as_deref());

        // Extract structural features if content is available.
        let structural_features = content.as_deref().map(extract_structural_features);

        Ok(BenchmarkMeta {
            path: path.to_path_buf(),
            logic,
            expected_status,
            file_size,
            category,
            structural_features,
        })
    }

    /// Extract logic from path, using pre-read content when available.
    fn extract_logic_from_path_with_content(
        &self,
        path: &Path,
        content: Option<&str>,
    ) -> Option<String> {
        self.extract_logic_from_path_impl(path, content)
    }

    /// Used by the tests below only (the loader itself reads the logic from
    /// pre-read content).
    #[cfg(test)]
    /// Extract logic from path (e.g., /benchmarks/QF_LIA/sat/test.smt2 -> QF_LIA).
    ///
    /// Also used by the test helpers that call this directly on a path.
    fn extract_logic_from_path(&self, path: &Path) -> Option<String> {
        let content = fs::read_to_string(path).ok();
        self.extract_logic_from_path_impl(path, content.as_deref())
    }
    /// Core implementation that works with either pre-read or freshly read content.
    fn extract_logic_from_path_impl(&self, path: &Path, content: Option<&str>) -> Option<String> {
        // Common SMT-COMP logics
        let known_logics = [
            "ALIA",
            "AUFLIA",
            "AUFLIRA",
            "AUFNIRA",
            "BV",
            "LIA",
            "LRA",
            "NIA",
            "NRA",
            "QF_ABV",
            "QF_ALIA",
            "QF_AUFBV",
            "QF_AUFLIA",
            "QF_AX",
            "QF_BV",
            "QF_BVFP",
            "QF_DT",
            "QF_FP",
            "QF_IDL",
            "QF_LIA",
            "QF_LIRA",
            "QF_LRA",
            "QF_NIA",
            "QF_NIRA",
            "QF_NRA",
            "QF_RDL",
            "QF_S",
            "QF_SLIA",
            "QF_UF",
            "QF_UFBV",
            "QF_UFIDL",
            "QF_UFLIA",
            "QF_UFLRA",
            "QF_UFNIA",
            "QF_UFNRA",
            "UF",
            "UFBV",
            "UFDT",
            "UFIDL",
            "UFLIA",
            "UFLRA",
            "UFNIA",
        ];

        for component in path.components() {
            let s = component.as_os_str().to_string_lossy();
            if known_logics.contains(&s.as_ref()) {
                return Some(s.to_string());
            }
        }

        // Also try to read from file header – first the explicit
        // `(set-logic ...)` directive, then fall back to the automatic
        // theory-feature detector when no directive is present.
        if let Some(src) = content {
            if let Some(explicit) = Self::extract_logic_from_content(src) {
                return Some(explicit);
            }
            // No explicit header – let the logic detector infer one from
            // the theory keywords present in the benchmark source.
            let detected = crate::logic_detector::detect_logic(src);
            // The detector never returns an empty string; treat the "ALL"
            // fallback as a real inference rather than "unknown" so
            // downstream consumers see a concrete logic name.
            if !detected.is_empty() {
                return Some(detected);
            }
        }

        None
    }

    /// Extract logic from file content (set-logic command)
    fn extract_logic_from_content(content: &str) -> Option<String> {
        for line in content.lines().take(50) {
            // Check first 50 lines
            let trimmed = line.trim();
            if trimmed.starts_with("(set-logic") {
                // Extract logic name: (set-logic QF_LIA)
                if let Some(start) = trimmed.find("set-logic") {
                    let rest = &trimmed[start + 9..];
                    let logic = rest.trim().trim_start_matches(|c: char| c.is_whitespace());
                    let logic = logic.trim_end_matches(')').trim();
                    if !logic.is_empty() {
                        return Some(logic.to_string());
                    }
                }
            }
        }
        None
    }

    /// Extract category from path structure
    fn extract_category_from_path(&self, path: &Path) -> Option<String> {
        let relative = path.strip_prefix(&self.config.root_dir).ok()?;
        let components: Vec<_> = relative
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .collect();

        // Skip the last component (filename) and first (logic)
        if components.len() >= 2 {
            let category_parts: Vec<_> = components[..components.len() - 1].to_vec();
            Some(category_parts.join("/"))
        } else {
            None
        }
    }

    /// Extract expected status from filename or content, reusing pre-read content.
    fn extract_expected_status_with_content(
        &self,
        path: &Path,
        content: Option<&str>,
    ) -> Option<ExpectedStatus> {
        // Check filename for hints
        if let Some(stem) = path.file_stem() {
            let name = stem.to_string_lossy().to_lowercase();
            if name.contains("sat") && !name.contains("unsat") {
                return Some(ExpectedStatus::Sat);
            }
            if name.contains("unsat") {
                return Some(ExpectedStatus::Unsat);
            }
        }

        // Check parent directory
        if let Some(parent) = path.parent()
            && let Some(dir_name) = parent.file_name()
        {
            let name = dir_name.to_string_lossy().to_lowercase();
            if name == "sat" {
                return Some(ExpectedStatus::Sat);
            }
            if name == "unsat" {
                return Some(ExpectedStatus::Unsat);
            }
        }

        // Check file content for status annotation using pre-read content if available.
        if let Some(src) = content {
            return Self::extract_status_from_content(src);
        }

        None
    }

    /// Extract expected status from file content (SMT-LIB :status info)
    fn extract_status_from_content(content: &str) -> Option<ExpectedStatus> {
        for line in content.lines().take(50) {
            let trimmed = line.trim();
            // Look for (set-info :status sat/unsat/unknown)
            if trimmed.starts_with("(set-info :status") {
                let rest = trimmed.trim_start_matches("(set-info :status").trim();
                let status = rest.trim_end_matches(')').trim();
                return ExpectedStatus::parse(status);
            }
        }
        None
    }
}

/// Validation tuple stored alongside each cached benchmark.
#[derive(Debug, Clone, Copy)]
struct CacheKey {
    mtime: SystemTime,
    size: u64,
}

/// Retrieve the freshness key for `path`.
///
/// Returns `None` if the filesystem cannot report either the file size or the
/// last-modified time. Such files cannot be safely cached (we would risk
/// returning stale content on re-reads), so the loader treats them as
/// uncacheable.
fn cache_key_for(path: &Path) -> Option<CacheKey> {
    let metadata = fs::metadata(path).ok()?;
    let mtime = metadata.modified().ok()?;
    Some(CacheKey {
        mtime,
        size: metadata.len(),
    })
}

/// Entry stored in the [`ParseCache`] alongside its freshness key.
#[derive(Debug, Clone)]
struct CachedEntry {
    mtime: SystemTime,
    size: u64,
    benchmark: Arc<Benchmark>,
}

/// Bounded, thread-safe LRU cache of parsed SMT-LIB benchmarks.
///
/// The cache is keyed by [`PathBuf`] and validated against the file's last
/// modified time and size so that in-place edits of a benchmark invalidate
/// the cached entry. Inserting a fresh value for an existing path replaces
/// the previous entry in-place, and exceeding the capacity evicts the
/// least-recently-used entry.
///
/// The cache is intended to be wrapped in an [`Arc`] and shared between
/// multiple [`Loader`] instances (e.g., one per worker thread in a parallel
/// runner). All state lives behind a single [`Mutex`]; contention is minimal
/// in practice because the critical section only covers LRU bookkeeping,
/// not file I/O.
#[derive(Debug)]
pub struct ParseCache {
    inner: Mutex<LruCache<PathBuf, CachedEntry>>,
}

impl ParseCache {
    /// Create a cache sized for [`DEFAULT_PARSE_CACHE_CAPACITY`] entries.
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_PARSE_CACHE_CAPACITY)
    }

    /// Create a cache with the given capacity in entries.
    ///
    /// A capacity of zero is silently promoted to one so that the underlying
    /// [`LruCache`] always has a valid [`NonZeroUsize`] bound.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        let cap = NonZeroUsize::new(capacity).unwrap_or(NonZeroUsize::MIN);
        Self {
            inner: Mutex::new(LruCache::new(cap)),
        }
    }

    /// Capacity (maximum entries) of the cache.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.lock_inner()
            .as_ref()
            .map(|guard| guard.cap().get())
            .unwrap_or(0)
    }

    /// Current number of entries in the cache.
    #[must_use]
    pub fn len(&self) -> usize {
        self.lock_inner()
            .as_ref()
            .map(|guard| guard.len())
            .unwrap_or(0)
    }

    /// Whether the cache is empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Drop all cached entries.
    pub fn clear(&self) {
        if let Ok(mut guard) = self.inner.lock() {
            guard.clear();
        }
    }

    /// Look up a cached benchmark by path.
    ///
    /// Returns a shared [`Arc<Benchmark>`] only when the cached entry's
    /// `mtime` and size match `expected_mtime` / `expected_size`. On a
    /// freshness mismatch the stale entry is evicted so the next call will
    /// parse fresh content.
    ///
    /// `get` touches the LRU recency of the returned entry – repeated hits
    /// keep a hot benchmark from being evicted.
    pub fn get(
        &self,
        path: &Path,
        expected_mtime: SystemTime,
        expected_size: u64,
    ) -> Option<Arc<Benchmark>> {
        let mut guard = self.lock_inner()?;
        // Borrow checker: we need to compare the stored key, then conditionally pop.
        {
            let entry = guard.get(path)?;
            if entry.mtime == expected_mtime && entry.size == expected_size {
                return Some(Arc::clone(&entry.benchmark));
            }
        }
        // Stale: evict so a subsequent insert refreshes it.
        guard.pop(path);
        None
    }

    /// Insert (or refresh) a cached benchmark for `path`.
    ///
    /// Overwrites any existing entry for the same path. If capacity is
    /// exhausted the least-recently-used entry is evicted.
    pub fn insert(&self, path: PathBuf, mtime: SystemTime, size: u64, benchmark: Arc<Benchmark>) {
        if let Some(mut guard) = self.lock_inner() {
            guard.put(
                path,
                CachedEntry {
                    mtime,
                    size,
                    benchmark,
                },
            );
        }
    }

    fn lock_inner(&self) -> Option<std::sync::MutexGuard<'_, LruCache<PathBuf, CachedEntry>>> {
        self.inner.lock().ok()
    }
}

impl Default for ParseCache {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
