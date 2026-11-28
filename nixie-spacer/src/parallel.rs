//! Parallel frame solving for Spacer.
//!
//! This module provides infrastructure for parallel processing of frames
//! and proof obligations, improving performance on multi-core systems.
//!
//! Reference: Z3's parallel PDR and portfolio approaches

use crate::chc::{ChcSystem, PredId};
use crate::frames::{FrameManager, LemmaId};
use crate::pob::PobId;
use crate::smt::{SmtSolver, build_frame_formula};
use nixie_core::TermManager;
use nixie_time::Duration;
use std::sync::{Arc, Mutex};
use std::thread;
use thiserror::Error;
use tracing::{debug, trace};

/// Errors that can occur in parallel solving
#[derive(Error, Debug)]
pub enum ParallelError {
    /// Thread pool error
    #[error("thread pool error: {0}")]
    ThreadPool(String),
    /// Synchronization error
    #[error("synchronization error: {0}")]
    Sync(String),
    /// Worker timeout
    #[error("worker timeout")]
    Timeout,
}

/// Configuration for parallel solving
#[derive(Debug, Clone)]
pub struct ParallelConfig {
    /// Number of worker threads (0 = auto-detect)
    pub num_workers: usize,
    /// Enable parallel frame propagation
    pub parallel_propagation: bool,
    /// Enable parallel POB blocking
    pub parallel_blocking: bool,
    /// Maximum queue size per worker
    pub max_queue_size: usize,
}

impl Default for ParallelConfig {
    fn default() -> Self {
        Self {
            num_workers: 0, // Auto-detect
            parallel_propagation: true,
            parallel_blocking: true,
            max_queue_size: 1000,
        }
    }
}

/// Work item for parallel processing
#[derive(Debug, Clone)]
pub enum WorkItem {
    /// Propagate a lemma to higher frames
    PropagateLemma {
        /// The predicate the lemma belongs to (`LemmaId`s are only unique
        /// *within* a single predicate's frame sequence, so the predicate
        /// must be known to look the lemma up at all).
        pred: PredId,
        /// Lemma to propagate
        lemma_id: LemmaId,
        /// Starting frame level
        from_level: u32,
    },
    /// Block a proof obligation
    BlockPob {
        /// POB to block
        pob_id: PobId,
    },
    /// Check subsumption between lemmas
    CheckSubsumption {
        /// First lemma
        lemma_a: LemmaId,
        /// Second lemma
        lemma_b: LemmaId,
    },
}

/// Result of processing a work item
#[derive(Debug, Clone)]
pub enum WorkResult {
    /// Lemma successfully propagated
    LemmaPropagated {
        /// Lemma ID
        lemma_id: LemmaId,
        /// New frame level
        new_level: u32,
    },
    /// POB successfully blocked
    PobBlocked {
        /// POB ID
        pob_id: PobId,
        /// Blocking lemma
        lemma_id: LemmaId,
    },
    /// Subsumption check result
    Subsumed {
        /// The subsumed lemma (can be removed)
        subsumed: LemmaId,
        /// The subsuming lemma
        subsuming: LemmaId,
    },
    /// The check ran successfully but the lemma is not (yet) inductive at
    /// the target level, so it was not propagated. This is a normal,
    /// expected outcome -- distinct from [`WorkResult::Failed`], which
    /// signals the check itself could not be completed.
    NotInductive {
        /// Lemma ID
        lemma_id: LemmaId,
    },
    /// Work item failed
    Failed {
        /// Error message
        error: String,
    },
}

/// Parallel work queue
pub struct WorkQueue {
    /// Work items to process
    items: Arc<Mutex<Vec<WorkItem>>>,
    /// Results from workers
    results: Arc<Mutex<Vec<WorkResult>>>,
    /// Configuration
    config: ParallelConfig,
}

impl WorkQueue {
    /// Create a new work queue
    pub fn new(config: ParallelConfig) -> Self {
        Self {
            items: Arc::new(Mutex::new(Vec::new())),
            results: Arc::new(Mutex::new(Vec::new())),
            config,
        }
    }

    /// Add a work item to the queue
    pub fn enqueue(&self, item: WorkItem) -> Result<(), ParallelError> {
        let mut items = self
            .items
            .lock()
            .map_err(|e| ParallelError::Sync(e.to_string()))?;

        if items.len() >= self.config.max_queue_size {
            return Err(ParallelError::Sync("queue full".to_string()));
        }

        items.push(item);
        Ok(())
    }

    /// Dequeue a work item (returns None if queue is empty)
    pub fn dequeue(&self) -> Result<Option<WorkItem>, ParallelError> {
        let mut items = self
            .items
            .lock()
            .map_err(|e| ParallelError::Sync(e.to_string()))?;

        Ok(items.pop())
    }

    /// Add a result
    pub fn add_result(&self, result: WorkResult) -> Result<(), ParallelError> {
        let mut results = self
            .results
            .lock()
            .map_err(|e| ParallelError::Sync(e.to_string()))?;

        results.push(result);
        Ok(())
    }

    /// Get all results and clear the result queue
    pub fn drain_results(&self) -> Result<Vec<WorkResult>, ParallelError> {
        let mut results = self
            .results
            .lock()
            .map_err(|e| ParallelError::Sync(e.to_string()))?;

        Ok(std::mem::take(&mut *results))
    }

    /// Check if queue is empty
    pub fn is_empty(&self) -> bool {
        self.items
            .lock()
            .map(|items| items.is_empty())
            .unwrap_or(true)
    }

    /// Get queue size
    pub fn size(&self) -> usize {
        self.items.lock().map(|items| items.len()).unwrap_or(0)
    }
}

/// Parallel frame solver
pub struct ParallelFrameSolver {
    /// Configuration
    config: ParallelConfig,
    /// Work queue
    queue: WorkQueue,
    /// Number of active workers
    active_workers: Arc<Mutex<usize>>,
}

impl ParallelFrameSolver {
    /// Create a new parallel frame solver
    pub fn new(config: ParallelConfig) -> Self {
        let queue = WorkQueue::new(config.clone());
        Self {
            config,
            queue,
            active_workers: Arc::new(Mutex::new(0)),
        }
    }

    /// Get the number of worker threads to use
    fn num_workers(&self) -> usize {
        if self.config.num_workers > 0 {
            self.config.num_workers
        } else {
            // Auto-detect: use number of CPUs
            thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4)
        }
    }

    /// Spawn worker threads
    pub fn spawn_workers<F>(
        &self,
        worker_fn: F,
    ) -> Result<Vec<thread::JoinHandle<()>>, ParallelError>
    where
        F: Fn(WorkItem) -> WorkResult + Send + Sync + 'static + Clone,
    {
        let num_workers = self.num_workers();
        let mut handles = Vec::new();

        debug!("Spawning {} worker threads", num_workers);

        for worker_id in 0..num_workers {
            let queue = self.queue.items.clone();
            let results = self.queue.results.clone();
            let active_workers = self.active_workers.clone();
            let worker_fn = worker_fn.clone();

            let handle = thread::spawn(move || {
                trace!("Worker {} started", worker_id);

                // Increment active worker count
                if let Ok(mut count) = active_workers.lock() {
                    *count += 1;
                }

                loop {
                    // Try to get work item
                    let work_item = {
                        let mut items = match queue.lock() {
                            Ok(items) => items,
                            Err(e) => {
                                debug!("Worker {} failed to lock queue: {}", worker_id, e);
                                break;
                            }
                        };
                        items.pop()
                    };

                    match work_item {
                        Some(item) => {
                            trace!("Worker {} processing item: {:?}", worker_id, item);
                            let result = worker_fn(item);

                            // Add result
                            if let Ok(mut res) = results.lock() {
                                res.push(result);
                            }
                        }
                        None => {
                            // No work available, sleep briefly
                            thread::sleep(Duration::from_millis(10));

                            // Check if we should exit
                            // In a real implementation, we'd have a shutdown signal
                            break;
                        }
                    }
                }

                // Decrement active worker count
                if let Ok(mut count) = active_workers.lock() {
                    *count -= 1;
                }

                trace!("Worker {} finished", worker_id);
            });

            handles.push(handle);
        }

        Ok(handles)
    }

    /// Process work items in parallel
    pub fn process_parallel<F>(
        &self,
        items: Vec<WorkItem>,
        worker_fn: F,
    ) -> Result<Vec<WorkResult>, ParallelError>
    where
        F: Fn(WorkItem) -> WorkResult + Send + Sync + 'static + Clone,
    {
        // Add items to queue
        for item in items {
            self.queue.enqueue(item)?;
        }

        // Spawn workers
        let handles = self.spawn_workers(worker_fn)?;

        // Wait for workers to complete
        for handle in handles {
            handle
                .join()
                .map_err(|_| ParallelError::ThreadPool("worker thread panicked".to_string()))?;
        }

        // Collect results
        self.queue.drain_results()
    }

    /// Get the work queue
    pub fn queue(&self) -> &WorkQueue {
        &self.queue
    }

    /// Get active worker count
    pub fn active_workers(&self) -> usize {
        self.active_workers.lock().map(|c| *c).unwrap_or(0)
    }
}

/// Lemma propagation helper.
///
/// Despite the name (kept for API stability), lemma propagation itself
/// runs sequentially -- see [`Self::propagate_lemmas`] for why -- so this
/// no longer holds a [`ParallelFrameSolver`]; `config` is retained for
/// any future work-item kind this type grows that genuinely can run on
/// the worker-thread pool.
pub struct ParallelPropagator {}

impl ParallelPropagator {
    /// Create a new parallel propagator
    pub fn new(_config: ParallelConfig) -> Self {
        Self {}
    }

    /// Propagate lemmas, checking genuine inductiveness via
    /// [`SmtSolver::is_lemma_inductive`] for each one.
    ///
    /// This used to report every lemma as `LemmaPropagated` unconditionally
    /// (a placeholder that never actually checked whether the lemma held
    /// at the higher level), which is unsound: it would let a
    /// non-inductive lemma get bumped to a frame it does not actually
    /// hold at, corrupting frame invariants and potentially causing a
    /// false fixpoint declaration.
    ///
    /// Note on "parallel": genuine SMT-backed inductiveness checking
    /// needs mutable, sequential access to a single [`TermManager`] (term
    /// interning is not thread-safe here), so -- unlike
    /// [`ParallelFrameSolver::process_parallel`]'s generic worker-thread
    /// dispatch used elsewhere in this module -- these checks run
    /// sequentially on the caller's thread. Running them one at a time
    /// with a correct answer is preferable to a "parallel" facade that
    /// cannot actually check anything.
    pub fn propagate_lemmas(
        &self,
        terms: &mut TermManager,
        system: &ChcSystem,
        frames: &FrameManager,
        lemmas: Vec<(PredId, LemmaId, u32)>,
    ) -> Result<Vec<WorkResult>, ParallelError> {
        let mut results = Vec::with_capacity(lemmas.len());

        for (pred, lemma_id, from_level) in lemmas {
            let Some(lemma_formula) = frames
                .get(pred)
                .and_then(|pred_frames| pred_frames.get_lemma(lemma_id))
                .map(|lemma| lemma.formula)
            else {
                results.push(WorkResult::Failed {
                    error: format!("lemma {lemma_id:?} not found for predicate {pred:?}"),
                });
                continue;
            };

            let frame_formula = build_frame_formula(terms, frames, pred, from_level);
            let mut smt = SmtSolver::new(terms, system);
            match smt.is_lemma_inductive(pred, lemma_formula, from_level, frame_formula) {
                Ok(true) => results.push(WorkResult::LemmaPropagated {
                    lemma_id,
                    new_level: from_level + 1,
                }),
                Ok(false) => results.push(WorkResult::NotInductive { lemma_id }),
                Err(e) => results.push(WorkResult::Failed {
                    error: e.to_string(),
                }),
            }
        }

        Ok(results)
    }
}

#[cfg(test)]
mod tests;
