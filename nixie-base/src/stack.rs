//! The stack budget: the one guard a recursive walker can afford.
//!
//! A walker that recurses on its input goes as deep as the input, and a
//! stack that runs out ends the process – `abort`, in every profile that
//! ships (`release` is `panic = "abort"`, and an overflow is not even a
//! panic) – where `spec/system/solver.md` §3 promises that a budget ends in
//! a verdict.  A recursion that cannot be a loop checks this budget as its
//! first statement:
//!
//! ```
//! use nixie_base::{stack::StackBudget, stack_guard};
//!
//! fn depth_of(value: u64) -> u32 {
//!     stack_guard!(0);
//!     if value == 0 { 0 } else { 1 + depth_of(value - 1) }
//! }
//! # let _ = StackBudget::can_recurse();
//! # assert_eq!(depth_of(3), 3);
//! ```
//!
//! [`StackBudget::can_recurse`] is `true` while the thread has, below the
//! shallowest frame that has ever asked, the budget's bytes of stack to
//! spend.  When it turns `false` the walker returns a well-formed stand-in –
//! as its first statement, so before it memoises anything – and the walk
//! unwinds; the operation's top level then finds [`StackBudget::exhausted`]
//! set, answers `unknown` with the reason `stack budget exhausted` and
//! discards whatever the stand-ins produced.  Nothing panics, nothing is
//! aborted, and no cache holds a stand-in.
//!
//! # How it measures
//!
//! By address arithmetic, with no operating-system call and no `unsafe`:
//! the address of a local of `can_recurse` against the highest such address
//! seen on the thread, the *anchor*.  The anchor is the shallowest frame
//! that has asked, so a check entered from deep inside an application counts
//! from there, and a later check entered higher counts from higher.  On the
//! targets the solver builds for the stack descends; on one where it
//! ascends every frame looks like the anchor's, the stack spent reads as
//! zero, and the budget never refuses – the guard fails open, never shut.
//!
//! # What it does not know
//!
//! The thread's real stack size.  A thread smaller than the budget overflows
//! before the budget refuses, so the one who creates a thread sets its
//! budget ([`StackBudget::set_limit`]): the CLI does, from `NIXIE_STACK_MB`,
//! and a test does for the small stacks it spawns.  The default,
//! [`DEFAULT_LIMIT`], is chosen for Rust's own threads, a
//! spawned one's 2 MiB and the main thread's 8 MiB: 1 MiB; four times that
//! in a debug build, where a frame is four to five times the size; and on
//! `wasm32` 768 KiB, for the module's 1 MiB stack.  (`NIXIE_STACK_REPORT=1`
//! on the CLI prints the high-water mark of a run: what a floor is measured
//! with.)
//!
//! What a budget is *for*, measured: the walkers over a goal's Boolean
//! structure run on explicit stacks and spent about 50 KiB on every goal
//! tried, whatever its depth; a bit-vector adder chain through the ring-polynomial
//! rewriter costs about 200 bytes a level natively and 290 on `wasm32`, and
//! 5,000 levels of it overflowed a 2 MiB stack – `abort`, in every profile
//! – before the budget, and now end in `unknown`.
//!
//! The budget is a property of the thread, not of a solver: two solvers on
//! one thread share the stack and so the budget.  That is why it lives
//! where it does (ADR 0025's second stateless kind, a recursion-depth guard)
//! and why `exhausted` is taken, not merely read: an operation that finds
//! it set converts its own result and clears it.

/// The stack a check may spend below its shallowest frame unless the one who
/// created the thread says otherwise ([`StackBudget::set_limit`]).
#[cfg(all(not(target_arch = "wasm32"), not(debug_assertions)))]
pub const DEFAULT_LIMIT: usize = 1024 * 1024;

/// The same in a debug build, where a frame is four to five times the size
/// of an optimized one: the context simplifier walks 512 levels deep on a
/// goal of four assertions, 917 KiB of debug stack against some 200 KiB of
/// optimized, and a budget tuned to optimized frames would refuse walks
/// debug builds have always made.
#[cfg(all(not(target_arch = "wasm32"), debug_assertions))]
pub const DEFAULT_LIMIT: usize = 4 * 1024 * 1024;

/// The same on `wasm32-unknown-unknown`, where the module's stack is the
/// target's 1 MiB, whatever the host: a walk is trapped past about 1,005 KiB
/// below the anchor (measured in V8: the anchor within a few KiB of the
/// stack's top, a bit-vector adder chain at 290 bytes a level), so the
/// default keeps a third of the stack above the refusal.
#[cfg(target_arch = "wasm32")]
pub const DEFAULT_LIMIT: usize = 768 * 1024;

/// Kept free below the deepest frame the budget admits: for the leaf work
/// done there – a format, a sort, a drop – and for the unwinding itself.
pub const RESERVE: usize = 128 * 1024;

#[cfg(feature = "std")]
mod cells {
    use core::cell::Cell;

    use super::DEFAULT_LIMIT;
    thread_local! {
        // stateless: a recursion-depth guard (ADR 0025's second kind).  The
        // stack is the thread's, so two solvers on one thread share the
        // budget as they share the stack; nothing of a solver's lives here.
        static ANCHOR: Cell<usize> = const { Cell::new(0) };
        // stateless: a recursion-depth guard (ADR 0025's second kind): the
        // size of the budget on this thread.
        static LIMIT: Cell<usize> = const { Cell::new(DEFAULT_LIMIT) };
        // stateless: a recursion-depth guard (ADR 0025's second kind):
        // whether a walker on this thread was refused a level and no
        // operation has taken it yet.
        static EXHAUSTED: Cell<bool> = const { Cell::new(false) };
        // stateless: a diagnostic counter (ADR 0025's first kind): the most
        // stack a walk on this thread has spent below the anchor.
        static HIGH_WATER: Cell<usize> = const { Cell::new(0) };
        // stateless: a diagnostic counter (ADR 0025's first kind): how many
        // levels were refused on this thread, taken or not.
        static REFUSALS: Cell<u64> = const { Cell::new(0) };
    }
    #[inline(always)]
    pub(super) fn anchor() -> usize {
        ANCHOR.with(|c| c.get())
    }
    #[inline(always)]
    pub(super) fn set_anchor(value: usize) {
        ANCHOR.with(|c| c.set(value))
    }
    #[inline(always)]
    pub(super) fn limit() -> usize {
        LIMIT.with(|c| c.get())
    }
    #[inline(always)]
    pub(super) fn set_limit(value: usize) {
        LIMIT.with(|c| c.set(value))
    }
    #[inline(always)]
    pub(super) fn exhausted() -> bool {
        EXHAUSTED.with(|c| c.get())
    }
    #[inline(always)]
    pub(super) fn set_exhausted(value: bool) {
        EXHAUSTED.with(|c| c.set(value))
    }
    #[inline(always)]
    pub(super) fn high_water() -> usize {
        HIGH_WATER.with(|c| c.get())
    }
    #[inline(always)]
    pub(super) fn set_high_water(value: usize) {
        HIGH_WATER.with(|c| c.set(value))
    }
    #[inline(always)]
    pub(super) fn add_refusal() {
        REFUSALS.with(|c| c.set(c.get() + 1))
    }
    pub(super) fn refusals() -> u64 {
        REFUSALS.with(|c| c.get())
    }
}

#[cfg(not(feature = "std"))]
mod cells {
    use crate::no_std::{LocalBool, LocalU64, LocalUsize};
    // stateless: a recursion-depth guard (ADR 0025's second kind); the one
    // thread there is shares it.
    pub(super) static ANCHOR: LocalUsize = LocalUsize::new(0);
    // stateless: a recursion-depth guard (ADR 0025's second kind): the size
    // of the budget.
    pub(super) static LIMIT: LocalUsize = LocalUsize::new(super::DEFAULT_LIMIT);
    // stateless: a recursion-depth guard (ADR 0025's second kind): whether a
    // walker was refused a level and no operation has taken it yet.
    pub(super) static EXHAUSTED: LocalBool = LocalBool::new(false);
    // stateless: a diagnostic counter (ADR 0025's first kind).
    pub(super) static HIGH_WATER: LocalUsize = LocalUsize::new(0);
    // stateless: a diagnostic counter (ADR 0025's first kind).
    pub(super) static REFUSALS: LocalU64 = LocalU64::new(0);
    #[inline(always)]
    pub(super) fn anchor() -> usize {
        ANCHOR.get()
    }
    #[inline(always)]
    pub(super) fn set_anchor(value: usize) {
        ANCHOR.set(value)
    }
    #[inline(always)]
    pub(super) fn limit() -> usize {
        LIMIT.get()
    }
    #[inline(always)]
    pub(super) fn set_limit(value: usize) {
        LIMIT.set(value)
    }
    #[inline(always)]
    pub(super) fn exhausted() -> bool {
        EXHAUSTED.get()
    }
    #[inline(always)]
    pub(super) fn set_exhausted(value: bool) {
        EXHAUSTED.set(value)
    }
    #[inline(always)]
    pub(super) fn high_water() -> usize {
        HIGH_WATER.get()
    }
    #[inline(always)]
    pub(super) fn set_high_water(value: usize) {
        HIGH_WATER.set(value)
    }
    #[inline(always)]
    pub(super) fn add_refusal() {
        REFUSALS.set(REFUSALS.get().wrapping_add(1))
    }
    pub(super) fn refusals() -> u64 {
        REFUSALS.get()
    }
}

/// The address of a local of the asking frame.
#[inline(always)]
fn here() -> usize {
    let probe = 0u8;
    core::ptr::addr_of!(probe) as usize
}

/// The thread's stack budget.
///
/// A namespace: every method is associated, and there is one budget per
/// thread.  See the [module documentation](self).
pub struct StackBudget;

impl StackBudget {
    /// How much stack a check may spend below its shallowest frame, on this
    /// thread, from now on.  The one who creates a thread calls this first
    /// thing on it, with the thread's size less what the thread's own frames
    /// keep.  [`exhausted`](Self::exhausted) is cleared: a new budget is a
    /// new start.
    pub fn set_limit(bytes: usize) {
        cells::set_limit(bytes);
        cells::set_exhausted(false);
    }

    /// The budget's size on this thread ([`DEFAULT_LIMIT`] unless
    /// [`set_limit`](Self::set_limit) said otherwise).
    pub fn limit() -> usize {
        cells::limit()
    }

    /// Whether the thread may recurse one more level.
    ///
    /// `true` while the stack spent below the anchor, plus [`RESERVE`], is
    /// within the limit.  The first `false` marks the thread's budget
    /// [`exhausted`](Self::exhausted) until an operation takes it.
    #[inline(always)]
    pub fn can_recurse() -> bool {
        let here = here();
        let used = cells::anchor().saturating_sub(here);
        if here > cells::anchor() {
            cells::set_anchor(here);
        }
        if used > cells::high_water() {
            cells::set_high_water(used);
        }
        let allowed = used + RESERVE <= cells::limit();
        if !allowed {
            cells::set_exhausted(true);
            cells::add_refusal();
        }
        allowed
    }

    /// The stack left to the budget at this frame: the limit less what is
    /// spent below the anchor, [`RESERVE`] included.  A
    /// diagnostic; the decision is [`can_recurse`](Self::can_recurse).
    pub fn remaining_bytes() -> usize {
        cells::limit().saturating_sub(cells::anchor().saturating_sub(here()))
    }

    /// The most stack a walk on this thread has spent below the anchor since
    /// [`reset_high_water`](Self::reset_high_water): what a run's floor is
    /// measured with.
    pub fn high_water() -> usize {
        cells::high_water()
    }

    /// Forgets the high-water mark.
    pub fn reset_high_water() {
        cells::set_high_water(0);
    }

    /// How many levels were refused on this thread since it started, taken
    /// or not: whether a run ever met its budget, when the budget's own mark
    /// has been spent.
    pub fn refusals() -> u64 {
        cells::refusals()
    }

    /// Whether a walker on this thread was refused a level and no operation
    /// has taken it yet.
    pub fn exhausted() -> bool {
        cells::exhausted()
    }

    /// [`exhausted`](Self::exhausted), and clears it: the caller is the
    /// operation that converts its result – a check that answers `unknown`
    /// with the reason `stack` – so the refusal is theirs and is spent.
    pub fn take_exhausted() -> bool {
        let was = cells::exhausted();
        cells::set_exhausted(false);
        was
    }
}

/// Refuse one more level of recursion when the thread's stack budget is
/// spent: the first statement of a recursive walker that cannot be a loop.
///
/// With an expression, it is the stand-in the walker returns; without, the
/// walker returns `()`.  The stand-in must be well-formed – what the
/// function returns when it has nothing to say – because the walk unwinds
/// through it; whether it is *right* does not matter, because the
/// operation's top level finds the budget exhausted and answers `unknown`.
///
/// ```
/// # use nixie_base::{stack::StackBudget, stack_guard};
/// fn sum_to(n: u64) -> u64 {
///     stack_guard!(0);
///     if n == 0 { 0 } else { n + sum_to(n - 1) }
/// }
/// # let _ = StackBudget::can_recurse();
/// # assert_eq!(sum_to(3), 6);
/// ```
#[macro_export]
macro_rules! stack_guard {
    () => {
        if !$crate::stack::StackBudget::can_recurse() {
            return;
        }
    };
    ($stand_in:expr) => {
        if !$crate::stack::StackBudget::can_recurse() {
            return $stand_in;
        }
    };
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// Every test gets a thread of its own with a stack of `kib` KiB, so the
    /// budget it sets is the budget of a stack the test knows the size of.
    #[expect(
        clippy::expect_used,
        reason = "a test's own thread: its spawn or its panic is the test's failure"
    )]
    fn on_thread<R: Send + 'static>(
        kib: usize,
        budget: usize,
        body: impl FnOnce() -> R + Send + 'static,
    ) -> R {
        std::thread::Builder::new()
            .stack_size(kib * 1024)
            .spawn(move || {
                StackBudget::set_limit(budget);
                body()
            })
            .expect("a test thread should spawn")
            .join()
            .expect("a test thread should not panic")
    }

    /// Recurses `n` levels or until the budget refuses; returns the levels
    /// reached.
    fn descend(n: u64) -> u64 {
        stack_guard!(0);
        if n == 0 { 0 } else { 1 + descend(n - 1) }
    }

    #[test]
    fn a_walk_within_the_budget_reaches_its_depth_and_exhausts_nothing() {
        on_thread(2048, 1024 * 1024, || {
            StackBudget::reset_high_water();
            assert!(StackBudget::can_recurse());
            assert_eq!(descend(10_000), 10_000);
            assert!(!StackBudget::exhausted());
            assert!(StackBudget::high_water() > 0, "the walk was measured");
            assert_eq!(
                StackBudget::remaining_bytes(),
                1024 * 1024,
                "back at the anchor"
            );
        });
    }

    #[test]
    fn a_walk_is_refused_before_the_stack_runs_out_and_the_refusal_is_taken_once() {
        on_thread(1024, 512 * 1024, || {
            StackBudget::reset_high_water();
            let reached = descend(u64::MAX);
            assert!(reached > 0, "some levels were allowed");
            assert!(StackBudget::exhausted(), "the refusal marked the budget");
            assert!(reached >= 1, "the refusal is not at the first level");
            let spent = StackBudget::high_water();
            assert!(
                spent <= 512 * 1024 - RESERVE + 16 * 1024,
                "the walk stopped at the budget ({spent} bytes spent)"
            );
            assert!(spent >= 512 * 1024 - RESERVE, "and not before it");
            assert!(StackBudget::take_exhausted(), "the operation takes it");
            assert!(!StackBudget::exhausted(), "and it is spent");
            assert!(!StackBudget::take_exhausted(), "once");
        });
    }

    #[test]
    fn a_new_budget_is_a_new_start_and_the_shallower_frame_counts_from_higher() {
        on_thread(2048, 256 * 1024, || {
            let _ = descend(u64::MAX);
            assert!(StackBudget::exhausted());
            StackBudget::set_limit(2 * 1024 * 1024);
            assert_eq!(StackBudget::limit(), 2 * 1024 * 1024);
            assert!(!StackBudget::exhausted(), "a new budget clears the mark");
            assert!(StackBudget::can_recurse(), "the shallow frame is admitted");
            assert_eq!(
                StackBudget::remaining_bytes(),
                2 * 1024 * 1024,
                "nothing is spent at the frame that set the budget"
            );
        });
    }

    #[test]
    fn a_budget_smaller_than_the_reserve_refuses_the_first_level() {
        on_thread(2048, 0, || {
            assert!(
                !StackBudget::can_recurse(),
                "nothing is left after the reserve"
            );
            assert!(StackBudget::exhausted());
            assert_eq!(descend(5), 0);
            assert_eq!(StackBudget::remaining_bytes(), 0);
        });
    }

    #[test]
    fn each_thread_has_its_own_budget() {
        on_thread(2048, 0, || assert!(!StackBudget::can_recurse()));
        on_thread(2048, 7 * 1024 * 1024, || {
            assert_eq!(StackBudget::limit(), 7 * 1024 * 1024);
            assert!(StackBudget::can_recurse());
            assert!(
                !StackBudget::exhausted(),
                "the other thread's refusal is not this one's"
            );
        });
    }

    #[test]
    fn a_guarded_walk_on_a_small_stack_stops_at_its_budget() {
        // The thread has 512 KiB and the budget admits 384 KiB of walk below
        // the frame that set it, 256 KiB past the reserve; an unguarded
        // recursion here overflows the thread.
        on_thread(512, 384 * 1024, || {
            let reached = descend(u64::MAX);
            assert!(reached > 0);
            assert!(StackBudget::high_water() >= 384 * 1024 - RESERVE);
            assert!(StackBudget::take_exhausted());
        });
    }
}
