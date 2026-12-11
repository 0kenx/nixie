//! The live dashboard (`nixie --dashboard`, feature `dashboard`): a page
//! served while the inputs are solved, showing the search's own counters and
//! able to pause it and to cancel it (issue #144).
//!
//! # What is on the page is the solver's
//!
//! Every number is read from the search that is running, or ran last – its
//! conflicts, decisions, propagations, restarts and clause counts, for the
//! solve in progress alone (a batch of inputs shows one solve at a time).
//! Nothing on the page is a placeholder, and a control is on it only if the
//! solver honours it: the restart schedule is adaptive and has no threshold
//! to set, so the page offers none.
//!
//! # How the controls reach the search
//!
//! The search polls a hook of this module's at most once per 256 loop
//! iterations ([`nixie_sat::Solver::set_poll`]). That one call is all three
//! controls. A **pause** is the hook not returning: it waits, on the
//! solver's own thread, until resumed. A **cancel** is a flag the solver
//! reads wherever it reads its wall-clock limit – the search loop, the
//! theory callbacks and the embedded bit-vector solves – and a raised flag
//! ends the check with `unknown`, as a spent budget does. The **stats** are
//! published from the same call, at most ten times a second.
//!
//! The CLI's DIMACS fast paths solve on a bare [`nixie_sat::Solver`] of
//! their own; [`arm_sat`] puts one under the same eye.
//!
//! Both are cooperative, and the page says so by what it can't do: a
//! preprocessing pass, a theory callback or an embedded solve that is under
//! way runs to its own end first, and a `--timeout` keeps counting through a
//! pause. A cancel is final for the check it cuts short, and it ends a
//! one-shot run; the REPL and `--watch` keep going, each later solve
//! cancellable on its own.

use axum::{
    Router,
    extract::{
        State,
        ws::{Message, WebSocket, WebSocketUpgrade},
    },
    response::{Html, IntoResponse},
    routing::get,
};
use nixie_sat::{SearchPoll, SearchProgress, SolverStats};
use nixie_solver::Context;
use serde::{Deserialize, Serialize};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};
use tokio::sync::broadcast;

/// How often the page is sent fresh counters while a search runs.
const PUBLISH_INTERVAL: Duration = Duration::from_millis(100);

/// How often a paused search looks at the flags again.
const PAUSE_TICK: Duration = Duration::from_millis(20);

/// Solver statistics for the dashboard: the search's own counters, for the
/// solve in progress (or the last one finished).
#[derive(Debug, Clone, Default, Serialize)]
pub struct DashboardStats {
    /// Number of conflicts
    pub conflicts: u64,
    /// Number of decisions
    pub decisions: u64,
    /// Number of propagations
    pub propagations: u64,
    /// Number of restarts
    pub restarts: u64,
    /// Number of learned clauses
    pub learned_clauses: u64,
    /// Number of deleted clauses
    pub deleted_clauses: u64,
    /// Memory usage in bytes
    pub memory_bytes: u64,
    /// Time elapsed in milliseconds
    pub time_elapsed_ms: u64,
    /// Current phase: `idle`, `loading` (a script is being read and
    /// asserted), `solving` (the search is polling), `done` or `cancelled`
    pub phase: String,
    /// Current decision level
    pub decision_level: u32,
    /// Average LBD of learned clauses
    pub avg_lbd: f64,
    /// Number of binary clauses
    pub binary_clauses: u64,
    /// Number of unit clauses
    pub unit_clauses: u64,
    /// Whether solving is paused
    pub paused: bool,
}

/// When the solve on the page started and ended; `ended` is `None` while it
/// runs, so the page's clock stops with the solve.
#[derive(Debug, Default)]
struct Timer {
    started: Option<Instant>,
    ended: Option<Instant>,
}

/// Dashboard state shared between the HTTP handlers and the search's poll.
#[derive(Debug)]
pub struct DashboardState {
    /// The feed every WebSocket client reads.
    tx: broadcast::Sender<DashboardStats>,
    /// The last statistics sent: what the page is shown when the search has
    /// nothing new to offer.
    latest: Mutex<DashboardStats>,
    /// Whether the search is paused, until resumed.
    paused: AtomicBool,
    /// The solver's interrupt flag. Raised by a cancel, it ends the running
    /// check with `unknown`; lowered when the next solve begins.
    cancelled: Arc<AtomicBool>,
    /// Whether a `--timeout` watchdog, not a cancel, raised `cancelled`: the
    /// bare SAT engines of the DIMACS fast paths share the one flag.
    timed_out: AtomicBool,
    /// A cancel ends a one-shot run: once set, no later script is started.
    run_cancelled: AtomicBool,
    /// The `--timeout` watchdog of the bare SAT engine being solved on, if
    /// one is armed: disarmed when that solve ends, so it can never raise
    /// the cancel flag of a later one.
    watchdog: Mutex<Option<Arc<AtomicBool>>>,
    phase: Mutex<String>,
    timer: Mutex<Timer>,
    /// The search's counters as the solve began: what the page's are counted
    /// from, so a batch shows the solve in progress rather than a running
    /// total.
    baseline: Mutex<SolverStats>,
    last_publish: Mutex<Option<Instant>>,
}

/// A mutex this module never lets panic a request or a search: a poisoned
/// lock is still a lock whose data is whole.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The dashboard this process solves under, set once by `--dashboard`.
static CURRENT: OnceLock<Arc<DashboardState>> = OnceLock::new();

/// Make `state` the dashboard this process solves under.
pub fn install(state: Arc<DashboardState>) {
    let _ = CURRENT.set(state);
}

/// The dashboard this process solves under, if `--dashboard` is serving one.
pub fn current() -> Option<&'static Arc<DashboardState>> {
    CURRENT.get()
}

/// Bind the dashboard on `port` and serve it until the process ends. The
/// bind is reported before the solve starts, so a port that cannot be
/// listened on is an error now rather than a dashboard nobody can reach.
pub async fn serve(state: Arc<DashboardState>, port: u16) -> std::io::Result<()> {
    let listener = tokio::net::TcpListener::bind(("0.0.0.0", port)).await?;
    tokio::spawn(async move {
        if let Err(e) = axum::serve(listener, app(state)).await {
            eprintln!("Dashboard server error: {e}");
        }
    });
    eprintln!("Dashboard at http://localhost:{port}");
    Ok(())
}

fn app(state: Arc<DashboardState>) -> Router {
    Router::new()
        .route("/", get(serve_dashboard))
        .route("/ws", get(websocket_handler))
        .route("/api/stats", get(get_stats))
        .route("/api/pause", get(pause_solver))
        .route("/api/resume", get(resume_solver))
        .route("/api/cancel", get(cancel_solver))
        .with_state(state)
}

impl DashboardState {
    /// Create a new dashboard state
    #[must_use]
    pub fn new() -> Arc<Self> {
        let (tx, _) = broadcast::channel(100);
        Arc::new(Self {
            tx,
            latest: Mutex::new(DashboardStats {
                phase: "idle".to_string(),
                ..Default::default()
            }),
            paused: AtomicBool::new(false),
            cancelled: Arc::new(AtomicBool::new(false)),
            timed_out: AtomicBool::new(false),
            run_cancelled: AtomicBool::new(false),
            watchdog: Mutex::new(None),
            phase: Mutex::new("idle".to_string()),
            timer: Mutex::new(Timer::default()),
            baseline: Mutex::new(SolverStats::default()),
            last_publish: Mutex::new(None),
        })
    }

    /// The flag the solver reads: raise it and the running check ends with
    /// `unknown`.
    pub fn cancel_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.cancelled)
    }

    /// The hook the searches poll: it waits out a pause, refuses on a
    /// cancel, and hands the page the live counters. It holds a handle on the
    /// dashboard, which outlives the process's solves.
    fn poll(self: &Arc<Self>) -> SearchPoll {
        let state = Arc::clone(self);
        SearchPoll::new(move |progress: &SearchProgress<'_>| state.tick(progress))
    }

    /// Put a solving context under the dashboard's eye: its searches read the
    /// cancel flag and poll the hook.
    pub fn attach(self: &Arc<Self>, ctx: &mut Context) {
        ctx.set_interrupt(self.cancel_flag());
        ctx.set_search_poll(Some(self.poll()));
    }

    /// Put a bare SAT engine under the dashboard's eye.
    ///
    /// The engine's interrupt is the dashboard's cancel flag and it polls the
    /// dashboard's hook. A `deadline` is watched on that same flag, and
    /// recorded as a timeout when it fires, so the solve is not taken for a
    /// cancelled one; the watchdog is disarmed when the solve ends
    /// ([`Self::finish`]), so one that outlives its solve does so as a
    /// sleeping thread and never as a cancel of the next.
    fn arm_sat(self: &Arc<Self>, sat: &mut nixie_sat::Solver, deadline: Option<Instant>) {
        let flag = self.cancel_flag();
        sat.set_interrupt(Arc::clone(&flag));
        sat.set_poll(Some(self.poll()));
        if let Some(deadline) = deadline {
            let armed = Arc::new(AtomicBool::new(true));
            *locked(&self.watchdog) = Some(Arc::clone(&armed));
            let state = Arc::clone(self);
            let raised = Arc::clone(&flag);
            std::thread::spawn(move || {
                let now = Instant::now();
                if now < deadline {
                    std::thread::sleep(deadline - now);
                }
                if armed.load(Ordering::Relaxed) {
                    state.timed_out.store(true, Ordering::Relaxed);
                    raised.store(true, Ordering::Relaxed);
                }
            });
        }
    }

    /// The poll's body.
    fn tick(&self, progress: &SearchProgress<'_>) -> bool {
        // A pause: the search stands still on this thread until resumed or
        // cancelled. The solver holds no lock of ours here, so the handlers
        // keep answering while it waits.
        while self.is_paused() && !self.is_cancelled() {
            std::thread::sleep(PAUSE_TICK);
        }
        if self.is_cancelled() {
            return true;
        }
        if self.due() {
            // Only the search loop calls here: its first poll is where a
            // solve stops loading and starts searching.
            if *locked(&self.phase) != "solving" {
                self.set_phase("solving");
            }
            self.publish(Some((progress.stats, progress.decision_level)));
        }
        false
    }

    /// Whether the counters are due on the page.
    fn due(&self) -> bool {
        locked(&self.last_publish).is_none_or(|last| last.elapsed() >= PUBLISH_INTERVAL)
    }

    /// A solve begins: its counters are counted from `baseline` and its clock
    /// from now, a cancel left over from the last solve is lowered, and a
    /// pause stays in force until resumed. It is `loading` until the search
    /// first polls.
    pub fn begin(&self, baseline: &SolverStats) {
        self.cancelled.store(false, Ordering::Relaxed);
        self.timed_out.store(false, Ordering::Relaxed);
        *locked(&self.baseline) = baseline.clone();
        *locked(&self.timer) = Timer {
            started: Some(Instant::now()),
            ended: None,
        };
        *locked(&self.last_publish) = None;
        self.set_phase("loading");
        self.publish(None);
    }

    /// A solve ended with these counters. Returns whether a cancel ended it,
    /// and if one did, ends the run with it: no later script of a one-shot
    /// run is started, and the pause – if the cancel found one – is over.
    pub fn finish(&self, stats: &SolverStats) -> bool {
        locked(&self.timer).ended = Some(Instant::now());
        if let Some(armed) = locked(&self.watchdog).take() {
            armed.store(false, Ordering::Relaxed);
        }
        let cancelled = self.is_cancelled() && !self.timed_out.load(Ordering::Relaxed);
        if cancelled {
            self.paused.store(false, Ordering::Relaxed);
            self.run_cancelled.store(true, Ordering::Relaxed);
        }
        self.set_phase(if cancelled { "cancelled" } else { "done" });
        self.publish(Some((stats, 0)));
        cancelled
    }

    /// Whether a cancel ended a solve of this run.
    pub fn run_cancelled(&self) -> bool {
        self.run_cancelled.load(Ordering::Relaxed)
    }

    /// Check if solving is paused
    #[must_use]
    pub fn is_paused(&self) -> bool {
        self.paused.load(Ordering::Relaxed)
    }

    /// Check whether a cancel is asked for and not yet answered.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Relaxed)
    }

    fn set_phase(&self, phase: &str) {
        *locked(&self.phase) = phase.to_string();
    }

    /// Get elapsed time in milliseconds: of the solve in progress, or up to
    /// the end of the last one.
    #[must_use]
    pub fn elapsed_ms(&self) -> u64 {
        let timer = locked(&self.timer);
        timer.started.map_or(0, |start| {
            timer
                .ended
                .map_or_else(|| start.elapsed(), |end| end - start)
                .as_millis() as u64
        })
    }

    /// The page's statistics: the search's `live` counters counted from the
    /// baseline, or the last ones sent; the flags and the clock as they are
    /// now.
    fn snapshot(&self, live: Option<(&SolverStats, u32)>) -> DashboardStats {
        let mut latest = locked(&self.latest);
        if let Some((live, decision_level)) = live {
            let base = locked(&self.baseline);
            let since = |now: u64, then: u64| now.saturating_sub(then);
            let learned = since(live.learned_clauses, base.learned_clauses);
            *latest = DashboardStats {
                conflicts: since(live.conflicts, base.conflicts),
                decisions: since(live.decisions, base.decisions),
                propagations: since(live.propagations, base.propagations),
                restarts: since(live.restarts, base.restarts),
                learned_clauses: learned,
                deleted_clauses: since(live.deleted_clauses, base.deleted_clauses),
                binary_clauses: since(live.binary_clauses, base.binary_clauses),
                unit_clauses: since(live.unit_clauses, base.unit_clauses),
                avg_lbd: if learned == 0 {
                    0.0
                } else {
                    since(live.total_lbd, base.total_lbd) as f64 / learned as f64
                },
                decision_level,
                ..Default::default()
            };
        }
        latest.phase = locked(&self.phase).clone();
        latest.paused = self.is_paused();
        latest.time_elapsed_ms = self.elapsed_ms();
        latest.memory_bytes = crate::memory::rss_and_peak().0;
        latest.clone()
    }

    /// Send the page its statistics.
    fn publish(&self, live: Option<(&SolverStats, u32)>) {
        let _ = self.tx.send(self.snapshot(live));
    }
}

/// Put a solving context under the live dashboard's eye, if one is serving.
pub fn attach(ctx: &mut Context) {
    if let Some(dashboard) = current() {
        dashboard.attach(ctx);
    }
}

/// Put a bare SAT engine – a DIMACS fast path's – under the live dashboard's
/// eye, if one is serving, and return the flag its solve reads. `None` when
/// no dashboard is serving: the caller then arms an interrupt of its own.
pub fn arm_sat(sat: &mut nixie_sat::Solver, deadline: Option<Instant>) -> Option<Arc<AtomicBool>> {
    let state = current()?;
    state.arm_sat(sat, deadline);
    Some(state.cancel_flag())
}

/// A bare SAT engine's solve begins, counted from these counters.
pub fn begin_sat(baseline: &SolverStats) {
    if let Some(dashboard) = current() {
        dashboard.begin(baseline);
    }
}

/// A bare SAT engine's solve ended with these counters.
pub fn finish_sat(stats: &SolverStats) {
    if let Some(dashboard) = current() {
        dashboard.finish(stats);
    }
}

/// Whether a cancel already ended a solve of this run.
pub fn run_cancelled() -> bool {
    current().is_some_and(|dashboard| dashboard.run_cancelled())
}

/// Command from the web interface to control the solver
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "type")]
pub enum DashboardCommand {
    /// Pause solving
    Pause,
    /// Resume solving
    Resume,
    /// Cancel solving
    Cancel,
}

/// Serve the main dashboard HTML page
async fn serve_dashboard() -> Html<&'static str> {
    Html(DASHBOARD_HTML)
}

/// Handle WebSocket connections
async fn websocket_handler(
    ws: WebSocketUpgrade,
    State(state): State<Arc<DashboardState>>,
) -> impl IntoResponse {
    ws.on_upgrade(move |socket| handle_websocket(socket, state))
}

/// Handle an individual WebSocket connection: the page's commands in, the
/// statistics feed out.
async fn handle_websocket(mut socket: WebSocket, state: Arc<DashboardState>) {
    let _ = socket
        .send(Message::Text(
            serde_json::to_string(&state.snapshot(None))
                .unwrap_or_default()
                .into(),
        ))
        .await;
    let mut rx = state.tx.subscribe();
    loop {
        tokio::select! {
            msg = socket.recv() => {
                match msg {
                    Some(Ok(Message::Text(text))) => {
                        if let Ok(cmd) = serde_json::from_str::<DashboardCommand>(&text) {
                            handle_command(&state, cmd);
                        }
                    }
                    Some(Ok(Message::Close(_))) | None => break,
                    _ => {}
                }
            }
            stats = rx.recv() => {
                if let Ok(stats) = stats
                    && let Ok(json) = serde_json::to_string(&stats)
                    && socket.send(Message::Text(json.into())).await.is_err()
                {
                    break;
                }
            }
        }
    }
}

/// Handle a command from the web interface
fn handle_command(state: &DashboardState, cmd: DashboardCommand) {
    match cmd {
        DashboardCommand::Pause => state.pause(),
        DashboardCommand::Resume => state.resume(),
        DashboardCommand::Cancel => state.cancel(),
    }
}

/// Get current stats as JSON
async fn get_stats(State(state): State<Arc<DashboardState>>) -> impl IntoResponse {
    axum::Json(state.snapshot(None))
}

impl DashboardState {
    /// Pause the solver: the search waits at its next poll.
    fn pause(&self) {
        self.paused.store(true, Ordering::Relaxed);
        // No poll may come for a while – between two solves, or inside a pass
        // that does not poll – so the page hears of it now.
        self.publish(None);
    }

    /// Resume the solver. The search's next poll publishes at once, so the
    /// page does not wait out a throttle that started before the pause.
    fn resume(&self) {
        self.paused.store(false, Ordering::Relaxed);
        *locked(&self.last_publish) = None;
        self.publish(None);
    }

    /// Cancel the solve: the running check ends with `unknown` at the next
    /// place the solver reads its limits.
    fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
        self.publish(None);
    }
}

/// Pause the solver
async fn pause_solver(State(state): State<Arc<DashboardState>>) -> &'static str {
    state.pause();
    "paused"
}

/// Resume the solver
async fn resume_solver(State(state): State<Arc<DashboardState>>) -> &'static str {
    state.resume();
    "resumed"
}

/// Cancel the solver
async fn cancel_solver(State(state): State<Arc<DashboardState>>) -> &'static str {
    state.cancel();
    "cancelled"
}

/// The page: HTML, CSS and JS in one string, served as is.
const DASHBOARD_HTML: &str = r##"<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Nixie Solver Dashboard</title>
    <style>
        :root {
            --bg-primary: #1a1a2e;
            --bg-secondary: #16213e;
            --bg-card: #0f3460;
            --text-primary: #eaeaea;
            --text-secondary: #a0a0a0;
            --accent: #e94560;
            --accent-green: #4caf50;
            --accent-yellow: #ffc107;
            --accent-blue: #2196f3;
        }

        * {
            margin: 0;
            padding: 0;
            box-sizing: border-box;
        }

        body {
            font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            background: var(--bg-primary);
            color: var(--text-primary);
            min-height: 100vh;
            padding: 20px;
        }

        .header {
            display: flex;
            justify-content: space-between;
            align-items: center;
            margin-bottom: 20px;
            padding: 15px 20px;
            background: var(--bg-secondary);
            border-radius: 10px;
        }

        .header h1 {
            font-size: 1.5em;
            color: var(--accent);
        }

        .status-indicator {
            display: flex;
            align-items: center;
            gap: 10px;
        }

        .status-dot {
            width: 12px;
            height: 12px;
            border-radius: 50%;
            background: var(--accent-green);
            animation: pulse 2s infinite;
        }

        .status-dot.paused {
            background: var(--accent-yellow);
            animation: none;
        }

        .status-dot.disconnected {
            background: var(--accent);
            animation: none;
        }

        @keyframes pulse {
            0%, 100% { opacity: 1; }
            50% { opacity: 0.5; }
        }

        .grid {
            display: grid;
            grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
            gap: 20px;
            margin-bottom: 20px;
        }

        .card {
            background: var(--bg-card);
            border-radius: 10px;
            padding: 20px;
            box-shadow: 0 4px 6px rgba(0, 0, 0, 0.3);
        }

        .card h2 {
            font-size: 1em;
            color: var(--text-secondary);
            margin-bottom: 15px;
            text-transform: uppercase;
            letter-spacing: 1px;
        }

        .stats-grid {
            display: grid;
            grid-template-columns: repeat(2, 1fr);
            gap: 15px;
        }

        .stat-item {
            text-align: center;
        }

        .stat-value {
            font-size: 1.8em;
            font-weight: bold;
            color: var(--accent-blue);
        }

        .stat-label {
            font-size: 0.85em;
            color: var(--text-secondary);
            margin-top: 5px;
        }

        .progress-container {
            margin-top: 15px;
        }

        .progress-bar {
            height: 8px;
            background: var(--bg-secondary);
            border-radius: 4px;
            overflow: hidden;
        }

        .progress-fill {
            height: 100%;
            background: linear-gradient(90deg, var(--accent-blue), var(--accent));
            border-radius: 4px;
            transition: width 0.3s ease;
        }

        .chart-container {
            height: 200px;
            position: relative;
            margin-top: 10px;
        }

        .chart-canvas {
            width: 100%;
            height: 100%;
        }

        .control-panel {
            display: flex;
            gap: 10px;
            flex-wrap: wrap;
        }

        .btn {
            padding: 10px 20px;
            border: none;
            border-radius: 5px;
            cursor: pointer;
            font-weight: bold;
            transition: all 0.3s ease;
            display: flex;
            align-items: center;
            gap: 8px;
        }

        .btn-pause {
            background: var(--accent-yellow);
            color: #000;
        }

        .btn-resume {
            background: var(--accent-green);
            color: #fff;
        }

        .btn-cancel {
            background: var(--accent);
            color: #fff;
        }

        .btn:hover {
            transform: translateY(-2px);
            box-shadow: 0 4px 12px rgba(0, 0, 0, 0.3);
        }

        .btn:disabled {
            opacity: 0.5;
            cursor: not-allowed;
            transform: none;
        }

        .panel-note {
            margin-top: 15px;
            font-size: 0.85em;
            color: var(--text-secondary);
            line-height: 1.5;
        }
        .phase-indicator {
            display: inline-block;
            padding: 5px 15px;
            background: var(--accent-blue);
            border-radius: 20px;
            font-size: 0.9em;
            margin-left: 10px;
        }

        .time-display {
            font-family: 'Courier New', monospace;
            font-size: 2em;
            color: var(--accent-green);
            text-align: center;
            margin: 10px 0;
        }

        .memory-bar {
            display: flex;
            align-items: center;
            gap: 15px;
            margin-top: 10px;
        }

        .memory-usage {
            flex: 1;
        }

        .memory-text {
            font-size: 1.2em;
            color: var(--accent-blue);
        }

        @media (max-width: 768px) {
            .grid {
                grid-template-columns: 1fr;
            }

            .stats-grid {
                grid-template-columns: repeat(2, 1fr);
            }
        }
    </style>
</head>
<body>
    <div class="header">
        <div>
            <h1>Nixie Solver Dashboard</h1>
            <span class="phase-indicator" id="phase">Idle</span>
        </div>
        <div class="status-indicator">
            <span id="connection-status">Connected</span>
            <div class="status-dot" id="status-dot"></div>
        </div>
    </div>

    <div class="grid">
        <!-- Main Statistics Card -->
        <div class="card">
            <h2>Core Statistics</h2>
            <div class="stats-grid">
                <div class="stat-item">
                    <div class="stat-value" id="conflicts">0</div>
                    <div class="stat-label">Conflicts</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="decisions">0</div>
                    <div class="stat-label">Decisions</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="propagations">0</div>
                    <div class="stat-label">Propagations</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="restarts">0</div>
                    <div class="stat-label">Restarts</div>
                </div>
            </div>
        </div>

        <!-- Clause Statistics -->
        <div class="card">
            <h2>Clause Statistics</h2>
            <div class="stats-grid">
                <div class="stat-item">
                    <div class="stat-value" id="learned-clauses">0</div>
                    <div class="stat-label">Learned Clauses</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="deleted-clauses">0</div>
                    <div class="stat-label">Deleted Clauses</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="binary-clauses">0</div>
                    <div class="stat-label">Binary Clauses</div>
                </div>
                <div class="stat-item">
                    <div class="stat-value" id="avg-lbd">0.00</div>
                    <div class="stat-label">Avg LBD</div>
                </div>
            </div>
        </div>

        <!-- Time and Memory -->
        <div class="card">
            <h2>Time & Memory</h2>
            <div class="time-display" id="time-elapsed">00:00:00</div>
            <div class="memory-bar">
                <div class="memory-usage">
                    <div class="memory-text" id="memory-usage">0 MB</div>
                    <div class="progress-container">
                        <div class="progress-bar">
                            <div class="progress-fill" id="memory-progress" style="width: 0%"></div>
                        </div>
                    </div>
                </div>
            </div>
        </div>

        <!-- Control Panel -->
        <div class="card">
            <h2>Control Panel</h2>
            <div class="control-panel">
                <button class="btn btn-pause" id="btn-pause" onclick="pauseSolver()">
                    <span>Pause</span>
                </button>
                <button class="btn btn-resume" id="btn-resume" onclick="resumeSolver()" disabled>
                    <span>Resume</span>
                </button>
                <button class="btn btn-cancel" id="btn-cancel" onclick="cancelSolver()">
                    <span>Cancel</span>
                </button>
            </div>
            <p class="panel-note">
                The counters are the solver's own, for the solve in progress.
                Pause and cancel are cooperative: a pass that is under way finishes first,
                and a cancel answers the current check <code>unknown</code>.
            </p>
        </div>

        <!-- Decision Level Graph -->
        <div class="card">
            <h2>Decision Level History</h2>
            <div class="chart-container">
                <canvas id="decision-level-chart" class="chart-canvas"></canvas>
            </div>
        </div>

    </div>

    <script>
        let ws = null;
        let decisionLevelHistory = [];
        const MAX_HISTORY_POINTS = 100;

        function connect() {
            const protocol = window.location.protocol === 'https:' ? 'wss:' : 'ws:';
            ws = new WebSocket(`${protocol}//${window.location.host}/ws`);

            ws.onopen = function() {
                document.getElementById('connection-status').textContent = 'Connected';
                document.getElementById('status-dot').classList.remove('disconnected');
            };

            ws.onclose = function() {
                document.getElementById('connection-status').textContent = 'Disconnected';
                document.getElementById('status-dot').classList.add('disconnected');
                // Reconnect after 2 seconds
                setTimeout(connect, 2000);
            };

            ws.onerror = function(err) {
                console.error('WebSocket error:', err);
            };

            ws.onmessage = function(event) {
                const stats = JSON.parse(event.data);
                updateDashboard(stats);
            };
        }

        function updateDashboard(stats) {
            // Update core statistics
            document.getElementById('conflicts').textContent = formatNumber(stats.conflicts);
            document.getElementById('decisions').textContent = formatNumber(stats.decisions);
            document.getElementById('propagations').textContent = formatNumber(stats.propagations);
            document.getElementById('restarts').textContent = formatNumber(stats.restarts);

            // Update clause statistics
            document.getElementById('learned-clauses').textContent = formatNumber(stats.learned_clauses);
            document.getElementById('deleted-clauses').textContent = formatNumber(stats.deleted_clauses);
            document.getElementById('binary-clauses').textContent = formatNumber(stats.binary_clauses);
            document.getElementById('avg-lbd').textContent = stats.avg_lbd.toFixed(2);

            // Update time
            document.getElementById('time-elapsed').textContent = formatTime(stats.time_elapsed_ms);

            // Update memory
            const memoryMB = stats.memory_bytes / (1024 * 1024);
            document.getElementById('memory-usage').textContent = memoryMB.toFixed(1) + ' MB';
            // Assume 4GB max for progress bar
            const memoryPercent = Math.min((memoryMB / 4096) * 100, 100);
            document.getElementById('memory-progress').style.width = memoryPercent + '%';

            // Update phase
            document.getElementById('phase').textContent = stats.phase || 'Idle';

            // Update pause state
            if (stats.paused) {
                document.getElementById('status-dot').classList.add('paused');
                document.getElementById('btn-pause').disabled = true;
                document.getElementById('btn-resume').disabled = false;
            } else {
                document.getElementById('status-dot').classList.remove('paused');
                document.getElementById('btn-pause').disabled = false;
                document.getElementById('btn-resume').disabled = true;
            }

            // Update decision level history
            if (stats.decision_level !== undefined) {
                decisionLevelHistory.push(stats.decision_level);
                if (decisionLevelHistory.length > MAX_HISTORY_POINTS) {
                    decisionLevelHistory.shift();
                }
                drawDecisionLevelChart();
            }

        }

        function formatNumber(num) {
            if (num >= 1000000000) return (num / 1000000000).toFixed(1) + 'B';
            if (num >= 1000000) return (num / 1000000).toFixed(1) + 'M';
            if (num >= 1000) return (num / 1000).toFixed(1) + 'K';
            return num.toString();
        }

        function formatTime(ms) {
            const seconds = Math.floor(ms / 1000);
            const minutes = Math.floor(seconds / 60);
            const hours = Math.floor(minutes / 60);
            return String(hours).padStart(2, '0') + ':' +
                   String(minutes % 60).padStart(2, '0') + ':' +
                   String(seconds % 60).padStart(2, '0');
        }

        function drawDecisionLevelChart() {
            const canvas = document.getElementById('decision-level-chart');
            const ctx = canvas.getContext('2d');
            const rect = canvas.getBoundingClientRect();

            canvas.width = rect.width * window.devicePixelRatio;
            canvas.height = rect.height * window.devicePixelRatio;
            ctx.scale(window.devicePixelRatio, window.devicePixelRatio);

            const width = rect.width;
            const height = rect.height;
            const padding = 10;

            ctx.clearRect(0, 0, width, height);

            if (decisionLevelHistory.length < 2) return;

            const maxLevel = Math.max(...decisionLevelHistory, 1);
            const xStep = (width - 2 * padding) / (MAX_HISTORY_POINTS - 1);

            // Draw grid
            ctx.strokeStyle = 'rgba(255, 255, 255, 0.1)';
            ctx.lineWidth = 1;
            for (let i = 0; i <= 4; i++) {
                const y = padding + (height - 2 * padding) * i / 4;
                ctx.beginPath();
                ctx.moveTo(padding, y);
                ctx.lineTo(width - padding, y);
                ctx.stroke();
            }

            // Draw line
            ctx.strokeStyle = '#2196f3';
            ctx.lineWidth = 2;
            ctx.beginPath();

            for (let i = 0; i < decisionLevelHistory.length; i++) {
                const x = padding + i * xStep;
                const y = height - padding - (decisionLevelHistory[i] / maxLevel) * (height - 2 * padding);

                if (i === 0) {
                    ctx.moveTo(x, y);
                } else {
                    ctx.lineTo(x, y);
                }
            }
            ctx.stroke();

            // Fill area under line
            ctx.fillStyle = 'rgba(33, 150, 243, 0.2)';
            ctx.lineTo(padding + (decisionLevelHistory.length - 1) * xStep, height - padding);
            ctx.lineTo(padding, height - padding);
            ctx.closePath();
            ctx.fill();
        }

        function pauseSolver() {
            if (ws && ws.readyState === WebSocket.OPEN) {
                ws.send(JSON.stringify({ type: 'Pause' }));
            }
        }

        function resumeSolver() {
            if (ws && ws.readyState === WebSocket.OPEN) {
                ws.send(JSON.stringify({ type: 'Resume' }));
            }
        }

        function cancelSolver() {
            if (ws && ws.readyState === WebSocket.OPEN) {
                ws.send(JSON.stringify({ type: 'Cancel' }));
            }
        }

        // Initialize
        connect();

        // Handle window resize
        window.addEventListener('resize', () => {
            drawDecisionLevelChart();
        });
    </script>
</body>
</html>
"##;

#[cfg(test)]
mod tests;
