"""Admit, schedule and supervise Cargo builds in the local shared slot pool."""
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

from evict import holds_lease, lock_is_free, process_predates
from roots import write_root

GC_YIELD_AGE_NS = 3 * 60 * 10**9
TICKET_VERSION = 3
QUEUE_ORDER = "queue-bumps.json"


def log(message):
    print(f"cargo-slot: {message}", file=sys.stderr, flush=True)


def try_lock(path, mode=fcntl.LOCK_EX):
    handle = path.open("a")
    try:
        fcntl.flock(handle, mode | fcntl.LOCK_NB)
    except BlockingIOError:
        handle.close()
        return None
    return handle


@contextmanager
def transaction(state):
    with (state / "scheduler.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def pool_root():
    configured = os.getenv("NIXIE_CARGO_SLOT_ROOT")
    if configured:
        return Path(configured)
    common = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"])
    return Path(os.fsdecode(common).rstrip("\n")) / "cargo-slots"


def gc_slot_lock(state, slot):
    return state / f"gc-{slot}.lock"


def gc_disabled_marker(state, slot):
    return state / f"gc-{slot}.disabled"


def gc_slot_reserved(state, slot):
    # Only the collector takes an exclusive reservation. Status and
    # scheduler probes must be compatible with each other.
    return (not lock_is_free(gc_slot_lock(state, slot), fcntl.LOCK_SH)
            and not gc_disabled_marker(state, slot).exists())


@dataclass
class Record:
    pid: int
    since: int
    tree: str
    command: str

    def publish(self, path):
        tmp = path.with_name(f".record-{self.pid}")
        tmp.write_bytes(os.fsencode(f"{self.pid}\t{self.since}\t{self.tree}\t{self.command}\n"))
        tmp.replace(path)

    @classmethod
    def read(cls, path):
        try:
            pid, since, tree, command = os.fsdecode(path.read_bytes()).rstrip("\n").split("\t", 3)
            return cls(int(pid), int(since), tree, command)
        except FileNotFoundError:
            return None


def bumped_tickets(state):
    try:
        return json.loads((state / QUEUE_ORDER).read_bytes())
    except FileNotFoundError:
        return []


def queue(state, *, prune=True):
    waiting = {}
    for path in sorted((state / "queue").glob("[0-9]*-[0-9]*")):
        record = Record.read(path)
        if record is None:
            continue
        if not process_predates(record.pid, record.since):
            if prune:
                path.unlink(missing_ok=True)
            continue
        waiting[path] = record
    ranks = {name: rank for rank, name in enumerate(bumped_tickets(state))}
    if ranks:
        return dict(sorted(waiting.items(), key=lambda item: ranks.get(item[0].name, len(ranks))))
    return waiting


def ticket(state, record, priority, follow, sequence, slots):
    name = f"{priority}{sequence}-v{TICKET_VERSION}-{slots}-{'follow' if follow else 'any'}-{record.pid}"
    path = state / "queue" / name
    record.publish(path)
    return path

def slot_count(path, default):
    # Python tickets end in <slot count>-<follow|any>-<pid>. Bash tickets
    # omit this tail and use the same pool by default.
    parts = path.name.rsplit("-", 3)
    return int(parts[-3]) if len(parts) == 4 and parts[-2] in ("follow", "any") else default


def ticket_version(path):
    fields = path.name.rsplit("-", 4)
    if len(fields) == 2:
        return 0  # Bash wrote <sequence>-<pid>.
    if len(fields) == 5 and fields[1].startswith("v"):
        return int(fields[1][1:])
    return 1  # The first Python scheduler omitted the version field.


def admit(pool, git_dir, record, emergency, locks):
    state = pool.state
    # Older shims take this lock exclusively. New shims share it and each
    # owns one of two entry locks until the original invocation finishes.
    wait = os.getenv("NIXIE_CARGO_WAIT_FOR_ADMISSION") == "1"
    announced = False
    while True:
        with transaction(state), ExitStack() as attempt:
            waiting = queue(state)
            now = int(time.time())
            oldest = max((now - r.since for r in waiting.values()), default=0)
            if len(waiting) >= 10 or (len(waiting) > 3 and oldest > 20 * 60):
                log(f"long build queue ({len(waiting)} waiting, oldest {oldest // 60}m{oldest % 60:02d}s). "
                    "If this build is important, wait and retry. "
                    "Consider whether running these tests now is necessary.")
                sys.exit(75)
            gate = try_lock(git_dir / "cargo-slot-admission.lock", fcntl.LOCK_SH)
            if gate:
                attempt.enter_context(gate)
                for n in range(2):
                    entry = try_lock(git_dir / f"cargo-slot-entry-{n}.lock")
                    if not entry:
                        continue
                    attempt.enter_context(entry)
                    # The other entry can occupy either lock after a handoff.
                    other = try_lock(git_dir / f"cargo-slot-entry-{1-n}.lock")
                    follow = other is None
                    if other:
                        other.close()
                    record.since = int(time.time())
                    sequence = time.time_ns()
                    path = ticket(state, record, "00-" if emergency else "", follow, sequence, pool.slots)
                    locks.enter_context(attempt.pop_all())
                    return path, (gate, entry), sequence
            if not wait:
                log(f"{record.tree} has reached its build admission limit; wait and retry")
                sys.exit(75)
        if not announced:
            log(f"waiting for the existing build in {record.tree} to release admission")
            announced = True
        time.sleep(0.25)


class Pool:
    def __init__(self, root, slots):
        self.root = root
        self.slots = slots
        self.state = root / "state"
        for subdir in ("queue", "testing", "history"):
            (self.state / subdir).mkdir(parents=True, exist_ok=True)

    def inspect(self, stack, waiting):
        free, active, history = {}, {}, {}
        reserved = set()
        count = max((slot_count(path, self.slots) for path in waiting), default=self.slots)
        for slot in range(max(count, self.slots)):
            path = self.root / f"{slot}.lock"
            if gc_slot_reserved(self.state, slot):
                reserved.add(slot)
            lock = None if slot in reserved else try_lock(path)
            if lock:
                free[slot] = stack.enter_context(lock)
            else:
                record = Record.read(self.root / f"{slot}.lease")
                if record and holds_lease(record.pid, path):
                    active[slot] = record
            file = self.state / "history" / str(slot)
            history[slot] = json.loads(file.read_bytes()) if file.exists() else {}
        return free, active, history, reserved

    def plan(self, waiting, free, active, history, reserved):
        """FIFO among runnable worktrees. Prefer the warmest available slot."""
        assigned = {}
        remaining = set(free)
        seen = {record.tree for record in active.values()}
        victims = {slot for slot, record in active.items()
                   if slot not in reserved and history[slot].get("restartable") == record.pid}
        # Priority may reorder different worktrees, but a second submission
        # always follows the first, including after the first is interrupted.
        first = {}
        for path, record in waiting.items():
            parts = path.name.split("-")
            order = int(parts[1] if parts[0] in ("00", "01") else parts[0])
            first[record.tree] = min(first.get(record.tree, (order, path)), (order, path))
        # Bash waiters count tickets by filename, independent of promotions.
        positions = {path: position for position, path in enumerate(sorted(waiting))}
        for path, record in waiting.items():
            tree = record.tree
            if tree in seen or first[tree][1] != path:
                continue
            seen.add(tree)
            allowed = set(range(slot_count(path, self.slots)))
            # The Bash scheduler counts every older ticket, even one waiting
            # for the same worktree's active build. Reserve capacity for an
            # older shim only when its own dispatch rule lets it claim a slot.
            if ticket_version(path) == 0 and positions[path] >= len(free.keys() & allowed):
                continue
            previous = {n: history[n]["trees"][tree] for n in allowed if tree in history[n].get("trees", {})}
            if "-follow-" in path.name and previous:
                allowed = {max(previous, key=previous.get)}
            choices = remaining & allowed
            if choices:
                def affinity(slot):
                    visits = history[slot].get("trees", {})
                    last = max(visits.values(), default=0)
                    recent = previous.get(slot, 0)
                    return (recent > 0 and recent == last, recent, -last, -slot)

                slot = max(choices, key=affinity)
                remaining.remove(slot)
                assigned[path] = slot
            elif path.name.startswith("00-") and victims:
                # The victim may still have descendants closing inherited
                # locks. An emergency can displace at most one attempt.
                if any(h.get("yield_to") == path.name for h in history.values()):
                    continue
                eligible = victims & allowed
                if eligible:
                    # Only a holder's own supervisor can interrupt its child.
                    return assigned, (max(eligible, key=lambda n: history[n]["started"]), path)
        return assigned, None

    def start(self, slot, record, history, restartable):
        # Publish the directory inside the scheduler transaction so a collector
        # sees the slot even when Cargo has yet to create any artifacts.
        (self.root / str(slot)).mkdir(exist_ok=True)
        started = time.time_ns()
        visits = history[slot].get("trees", {})
        visits[record.tree] = started
        recent = sorted(visits, key=visits.get, reverse=True)[:64]
        write_root(self.state / "history" / str(slot), {
            "trees": {tree: visits[tree] for tree in recent}, "started": time.monotonic_ns(),
            "restartable": record.pid if restartable else None,
        })
        Record(record.pid, int(time.time()), record.tree, record.command).publish(self.root / f"{slot}.lease")


def stop_group(child):
    # The unreaped direct child pins its process group ID across this signal.
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    child.wait()


def claim(pool, git_dir, record, path, restartable, lease):
    announced = False
    while True:
        with transaction(pool.state), ExitStack() as probes:
            waiting = queue(pool.state)
            free, active, history, reserved = pool.inspect(probes, waiting)
            assigned, _ = pool.plan(waiting, free, active, history, reserved)
            if path in assigned:
                slot = assigned[path]
                run_lock = try_lock(git_dir / "cargo-slot-running.lock")
                if run_lock:
                    lease.enter_context(run_lock)
                    lock = lease.enter_context(os.fdopen(os.dup(free[slot].fileno()), "a"))
                    pool.start(slot, record, history, restartable)
                    path.unlink()
                    bumped = bumped_tickets(pool.state)
                    if path.name in bumped:
                        bumped.remove(path.name)
                        write_root(pool.state / QUEUE_ORDER, bumped)
                    return slot, (run_lock, lock)
            if not announced:
                log(f"waiting for a build slot (queue position {list(waiting).index(path) + 1})")
                announced = True
        time.sleep(0.25)


def yield_attempt(pool, child, slot, record, sequence, emergency):
    with transaction(pool.state), ExitStack() as probes:
        for_gc = gc_slot_reserved(pool.state, slot)
        if for_gc:
            attempt = json.loads((pool.state / "history" / str(slot)).read_bytes())
            if time.monotonic_ns() - attempt["started"] >= GC_YIELD_AGE_NS:
                return None
            reason, priority = "garbage collection", "00-" if emergency else "01-"
        else:
            if not any((pool.state / "queue").glob("00-*")):
                return None
            waiting = queue(pool.state)
            free, active, history, reserved = pool.inspect(probes, waiting)
            _, request = pool.plan(waiting, free, active, history, reserved)
            if not request or request[0] != slot:
                return None
            reason, priority = "emergency compilation", "01-"
        if child.poll() is not None:
            return None
        stop_group(child)
        if not for_gc:
            history[slot]["yield_to"] = request[1].name
            write_root(pool.state / "history" / str(slot), history[slot])
        record.since = int(time.time())
        path = ticket(pool.state, record, priority, for_gc, sequence, pool.slots)
        log(f"slot {slot} yielded for {reason}; requeued first")
        return path


def run(pool, git_dir, record, emergency, restartable, command):
    build = Path(__file__).with_name("build")
    with ExitStack() as admission:
        path, entries, sequence = admit(pool, git_dir, record, emergency, admission)
        try:
            while True:
                with ExitStack() as lease:
                    slot, running = claim(pool, git_dir, record, path, restartable, lease)
                    fds = tuple(f.fileno() for f in (*entries, *running))
                    for fd in fds:
                        os.set_inheritable(fd, True)
                    env = dict(os.environ, NIXIE_CARGO_SLOT_FDS=" ".join(map(str, fds)))
                    argv = ["bash", build, str(pool.root), str(slot), *command]
                    if not restartable:
                        os.execvpe("bash", argv, env)
                    # Preserve descriptors inherited from callers (including
                    # jobservers). Python's own descriptors default to CLOEXEC.
                    child = subprocess.Popen(argv, env=env, close_fds=False, process_group=0)
                    try:
                        while child.poll() is None:
                            try:
                                child.wait(timeout=0.5)
                            except subprocess.TimeoutExpired:
                                requeued = yield_attempt(pool, child, slot, record, sequence, emergency)
                                if requeued:
                                    path = requeued
                                    break
                        else:
                            code = child.returncode
                            return code if code >= 0 else 128 - code
                    finally:
                        if child.poll() is None:
                            stop_group(child)
        finally:
            path.unlink(missing_ok=True)


def main():
    root, slots, git_dir, tree, common, cargo, sub, *args = sys.argv[1:]
    pool = Pool(Path(root), int(slots))
    # Running a program, tests or cargo fix twice could repeat side effects.
    restartable = sub in ("build", "b", "check", "c", "clippy", "nextest")
    emergency = os.getenv("NIXIE_CARGO_EMERGENCY") == "1"
    if emergency and not restartable:
        sys.exit("cargo-slot: emergency mode requires build, check, clippy or nextest archive")
    record = Record(os.getpid(), int(time.time()), tree, " ".join(args).replace("\t", " ").replace("\n", " ")[:200])

    def interrupted(signum, _frame):
        sys.exit(128 + signum)

    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, interrupted)
    sys.exit(run(pool, Path(git_dir), record, emergency, restartable, [tree, common, cargo, sub, *args]))


if __name__ == "__main__":
    main()
