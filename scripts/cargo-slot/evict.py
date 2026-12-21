"""Cancel one recorded Cargo invocation, or the current snapshot of queue tickets.

Local developer tooling: never a deployment or authorization gate.
"""
import argparse
from contextlib import ExitStack
import ctypes
import errno
import fcntl
from functools import cache
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import time

PROC = Path("/proc")
# The pinned Nix Python does not expose os.pidfd_open or signal.pidfd_send_signal.
LIBC = ctypes.CDLL(None, use_errno=True)


def checked(result):
    if result < 0:
        code = ctypes.get_errno()
        raise OSError(code, os.strerror(code))
    return result


def pin(pid, stack):
    fd = checked(LIBC.pidfd_open(pid, 0))
    stack.callback(os.close, fd)
    return fd


def lock_taker(pid, lock):
    # The flock belongs to the open file description: every process that inherited
    # or received it reports the same lock line with the taker that flock() recorded.
    process = PROC / str(pid)
    try:
        fds = list((process / "fd").iterdir())
    except (FileNotFoundError, PermissionError):
        return None
    for fd in fds:
        try:
            if fd.samefile(lock):
                info = (process / "fdinfo" / fd.name).read_text()
                for line in info.splitlines():
                    fields = line.split()
                    if line.startswith("lock:") and fields[2:5] == ["FLOCK", "ADVISORY", "WRITE"]:
                        return int(fields[5])
        except (FileNotFoundError, PermissionError):
            continue
    return None


def holds_lease(pid, lock):
    return lock_taker(pid, lock) is not None


def lock_holders(lock):
    # Visible holders of the exclusive flock on lock, each mapped to its taker (0 if hidden).
    holders = {}
    for process in PROC.iterdir():
        if process.name.isdigit():
            taker = lock_taker(int(process.name), lock)
            if taker is not None:
                holders[int(process.name)] = taker
    return holders


def lock_is_free(lock, mode=fcntl.LOCK_EX):
    try:
        fd = os.open(lock, os.O_RDONLY)
    except FileNotFoundError:
        return True
    try:
        fcntl.flock(fd, mode | fcntl.LOCK_NB)
    except BlockingIOError:
        return False
    finally:
        os.close(fd)
    return True


def admission_lock(tree, pid):
    try:
        legacy = Path(subprocess.check_output(
            ["git", "-C", tree, "rev-parse", "--path-format=absolute", "--git-path",
             "cargo-slot-admission.lock"], text=True).rstrip("\n"))
        for n in range(2):
            path = legacy.with_name(f"cargo-slot-entry-{n}.lock")
            if holds_lease(pid, path):
                return path
        return legacy
    except (OSError, subprocess.CalledProcessError):
        return None


def is_waiter(pid, since, tree):
    process = PROC / str(pid)
    argv = (process / "cmdline").read_bytes().split(b"\0")
    if len(argv) < 2:
        return False
    interpreter = Path(os.fsdecode(argv[0])).name
    if not ((interpreter == "bash" and argv[1].endswith(b"/cargo-slot/cargo"))
            or (interpreter == "python3" and argv[1].endswith(b"/cargo-slot/schedule.py"))):
        return False
    if not (process / "cwd").resolve(strict=True).is_relative_to(tree):
        return False
    return process_predates(pid, since)


@cache
def boot_time():
    return next(int(line.split()[1]) for line in (PROC / "stat").read_text().splitlines() if line.startswith("btime "))


def process_predates(pid, since):
    # Legacy queue records use epoch seconds; ignore exited or recycled PIDs.
    try:
        fields = (PROC / str(pid) / "stat").read_text().rsplit(")", 1)[1].split()
    except (FileNotFoundError, ProcessLookupError):
        return False
    return fields[0] not in ("Z", "X") and boot_time() + int(fields[19]) // os.sysconf("SC_CLK_TCK") <= int(since) + 1


def send(fd, sig):
    try:
        checked(LIBC.pidfd_send_signal(fd, sig, None, 0))
    except ProcessLookupError:
        pass


def freeze_tree(pid, fd, handles, stack):
    # Freeze before enumerating. Otherwise a last rustc/helper can fork after
    # the snapshot and keep the lease inherited from a cancelled build.
    if pid == os.getpid():
        raise ValueError("run eviction from outside the target invocation")
    task = PROC / str(pid) / "task"
    send(fd, signal.SIGSTOP)
    stack.callback(send, fd, signal.SIGCONT)
    deadline = time.monotonic() + 2
    while True:
        if select.select([fd], [], [], 0)[0]:
            return
        threads = list(task.iterdir())
        states = set()
        for thread in threads:
            try:
                states.add((thread / "stat").read_bytes().rsplit(b")", 1)[1].split()[0])
            except (FileNotFoundError, ProcessLookupError):
                continue
        if states <= {b"T", b"t", b"Z", b"X"}:
            break
        if time.monotonic() >= deadline:
            raise ValueError(f"could not pause PID {pid} for eviction")
        time.sleep(0.005)
    handles[pid] = fd
    for thread in threads:
        try:
            children = (thread / "children").read_text().split()
        except (FileNotFoundError, ProcessLookupError):
            continue
        for child in map(int, children):
            if child in handles:
                continue
            try:
                child_fd = pin(child, stack)
                stat = (PROC / str(child) / "stat").read_text().rsplit(")", 1)[1].split()
                if int(stat[1]) == pid and not select.select([fd], [], [], 0)[0]:
                    freeze_tree(child, child_fd, handles, stack)
            except (FileNotFoundError, ProcessLookupError):
                continue


def freeze_holders(lock, handles, stack):
    # Pin and pause every process that holds the lock, with its descendants.
    # A pass freezes what the previous one found still running, so a process
    # that forked before it was paused, handing the lock on, is caught by the
    # next enumeration: the loop ends when no holder is left unfrozen.
    found = False
    while True:
        unfrozen = [holder for holder in lock_holders(lock) if holder not in handles]
        if not unfrozen:
            return found
        found = True
        for holder in unfrozen:
            try:
                freeze_tree(holder, pin(holder, stack), handles, stack)
            except ProcessLookupError:
                continue


def cancel(record, lock=None, expected=None, worktree=None):
    raw = record.read_bytes()
    pid_text, since, tree, command = os.fsdecode(raw).rstrip("\n").split("\t", 3)
    if worktree is not None and Path(tree) != worktree:
        return
    pid = int(pid_text)
    if lock is None and record.name.rsplit("-", 1)[-1] != pid_text:
        raise ValueError("ticket PID mismatch")

    with ExitStack() as stack:
        try:
            owner = pin(pid, stack)
        except ProcessLookupError:
            # A harness that killed the recorded supervisor may have left its
            # children holding the slot: whoever holds the lock is the lease.
            if lock is None:
                raise
            handles = {}
            if not freeze_holders(lock, handles, stack):
                raise ValueError(f"PID {pid} is gone and no process holds {lock}")
            # Frozen holders keep the lock, so no build can take the slot now;
            # a lease rewritten meanwhile names a build of its own.
            lease = record.read_bytes()
            if lease != raw:
                raise ValueError(f"the lease changed during lookup: it names PID {os.fsdecode(lease).split(chr(9))[0]}")
            if expected is not None and expected not in handles:
                raise ValueError(f"PID {expected} does not hold the lease of PID {pid}")
            victims = sorted(handles)
        else:
            if expected is not None and expected != pid:
                raise ValueError(f"holder changed to PID {pid}")
            handles = {}

            def current():
                if record.read_bytes() != raw:
                    return False
                return holds_lease(pid, lock) if lock else is_waiter(pid, since, tree)

            if not current():
                raise ValueError("record no longer identifies this invocation")
            freeze_tree(pid, owner, handles, stack)
            if not current():
                raise ValueError("invocation changed during lookup")
            victims = [pid]
        # Kill without resuming anyone: a resumed process could run a handler
        # or spawn a child that inherits the locks after this snapshot.
        verify = lock if lock is not None else admission_lock(tree, pid)
        before = lock_holders(verify) if verify is not None else {}
        pending = select.poll()
        for fd in handles.values():
            pending.register(fd, select.POLLIN)
            send(fd, signal.SIGKILL)
        deadline = time.monotonic() + 5
        outstanding = set(handles.values())
        while outstanding:
            for fd, _ in pending.poll(max(0, int((deadline - time.monotonic()) * 1000))):
                pending.unregister(fd)
                outstanding.discard(fd)
            if time.monotonic() >= deadline:
                break
        if outstanding:
            raise ValueError(f"KILL sent, still running: {[p for p, fd in handles.items() if fd in outstanding]}")
    # The pre-kill lock is released once this probe acquires it; a successor
    # re-takes it under its own PID. The same taker under a new PID (fork passes
    # the locked open file description on), a pre-kill holder, or an unknown
    # taker is a leftover.
    if verify is not None and before:
        taken = set(before.values())
        deadline = time.monotonic() + 3
        while True:
            after = lock_holders(verify)
            if lock_is_free(verify):
                break
            escaped = [pid for pid, taker in after.items() if pid in before or taker <= 0 or taker in taken]
            if after and not escaped:
                break
            if time.monotonic() >= deadline:
                raise ValueError(f"{verify} still locked by PID(s) {sorted(after)}" if after
                                 else f"{verify} still locked by no visible holder")
            time.sleep(0.05)
    if lock is None:
        record.unlink(missing_ok=True)
    print(f"evicted PID {victims if len(victims) > 1 else victims[0]}"
          + (f" of the lease of PID {pid}" if victims != [pid] else "") + f"  {tree}  {command}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="kind", required=True)
    slot = commands.add_parser("slot", help="cancel the current holder of a numbered slot")
    slot.add_argument("number", type=int)
    slot.add_argument("--pid", type=int, help="require this exact holder from cargo-slots")
    queue = commands.add_parser("queue", help="cancel a queued PID, or all current queue entries")
    queue.add_argument("target", metavar="PID|all")
    queue.add_argument("--worktree", type=Path, help="only cancel tickets from this exact checkout")
    args = parser.parse_args()
    root = Path(os.getenv("NIXIE_CARGO_SLOT_ROOT") or os.fsdecode(subprocess.check_output(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"])).rstrip("\n") + "/cargo-slots")
    if args.kind == "slot":
        try:
            cancel(root / f"{args.number}.lease", root / f"{args.number}.lock", args.pid)
        except (OSError, ValueError) as exc:
            sys.exit(f"slot {args.number}: {exc}")
        return

    if args.target != "all" and not args.target.isdecimal():
        parser.error("queue expects a PID from cargo-slots or all")
    tickets = root / "state/queue"
    tree = args.worktree.resolve() if args.worktree else None
    matches = sorted(tickets.glob("[0-9]*-[0-9]*" if args.target == "all" else f"[0-9]*-{args.target}"))
    if not matches and args.target != "all":
        sys.exit(f"no queue ticket for PID {args.target}")
    failed = False
    for ticket in matches:
        try:
            cancel(ticket, worktree=tree)
        except (OSError, ValueError) as exc:
            if args.target == "all" and isinstance(exc, OSError) and exc.errno in (errno.ENOENT, errno.ESRCH):
                continue
            print(f"{ticket.name}: {exc}", file=sys.stderr)
            failed = True
    sys.exit(int(failed))


if __name__ == "__main__":
    main()
