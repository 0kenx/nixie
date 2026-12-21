"""Inventory and collect shared Cargo slots while their build lease is held."""
import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack, contextmanager
import fcntl
from functools import cache
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import time

from roots import registration, root_lock, write_root
from schedule import gc_disabled_marker, gc_slot_lock, pool_root, transaction

HOUR = 3600


def live_worktrees(repository=None):
    repo_args = ["--git-dir", repository] if repository is not None else []
    listing = subprocess.run(["git", *repo_args, "worktree", "list", "--porcelain", "-z"],
                             capture_output=True)
    if listing.returncode:
        # Disposable clones can disappear while their manifests remain in
        # the shared pool. Check after Git runs to cover concurrent removal.
        if repository is not None:
            try:
                os.stat(repository)
            except FileNotFoundError:
                return {}
        raise SystemExit(os.fsdecode(listing.stderr).strip() or "git worktree list failed")
    result = {}
    for field in listing.stdout.split(b"\0"):
        if field.startswith(b"worktree "):
            path = os.fsdecode(field[9:])
            try:
                info = os.stat(path)
                result[f"{info.st_dev}-{info.st_ino}"] = path
            except FileNotFoundError:
                continue
    return result


@contextmanager
def directory(path, parent=None):
    # Pin each ancestor during live previews. Cargo may replace any child.
    try:
        fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_NOATIME, dir_fd=parent)
    except (FileNotFoundError, NotADirectoryError):
        yield None
        return
    try:
        yield fd
    finally:
        os.close(fd)


def directories(fd):
    if fd is not None:
        with os.scandir(fd) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    yield entry.name


def profiles(slot_fd):
    def profile(fd):
        if fd is not None:
            for name in (".cargo-build-lock", ".cargo-lock"):
                try:
                    if stat.S_ISREG(os.stat(name, dir_fd=fd, follow_symlinks=False).st_mode):
                        return True
                except FileNotFoundError:
                    continue
        return False

    for name in directories(slot_fd):
        with directory(name, slot_fd) as first:
            if profile(first):
                yield Path(name), first
            else:
                for target_profile in directories(first):
                    with directory(target_profile, first) as second:
                        if profile(second):
                            yield Path(name, target_profile), second


def caches(slot):
    with directory(slot) as slot_fd:
        for profile, fd in profiles(slot_fd):
            with directory("build", fd) as build:
                for package in directories(build):
                    with directory(package, build) as units:
                        for unit in directories(units):
                            if re.fullmatch(r"[0-9a-f]{16}", unit):
                                yield str(profile / "build" / package / unit), units, unit, "unit"
            with directory("incremental", fd) as incremental:
                for name in directories(incremental):
                    yield str(profile / "incremental" / name), incremental, name, "incremental"


def measure(parent, name, linked, trees, cutoff=None, *, inventory=False):
    try:
        info = os.stat(name, dir_fd=parent, follow_symlinks=False)
    except (FileNotFoundError, NotADirectoryError):
        return None
    directory_entry = stat.S_ISDIR(info.st_mode)
    latest = info.st_mtime if directory_entry else max(info.st_mtime, info.st_atime)
    cold = cutoff is None or latest < cutoff
    if not cold and not inventory:
        return None
    size = info.st_blocks * 512
    if directory_entry:
        with directory(name, parent) as fd:
            if fd is None:
                return None
            for child in os.listdir(fd):
                result = measure(fd, child, linked, trees, cutoff, inventory=inventory)
                if result is None:
                    return None
                amount, child_cold = result
                size += amount
                cold &= child_cold
    elif info.st_nlink > 1:
        if linked is not None:
            _, references = linked.setdefault((info.st_dev, info.st_ino), (size, set()))
            references.update(trees)
        size = 0
    return size, cold


def read_roots(slot, expiry, trees_for_repo):
    checkout_registration = cache(registration)
    owners = defaultdict(set)
    retired = set()
    manifests = []
    directory = slot.parent / "state/roots" / slot.name
    for path in directory.iterdir() if directory.exists() else ():
        if path.suffix != ".json":
            continue
        try:
            with path.open("rb") as manifest:
                data = json.load(manifest)
                modified = os.fstat(manifest.fileno()).st_mtime
        except FileNotFoundError:
            continue
        retired.update(data.get("retired", []))
        repo = data["repository"]
        tree = trees_for_repo(repo).get(data["id"])
        active = bool(tree and modified >= expiry and data["units"]
                      and ("registration" not in data or checkout_registration(tree) == data["registration"]))
        manifests.append((path, data, active))
        if active:
            for unit in data["units"]:
                owners[unit].add(tree)
        else:
            retired.update(data["units"])
    return owners, retired, manifests


def report_slot(slot, owners, usage, linked):
    for name, parent, entry, kind in caches(slot):
        trees = owners.get(name, set())
        result = measure(parent, entry, linked, trees)
        if result is None:
            continue
        size, _ = result
        if trees:
            category = "exclusive" if len(trees) == 1 else "shared"
            for tree in trees:
                usage[tree, category] += size
            usage[None, "attributed"] += size
        else:
            usage[None, "unattributed" if kind == "unit" else kind] += size


def prune_manifests(manifests, retained):
    for path, data, active in manifests:
        retired = retained.intersection(data.get("retired", []))
        if not active:
            retired.update(retained.intersection(data["units"]))
        units = data["units"] if active else []
        if (units or retired) and units == data["units"] and retired == set(data.get("retired", [])):
            continue
        # A recorder in another slot may have retired this root during the walk.
        with root_lock(path.parent.parent):
            if json.loads(path.read_bytes()) != data:
                continue
            if not units and not retired:
                path.unlink()
            else:
                write_root(path, {**data, "units": units, "retired": sorted(retired)}, keep_age=True)


def rollout_blockers(trees, pool_device):
    blockers = []
    for tree in trees:
        path = Path(tree)
        shim = path / "scripts/cargo-slot/cargo"
        if not os.access(shim, os.X_OK) or b"# cargo-slot roots protocol 2\n" not in shim.read_bytes():
            blockers.append(f"{tree} (older or missing shim)")
        target = path / "target"
        if path.stat().st_dev != pool_device or (target.exists() and target.stat().st_dev != pool_device):
            blockers.append(f"{tree} (different filesystem from slots)")
    return blockers


def clear_slot_manifests(slot):
    root = slot.parent / "state/roots"
    if root.parent.is_symlink() or root.is_symlink():
        return
    with directory(root / slot.name) as fd:
        if fd is not None:
            with root_lock(root):
                for name in os.listdir(fd):
                    if name.endswith(".json"):
                        os.unlink(name, dir_fd=fd)


def check_rollout(slot, args, manifests, trees_for_repo):
    repositories = {data["repository"] for _, data, _ in manifests}
    if slot.parent.name == "cargo-slots" and (slot.parent.parent / "HEAD").is_file():
        repositories.add(str(slot.parent.parent))
    if args.repository:
        repositories.add(args.repository)
    trees = {tree for repo in repositories for tree in trees_for_repo(repo).values()}
    if not trees:
        raise SystemExit("roots GC needs a Git checkout to verify the pool's worktrees")
    blockers = rollout_blockers(sorted(trees), slot.stat().st_dev)
    if blockers and args.apply:
        raise SystemExit("roots GC --apply blocked by\n  " + "\n  ".join(blockers))
    unseen = [reason for reason in blockers if reason not in args.reported_blockers]
    if unseen:
        print("roots GC --apply blocked by\n  " + "\n  ".join(unseen), file=sys.stderr)
        args.reported_blockers.update(unseen)


def inspect_slot(slot, args, usage, linked, *, live_preview=False):
    now = time.time()
    # Take a fresh membership snapshot under each lease. A new agent may have
    # finished building in this slot while the previous slot was being swept.
    trees_for_repo = cache(live_worktrees)
    purge = args.command == "gc" and args.scope == "all"
    if purge:
        owners, retired, manifests = {}, set(), []
    else:
        owners, retired, manifests = read_roots(slot, now - args.root_hours * HOUR, trees_for_repo)
    if args.command == "report":
        report_slot(slot, owners, usage, linked)
        return

    if args.mode == "roots":
        check_rollout(slot, args, manifests, trees_for_repo)
    manual = args.command == "gc"
    scanned = protected = on_grace = candidates = amount = total = 0
    removals = set()
    retained_retired = set()
    for name, parent, entry, _ in caches(slot):
        scanned += 1
        rooted = args.mode == "roots" and name in owners
        if rooted:
            protected += 1
            if not manual:
                continue
        hours = args.hours
        if not rooted and args.mode == "roots" and name in retired:
            hours = args.retired_hours
            on_grace += 1
        result = measure(parent, entry, None, (), cutoff=None if purge else now - hours * HOUR, inventory=manual)
        if result is not None:
            size, cold = result
            total += size
        if rooted or result is None or not cold:
            if name in retired:
                retained_retired.add(name)
            continue
        candidates += 1
        amount += size
        if args.apply:
            if manual:
                removals.add(name)
            else:
                shutil.rmtree(entry, dir_fd=parent)
    # Inventory before unlinking: removing one hard link can change the
    # apparent exclusive size of a later entry in the same slot.
    if removals:
        for name, parent, entry, _ in caches(slot):
            if name in removals:
                shutil.rmtree(entry, dir_fd=parent)
    if args.apply and purge:
        clear_slot_manifests(slot)
    elif args.apply:
        prune_manifests(manifests, retained_retired)
    if candidates or args.command != "leased":
        action = "removed" if args.apply else "eligible"
        if live_preview:
            action += " (busy, live estimate)"
        ages = f"{scanned - protected - on_grace:,} at {args.hours}h ordinary age limit"
        if purge:
            ages = "all build units and incremental caches"
        elif args.mode == "roots":
            ages = (f"{protected:,} protected by {args.root_hours}h roots, "
                    f"{on_grace:,} at {args.retired_hours}h retired grace, " + ages)
        sizes = f"{amount / 1e9:,.2f} GB"
        if manual:
            sizes += f" / {total / 1e9:,.2f} GB"
        print(f"slot {slot.name}: {candidates:,} / {scanned:,} entries {action}, {sizes} excluding hard-linked files"
              f" ({ages})", file=sys.stderr)
    return candidates, scanned, amount, total


@contextmanager
def lease(slot, inherited=False):
    lock_path = slot.with_suffix(".lock")
    with lock_path.open("rb") as lock:
        fd = lock.fileno()
        # A shim or an outer flock can already own this open file description.
        if inherited:
            for entry in os.listdir("/proc/self/fd"):
                other = int(entry)
                try:
                    if other != fd and os.path.sameopenfile(fd, other):
                        fd = other
                        break
                except OSError:
                    continue
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            yield False
        else:
            yield True


def pool_slots(root):
    return sorted(slot for slot in root.iterdir()
                  if slot.name.isdigit() and not slot.is_symlink() and slot.is_dir())


def skip_disabled(slot):
    if gc_disabled_marker(slot.parent / "state", slot.name).exists():
        print(f"slot {slot.name}: GC disabled, skipped", file=sys.stderr)
        return True
    return False


def inspect_pool(root, args, usage, linked):
    totals = []
    for slot in pool_slots(root):
        if args.command == "gc" and skip_disabled(slot):
            continue
        with lease(slot) as acquired:
            if acquired:
                totals.append(inspect_slot(slot, args, usage, linked))
            elif args.command == "report":
                print(f"slot {slot.name}: busy, skipped")
            else:
                totals.append(inspect_slot(slot, args, usage, linked, live_preview=True))
    return totals


def sweep_pool(root, args, usage, linked):
    state = root / "state"
    state.mkdir(exist_ok=True)
    totals = []
    with ((state / "collector.lock").open("a") as collector,
          (state / "gc.lock").open("a") as legacy_gate,
          ExitStack() as locks):
        fcntl.flock(collector, fcntl.LOCK_EX)
        # Earlier collectors take this lock exclusively before reserving
        # slots. Earlier schedulers take it shared and can still dispatch.
        fcntl.flock(legacy_gate, fcntl.LOCK_SH)
        pending = {}
        # Reserve the sweep's slots atomically with respect to dispatch. The
        # collector still takes each slot's lease before deleting any files.
        with transaction(state):
            for slot in pool_slots(root):
                if skip_disabled(slot):
                    continue
                lock = locks.enter_context(gc_slot_lock(state, slot.name).open("a"))
                fcntl.flock(lock, fcntl.LOCK_EX)
                pending[slot] = lock

        first_scan = True
        while pending:
            for slot in list(pending):
                if skip_disabled(slot):
                    pending.pop(slot).close()
                    continue
                with lease(slot) as acquired:
                    if acquired:
                        if not skip_disabled(slot):
                            totals.append(inspect_slot(slot, args, usage, linked))
                    elif first_scan:
                        print(f"slot {slot.name}: busy, waiting for the build lease", file=sys.stderr)
                if acquired:
                    pending.pop(slot).close()
            first_scan = False
            # Poll the remaining leases independently and allow Ctrl-C to
            # release all reservations while older builds continue.
            if pending:
                time.sleep(0.25)
    return totals


def positive(value):
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("expected a positive whole number")
    return number


def days_as_hours(value):
    return 24 * positive(value)


def age_options(cmd, prefix, what):
    group = cmd.add_mutually_exclusive_group()
    group.add_argument(f"--{prefix}hours", type=positive, help=f"{what} in whole hours")
    group.add_argument(f"--{prefix}days", type=days_as_hours, dest=prefix.replace("-", "_") + "hours",
                       metavar="DAYS", help=f"{what} in whole days (24 hours each)")


def configured_hours(parser, cli_hours, env, default, *, legacy_days=True):
    if cli_hours is not None:
        return cli_hours
    units = [("HOURS", 1), ("DAYS", 24)] if legacy_days else [("HOURS", 1)]
    for suffix, multiplier in units:
        name = f"NIXIE_CARGO_{env}_{suffix}"
        if name in os.environ:
            try:
                return multiplier * positive(os.environ[name])
            except (ValueError, argparse.ArgumentTypeError):
                parser.error(f"{name} must be a positive whole number")
    return default


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="command", required=True)
    gc = cmds.add_parser("gc", help="preview busy slots live, or take scheduler priority to collect")
    gc.add_argument("scope", nargs="?", choices=("all",), help="collect every build unit and incremental cache")
    leased = cmds.add_parser("leased", help="caller already owns the build-dir lease")
    report = cmds.add_parser("report", help="allocated bytes in idle slots")
    for cmd in (gc, leased, report):
        age_options(cmd, "root-", "live-root lifetime")
    for cmd in (gc, leased):
        cmd.add_argument("--mode", choices=("atime", "roots"))
        age_options(cmd, "", "ordinary cache age limit")
        cmd.add_argument("--retired-hours", type=positive, help="retired-unit grace in whole hours")
    gc.add_argument("--apply", action="store_true")
    leased.add_argument("--dry-run", dest="apply", action="store_false")
    leased.add_argument("slots", type=Path, nargs="+")
    args = parser.parse_args()
    purge = args.command == "gc" and args.scope == "all"
    if purge and any(value is not None for value in (args.mode, args.hours, args.root_hours, args.retired_hours)):
        parser.error("gc all cannot be combined with a retention mode or age limit")
    if purge:
        args.mode = "all"
    else:
        args.root_hours = configured_hours(parser, args.root_hours, "ROOT", 6)
        if args.command != "report":
            args.mode = args.mode or os.getenv("NIXIE_CARGO_GC_MODE", "atime")
            if args.mode not in ("atime", "roots"):
                parser.error("invalid NIXIE_CARGO_GC_MODE")
            args.hours = configured_hours(parser, args.hours, "GC", 24)
            args.retired_hours = configured_hours(parser, args.retired_hours, "RETIRED", 1, legacy_days=False)
    if args.command != "report" and args.mode == "roots":
        args.reported_blockers = set()
        repo = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        args.repository = os.fsdecode(repo.stdout).rstrip("\n") if repo.returncode == 0 else None
    usage = Counter()
    linked = {}
    if args.command == "leased":
        for slot in args.slots:
            if not slot.is_dir():
                continue
            if slot.with_suffix(".lock").is_file():
                with lease(slot, inherited=True) as acquired:
                    if acquired:
                        if not skip_disabled(slot):
                            inspect_slot(slot, args, usage, linked)
                    else:
                        print(f"slot {slot.name}: busy, skipped", file=sys.stderr)
            else:
                inspect_slot(slot, args, usage, linked)  # standalone build directory
        return
    root = pool_root()
    totals = []
    if root.exists():
        apply = args.command == "gc" and args.apply
        if apply and args.mode == "roots":
            # Check known rollout blockers before asking builds to yield.
            # inspect_slot verifies them again under the lease before deleting.
            trees_for_repo = cache(live_worktrees)
            expiry = time.time() - args.root_hours * HOUR
            for slot in pool_slots(root):
                if gc_disabled_marker(root / "state", slot.name).exists():
                    continue
                _, _, manifests = read_roots(slot, expiry, trees_for_repo)
                check_rollout(slot, args, manifests, trees_for_repo)
        inspect = sweep_pool if apply else inspect_pool
        totals = inspect(root, args, usage, linked)
    if args.command == "gc":
        count, scanned, amount, total = map(sum, zip((0, 0, 0, 0), *totals))
        action = "removed" if args.apply else "eligible"
        print(f"pool: {count:,} / {scanned:,} entries {action}, {amount / 1e9:,.2f} GB / {total / 1e9:,.2f} GB"
              " excluding hard-linked files", file=sys.stderr)
    if args.command == "report":
        for size, trees in linked.values():
            for tree in trees:
                usage[tree, "linked"] += size
        print(f"{'exclusive bytes':>17} {'shared bytes':>17} {'hard-linked bytes':>17}  worktree")
        trees = set(live_worktrees().values()) | {tree for tree, _ in usage if tree is not None}
        for tree in sorted(trees, key=lambda tree: (-usage[tree, "exclusive"], tree)):
            print(f'{usage[tree, "exclusive"]:17,} {usage[tree, "shared"]:17,} {usage[tree, "linked"]:17,}  {tree}')
        print(f'attributed {usage[None, "attributed"]:,}  unattributed {usage[None, "unattributed"]:,}  '
              f'incremental {usage[None, "incremental"]:,}  hard-linked files {sum(size for size, _ in linked.values()):,} bytes')


if __name__ == "__main__":
    main()
