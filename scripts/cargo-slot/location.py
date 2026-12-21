"""Keep one stable pool path, including for shims in older worktrees."""
import argparse
import ctypes
import fcntl
import os
from pathlib import Path
import subprocess


def exchange(directory, link):
    # Linux renameat2(RENAME_EXCHANGE). Even a shim that does not take the
    # setup lock sees the same directory inode and all the same leases.
    libc = ctypes.CDLL(None, use_errno=True)
    if not hasattr(libc, "renameat2"):
        raise SystemExit("moving a populated pool requires renameat2")
    at_fdcwd, rename_exchange = -100, 2
    if libc.renameat2(at_fdcwd, os.fsencode(directory), at_fdcwd, os.fsencode(link), rename_exchange):
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))


def install(common, migrate):
    pool = common / "cargo-slots"
    # Separate Git dirs and bare repositories have no predictable ignored
    # path beside their metadata. Leave those and explicit overrides alone.
    if common.name != ".git":
        if migrate:
            raise SystemExit("expected a .git directory in the main checkout")
        return
    target = common.parent / ".nixie-cargo-slots"
    link = "../" + target.name
    with (common / "cargo-slot-location.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if pool.is_symlink():
            if not pool.is_dir():
                raise SystemExit(f"broken pool link: {pool}")
            return
        if pool.exists():
            if not migrate:
                return
            if not pool.is_dir():
                raise SystemExit(f"expected a directory at {pool}")
            # Exclusive creation refuses a collision, including a dangling link.
            target.symlink_to(link)
            try:
                exchange(pool, target)
            except (OSError, SystemExit):
                target.unlink()
                raise
        else:
            target.mkdir(mode=0o700)
            try:
                pool.symlink_to(link)
            except FileExistsError:
                # An older shim may have created the directory concurrently.
                target.rmdir()
                if not pool.is_dir():
                    raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--migrate", action="store_true")
    args = parser.parse_args()
    if os.environ.get("NIXIE_CARGO_SLOT_ROOT"):
        raise SystemExit("explicit pools cannot be relocated")
    git_dir = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"])
    install(Path(os.fsdecode(git_dir).rstrip("\n")), args.migrate)
