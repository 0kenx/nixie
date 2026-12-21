"""Serialize and atomically publish Cargo root metadata across slot leases."""
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import subprocess
import tempfile
import uuid


@contextmanager
def root_lock(directory):
    with (directory / "roots.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def write_root(path, data, keep_age=False):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as tmp:
        try:
            json.dump(data, tmp)
            tmp.close()
            if keep_age:
                info = path.stat()
                os.utime(tmp.name, ns=(info.st_atime_ns, info.st_mtime_ns))
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def registration(tree, create=False):
    # Git removes this private file along with the worktree registration.
    path = Path(os.fsdecode(subprocess.check_output(
        ["git", "-C", tree, "rev-parse", "--absolute-git-dir"]
    )).rstrip("\n")) / "cargo-slot-id"
    if create:
        try:
            # Publish the token atomically, even if two different pools record it.
            path.symlink_to(uuid.uuid4().hex)
        except FileExistsError:
            pass
    try:
        return os.readlink(path)
    except FileNotFoundError:
        return None
