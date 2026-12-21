"""Read Cargo's artifact stream under the slot lease and publish one build root."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from roots import registration, root_lock, write_root

UNIT_HASH = re.compile(r"[0-9a-f]{16}")


def unit_name(slot, path):
    parts = path.parts
    if path.is_relative_to(slot):
        parts = path.relative_to(slot).parts
        for i in (1, 2):  # profile or target/profile
            if (len(parts) >= i + 4 and parts[i] == "build" and UNIT_HASH.fullmatch(parts[i + 2])
                    and parts[i + 3] == "out" and ".." not in parts):
                return str(Path(*parts[:i + 3]))
    return None


def artifact_units(slot, event):
    if event["reason"] == "build-script-executed":
        return {unit_name(slot, Path(event["out_dir"]))}
    units = set()
    for name in event["filenames"]:
        path = Path(name)
        unit = unit_name(slot, path)
        if unit is None and not path.is_relative_to(slot):
            # Cargo reports the exported target-dir name for top-level outputs.
            # Only attribute it when the slot output really is the same inode.
            with open(event["manifest_path"], "rb") as manifest:
                package = tomllib.load(manifest)["package"]["name"]
            if re.fullmatch(r"[\w-]+", package):
                for depth in ("*", "*/*"):
                    for out in slot.glob(f"{depth}/build/{package}/*/out/*"):
                        if out.samefile(path):
                            unit = unit_name(slot, out)
                            break
                    if unit:
                        break
        units.add(unit)
    return units or {None}


def record(slot, repository, tree, key, units, complete):
    if not units:
        return
    directory = slot.parent / "state/roots"
    parent = directory / slot.name
    parent.mkdir(parents=True, exist_ok=True)
    info = os.stat(tree)
    tree_id = f"{info.st_dev}-{info.st_ino}"
    digest = hashlib.sha256(f"{tree_id}/{key}".encode()).hexdigest()
    root = parent / (digest + ".json")
    checkout = registration(tree, create=True)
    with root_lock(directory):
        old = json.loads(root.read_bytes()) if root.exists() else {}
        retired = set(old.get("retired", []))
        previous = set(old.get("units", []))
        if old.get("registration", checkout) != checkout:
            retired.update(previous)
            previous.clear()
        peers = []
        for path in directory.glob(f"[0-9]*/{root.name}"):
            if path != root:
                try:
                    peer = json.loads(path.read_bytes())
                except FileNotFoundError:
                    continue  # A pre-rollout atime collector pruned this manifest.
                if peer["units"]:
                    peers.append((path, peer))
        if complete:
            retired.update(previous)
        elif any(peer.get("registration", checkout) == checkout for _, peer in peers):
            # Partial spills cannot displace a previously recorded build.
            retired.update(units)
            units = previous
        else:
            units.update(previous)
        write_root(root, {"repository": repository, "tree": tree, "id": tree_id, "registration": checkout,
                          "units": sorted(units), "retired": sorted(retired - units)})
        if complete:
            # Publish first. An interrupted handoff can only leave extra protection.
            for path, peer in peers:
                peer["retired"] = sorted(set(peer.get("retired", [])) | set(peer["units"]))
                peer["units"] = []
                write_root(path, peer, keep_age=True)


def main():
    slot, repository, tree, key, mode = sys.argv[1:]
    slot = Path(slot).absolute()
    units = set()
    finished = False
    for line in sys.stdin.buffer:
        event = None
        try:
            if line.startswith(b"{"):
                event = json.loads(line)
        except (UnicodeError, ValueError):
            pass
        reason = event.get("reason") if isinstance(event, dict) else None
        if mode == "forward" or reason not in (
                "compiler-artifact", "build-script-executed", "compiler-message", "build-finished"):
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
        if reason in ("compiler-artifact", "build-script-executed"):
            try:
                units.update(artifact_units(slot, event))
            except (OSError, KeyError, ValueError, TypeError):
                units.add(None)
        elif reason == "build-finished":
            finished = event.get("success") is True
    complete = finished and None not in units
    units.discard(None)
    try:
        record(slot, repository, tree, key, units, complete)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"cargo-slot: could not record build root: {error}", file=sys.stderr)


if __name__ == "__main__":
    main()
