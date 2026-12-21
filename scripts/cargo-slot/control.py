"""Operator commands for the local Cargo slot pool."""
import argparse
import os
from pathlib import Path
import sys

from roots import write_root
from schedule import QUEUE_ORDER, bumped_tickets, gc_disabled_marker, pool_root, queue, ticket_version, transaction


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="Cargo slot pool directory")
    cmds = parser.add_subparsers(dest="command", required=True)
    cmds.add_parser("queue-paths", help="write display-ordered queue paths as NUL-separated bytes")
    bump = cmds.add_parser("bump", help="move a waiting build to the front of the queue")
    bump.add_argument("position", type=int, help="position shown by just cargo-slots")
    for command in ("disable", "enable"):
        gc = cmds.add_parser(command, help=f"{command} garbage collection for a slot")
        gc.add_argument("target", choices=("slot",))
        gc.add_argument("number", type=int)
    args = parser.parse_args()
    root = args.root or pool_root()
    state = root / "state"
    if args.command == "queue-paths":
        for path in queue(state, prune=False):
            sys.stdout.buffer.write(os.fsencode(path) + b"\0")
        return

    if args.command == "bump":
        if not state.is_dir():
            parser.error("the Cargo queue is empty")
        with transaction(state):
            waiting = queue(state)
            if not 1 <= args.position <= len(waiting):
                parser.error(f"queue position {args.position} does not exist")
            path = list(waiting)[args.position - 1]
            record = waiting[path]
            if ticket_version(path) < 3:
                parser.error(f"PID {record.pid} queued before bump support; it must be resubmitted with the updated shim")
            live_names = {ticket.name for ticket in waiting}
            order = [path.name]
            order.extend(name for name in bumped_tickets(state) if name != path.name and name in live_names)
            write_root(state / QUEUE_ORDER, order)
        print(f"cargo-slot: bumped PID {record.pid} to the front of the queue")
        return

    slots = int(os.getenv("NIXIE_CARGO_SLOTS", "2"))
    if args.number < 0 or (args.number >= slots and not (root / f"{args.number}.lock").is_file()):
        parser.error(f"slot {args.number} is outside the pool")
    state.mkdir(parents=True, exist_ok=True)
    with transaction(state):
        marker = gc_disabled_marker(state, args.number)
        if args.command == "disable":
            marker.touch()
        else:
            marker.unlink(missing_ok=True)
    print(f"cargo-slot: GC {args.command}d for slot {args.number}")


if __name__ == "__main__":
    main()
