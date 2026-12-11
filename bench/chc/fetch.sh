#!/usr/bin/env bash
# Fetch the CHC-COMP 2026 benchmarks (issue #207) into `<repo>/chc-comp`, or
# into the directory given as $1. The checkout is pinned: the verdicts in
# `bench/chc/expected.tsv` are read from this commit's `.yml` files.
#
# Only the three arithmetic tracks this repository measures are checked out
# (sparse): LIA-Lin, LIA (nonlinear clauses) and LRA-Lin, with the task
# lists (`*.set`) of every track.
set -euo pipefail

REPO=https://github.com/chc-comp/chc-comp26-benchmarks.git
COMMIT=b4fa7a708e5863bbcdb5de50d692ead3a67cbedc
TRACKS=(LIA-Lin LIA LRA-Lin)

root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
dest=${1:-$root/chc-comp}

if [[ -d $dest/.git ]] && [[ $(git -C "$dest" rev-parse HEAD) == "$COMMIT" ]]; then
    echo "chc-comp: $dest already at ${COMMIT:0:12}"
    exit 0
fi

mkdir -p "$dest"
git -C "$dest" init -q
git -C "$dest" remote remove origin 2>/dev/null || true
git -C "$dest" remote add origin "$REPO"
git -C "$dest" sparse-checkout init --no-cone
# The task lists first, to learn which directories the tracks use.
git -C "$dest" sparse-checkout set '/*.set' '/properties/'
git -C "$dest" fetch -q --depth 1 --filter=blob:none origin "$COMMIT"
git -C "$dest" checkout -q FETCH_HEAD
dirs=$(for t in "${TRACKS[@]}"; do sed 's|^\./||; s|/[^/]*$||' "$dest/$t.set"; done | sort -u)
# shellcheck disable=SC2086
git -C "$dest" sparse-checkout set '/*.set' '/properties/' $(printf '/%s/\n' $dirs)
echo "chc-comp: ${COMMIT:0:12} checked out in $dest ($(for t in "${TRACKS[@]}"; do printf '%s %s  ' "$t" "$(wc -l <"$dest/$t.set")"; done))"
