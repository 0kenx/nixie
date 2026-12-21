#!/usr/bin/env bash
# Usage: cargo-build-gc.sh [--dry-run] [--hours N] BUILD_DIR...
# Shared slots take or reuse their lease. Use just cargo-slots-gc for a pool-wide preview.
exec python3 "$(dirname "$0")/cargo-slot/collect.py" leased "$@"
