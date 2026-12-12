#!/usr/bin/env bash
# Run from any directory. Use the same lock as all other Lean jobs.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CUDA_VISIBLE_DEVICES=""
lock=${LEAN_POOL_LOCK:?Set LEAN_POOL_LOCK to the shared Lean lock file}
locked() {
    flock -w 900 "$lock" env LEAN_NUM_THREADS=1 "$@"
}
(
    cd lean
    locked lake build HoloEmit.E8 e8-dump
    locked lake env leanchecker --fresh HoloEmit.E8
)
locked python3 -I -B -W error studies/e8/audit.py
python3 -I -B studies/e8/verify.py | cmp - studies/e8/results.json
python3 -I -O -B studies/e8/verify.py | cmp - studies/e8/results.json
python3 -I -B -W error studies/e8/verify.py | cmp - studies/e8/results.json
cat studies/e8/results.json
sha256sum -c studies/e8/SHA256SUMS
