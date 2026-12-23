#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tasks=()
for name in applications weighted flow; do
  lean --run scripts/Suite.lean "$name" &
  tasks+=("$!")
done
for part in 0 1 2 3; do
  lean --run scripts/Suite.lean simple "$part" &
  tasks+=("$!")
done
failure=0
for pid in "${tasks[@]}"; do
  wait "$pid" || failure=1
done
exit "$failure"
