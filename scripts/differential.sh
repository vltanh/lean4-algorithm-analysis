#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
workers="${ALGORITHM_ANALYSIS_TEST_JOBS:-4}"
printf '%s\0' scripts/tests/*.lean | xargs -0 -n 1 -P "$workers" lean --run
