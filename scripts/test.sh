#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
scratch="${XDG_STATE_HOME:-$HOME/.local/state}/agent-scratch/algorithm-analysis"
mkdir -p "$scratch"
tmp="$(mktemp -d -p "$scratch" check.XXXXXXXX)"
export TMPDIR="$tmp"
echo "Test outputs in $tmp"
lake build
python3 scripts/check_sync.py
for example in examples/*.lean; do
  lake env lean "$example"
done
lake env lean scripts/Client.lean
lake env lean scripts/Example.lean
lake env lean scripts/Audit.lean | tee "$tmp/axioms.txt"
diff -u scripts/axioms.txt "$tmp/axioms.txt"
lake env lean scripts/Export.lean > "$tmp/programs.json"
python3 scripts/replay.py "$tmp/programs.json" | tee "$tmp/replay.json"
diff -u scripts/replay.json "$tmp/replay.json"
"${CXX:-c++}" -std=c++20 -O2 scripts/orders.cpp -o "$tmp/orders"
"$tmp/orders" | tee "$tmp/orders.csv"
diff -u scripts/orders.csv "$tmp/orders.csv"
lake env bash scripts/suite.sh
lake env bash scripts/differential.sh
