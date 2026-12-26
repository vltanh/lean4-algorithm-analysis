#!/usr/bin/env bash
# Check the full, separately versioned graph development in a new directory.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
scratch="${XDG_STATE_HOME:-$HOME/.local/state}/agent-scratch/graph-ram"
mkdir -p "$scratch"
dest="${1:-$scratch/upstream-check}"
if [[ -e "$dest" ]]; then echo "Choose a fresh checkout path." >&2; exit 1; fi
sha=8b0d817a1ef2a510cde1fa489c44a80cf36e13da
git init -q "$dest"
cd "$dest"
git remote add origin https://github.com/formal-network-science/lean4-nagamochi1992.git
git fetch --depth 1 origin "$sha"
git checkout --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = "$sha"
# Compare the definitions from the opening namespace through the end of the file.
sed -n '/^namespace Nagamochi1992/,$p' Nagamochi1992/Programs/Code.lean |
  diff -u - <(sed -n '/^namespace Nagamochi1992/,$p' "$root/GraphRAM/Nagamochi1992/Programs/Code.lean")
lake exe cache get
lake build
lake build NetworkScience NetSciGraphTheory
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Nagamochi1992/paper_routes.tsv --accept docs/Nagamochi1992/route_differences.tsv
