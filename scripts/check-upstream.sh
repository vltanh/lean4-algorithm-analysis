#!/usr/bin/env bash
# Check the full, separately versioned graph development in a new directory.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="${1:-upstream-check}"
if [[ -e "$dest" ]]; then echo "Choose a fresh checkout path." >&2; exit 1; fi
sha=8b0d817a1ef2a510cde1fa489c44a80cf36e13da
git init -q "$dest"
cd "$dest"
git remote add origin https://github.com/formal-network-science/lean4-nagamochi1992.git
git fetch --depth 1 origin "$sha"
git checkout --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = "$sha"
# The executable source for the upstream algorithms has not changed.
sed '/^module$/d; s/^public import /import /; /^@\[expose\] public section$/d' Nagamochi1992/Programs/Code.lean |
  diff -u - <(tail -n +2 "$root/Nagamochi1992/Programs/Code.lean")
lake exe cache get
lake build
lake build NetworkScience NetSciGraphTheory
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Nagamochi1992/paper_routes.tsv --accept docs/Nagamochi1992/route_differences.tsv
