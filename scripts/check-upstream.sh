#!/usr/bin/env bash
# Check the separately versioned graph development at its pinned revision.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
scratch="${XDG_STATE_HOME:-$HOME/.local/state}/agent-scratch/algorithm-analysis"
mkdir -p "$scratch"
dest="${1:-$scratch/upstream-check}"
sha=8b0d817a1ef2a510cde1fa489c44a80cf36e13da
if [[ ! -e "$dest" ]]; then
  git init -q "$dest"
  git -C "$dest" remote add origin https://github.com/formal-network-science/lean4-nagamochi1992.git
  git -C "$dest" fetch --depth 1 origin "$sha"
  git -C "$dest" checkout --detach FETCH_HEAD
fi
cd "$dest"
if [[ "$(git rev-parse HEAD)" != "$sha" ]] || ! git diff --quiet HEAD --; then
  echo "Use a clean checkout at $sha or a fresh directory." >&2
  exit 1
fi
while read -r path line; do
  sed -n "${line}p" "$path" | grep -q '^theorem '
done < <(sed -n 's/.*upstream: \(.*\)#L\([0-9]*\)$/\1 \2/p' "$root/scripts/algorithms.yaml")
# Compare the program text in upstream order, including the standalone heap operations.
python3 - "$root" <<'PY'
from difflib import unified_diff
from pathlib import Path
import sys

lib = Path(sys.argv[1]) / "AlgorithmAnalysis"
source = Path("Nagamochi1992/Programs/Code.lean").read_text(encoding="utf-8")
cut = (lib / "Graphs/Cuts/NagamochiIbaraki.lean").read_text(encoding="utf-8")
heap = (lib / "RAM/HollowHeap/Program.lean").read_text(encoding="utf-8")


def body(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


first = "/-! ### Lists of edges"
pivot = "/-! ### CAPFOREST"
expected = body(source, first, "end Nagamochi1992.Programs")
actual = (body(cut, first, pivot)
          + body(heap, "/-! ### A priority queue", "end AlgorithmAnalysis.RAM.HollowHeap")
          + body(cut, pivot, "end AlgorithmAnalysis.NagamochiIbaraki"))
if actual != expected:
    sys.stderr.writelines(unified_diff(expected.splitlines(True), actual.splitlines(True),
                                      fromfile="upstream", tofile="library"))
    raise SystemExit("RAM program text differs from the pinned revision")
PY
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
lake build
lake build NetworkScience NetSciGraphTheory
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Nagamochi1992/paper_routes.tsv --accept docs/Nagamochi1992/route_differences.tsv
