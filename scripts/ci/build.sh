#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Build the 26 modules (see lean/VENDORED.md for the origin of each) ONE target per `lake build`, in
# dependency order. A target is built only after everything it imports has been built by an earlier line of the list.
# usage: scripts/ci/build.sh      (from the repository root, after scripts/ci/setup.sh)
set -eo pipefail
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
mkdir -p "$ROOT/out/logs"
cd "$ROOT/lean"
MODULES="
LRSpectrumFull.LonelyNP
LRSpectrumFull.LonelyNPWindow
LRSpectrumFull.LonelyNPSearch2
LRSpectrumFull.RandomRunners.Trivial
LRSpectrumFull.RandomRunners.Hyperplane
LRSpectrumFull.RandomRunners.Schur
LRSpectrumFull.RandomRunners.Colour
LRSpectrumFull.RandomRunners.Placements
LRSpectrumFull.Sext6.Gen5.Check
LRSpectrumFull.Sext6.Gen5.Lemmas
LRSpectrumFull.Sext6.Gen5.Rplus
LRSpectrumFull.Sext6.Gen5.Flag
LRSpectrumFull.Sext6.Gen5.Gram
LRSpectrumFull.Sext6.Gen5.Link
LRSpectrumFull.Sext6.Gen5.Sound
LRSpectrumFull.Sext6.Gen5.Rep5
LRSpectrumFull.Sext6.Gen5.Alive
LRSpectrumFull.Sext6.Gen5.Plane
LRSpectrumFull.Sext6.Gen5.Sym
LRSpectrumFull.Sext6.Gen5.CritExc
LRSpectrumFull.RandomRunners.Count5Spec
LRSpectrumFull.NewLaws.Basic
LRSpectrumFull.NewLaws.RootTori
LRSpectrumFull.NewLaws.RootToriCounts
LRSpectrumFull.RandomRunners.Audit
LRSpectrumFull.NewLaws.Audit
"
n=0
for M in $MODULES; do
  n=$((n+1)); echo "[$n/26] $M start $(date -u +%T)"
  if ! /usr/bin/time -f '%e %M' -o "$ROOT/out/time.txt" lake build "$M" > "$ROOT/out/logs/$M.log" 2>&1; then
    cat "$ROOT/out/logs/$M.log" "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/26] $M ok wall=${secs}s peak=$((kb/1024))MB"
  grep -E 'warning|error|sorry' "$ROOT/out/logs/$M.log" | head -5 || true
done
echo "BUILD PASS (26 modules)"
