#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building CurvedMCFMult1 ==="
lake build CurvedMCFMult1

echo "=== 2. Running PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Running PrintAxioms_All.lean (226 declarations) ==="
lake env lean PrintAxioms_All.lean

echo "=== 4. Scanning for sorry / admit / custom axiom / unsafe ==="
if grep -rnE '\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^[[:space:]]*((public|private|protected|noncomputable)[[:space:]]+)*axiom[[:space:]]' CurvedMCFMult1 CurvedMCFMult1.lean PrintAxioms.lean PrintAxioms_All.lean; then
  echo "FAIL: forbidden token found" >&2
  exit 1
fi

echo "PASS: CurvedMCFMult1 verified cleanly."
