#!/usr/bin/env bash
set -euo pipefail

project_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -x "$project_root/.elan/bin/lake" ]]; then
  export ELAN_HOME="$project_root/.elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "Lean's lake command is required. Install elan, then rerun this script." >&2
  exit 2
fi

if command -v rg >/dev/null 2>&1; then
  if rg -n --glob '*.lean' '^\s*(axiom|sorry|admit)\b' src; then
    echo "Refusing verification: trusted source contains sorry, admit, or axiom." >&2
    exit 1
  fi
else
  if grep -rnE --include='*.lean' '^[[:space:]]*(axiom|sorry|admit)\b' src; then
    echo "Refusing verification: trusted source contains sorry, admit, or axiom." >&2
    exit 1
  fi
fi

lake build
lake env lean scripts/PrintAxioms.lean
