#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

EXPECTED_BLOB="$(tr -d '[:space:]' < Certification/SEMANTIC_CHALLENGE_FROZEN_GIT_BLOB)"
ACTUAL_BLOB="$(git hash-object Certification/SemanticChallenge.lean)"

if [[ "$ACTUAL_BLOB" != "$EXPECTED_BLOB" ]]; then
  echo "SEMANTIC_COMPARATOR_CHALLENGE_MUTATED=1"
  echo "EXPECTED_BLOB=$EXPECTED_BLOB"
  echo "ACTUAL_BLOB=$ACTUAL_BLOB"
  exit 3
fi

# A toolchain-matched comparator/lean4export pair.  `lean4export` reads the
# project's `.olean` files directly, so it MUST be built with exactly the Lean
# version in `lean-toolchain`; otherwise the export dies with an opaque
# "incompatible header".  `COMPARATOR_TOOLCHAIN_BIN` points at a directory
# holding such a pair and is prepended to `PATH`.
COMPARATOR_TOOLCHAIN_BIN="${COMPARATOR_TOOLCHAIN_BIN:-$HOME/.local/rhv2-comparator/bin}"
if [[ -d "$COMPARATOR_TOOLCHAIN_BIN" ]]; then
  PATH="$COMPARATOR_TOOLCHAIN_BIN:$PATH"
  export PATH
fi

if [[ -z "${COMPARATOR_NANODA:-}" && -x /usr/local/bin/nanoda_bin ]]; then
  COMPARATOR_NANODA=/usr/local/bin/nanoda_bin
fi

COMPARATOR_BIN="${COMPARATOR_BIN:-comparator}"

if [[ "$COMPARATOR_BIN" == */* ]]; then
  [[ -x "$COMPARATOR_BIN" ]] || {
    echo "SEMANTIC_COMPARATOR_INFRA_MISSING=comparator:$COMPARATOR_BIN"
    exit 4
  }
else
  command -v "$COMPARATOR_BIN" >/dev/null 2>&1 || {
    echo "SEMANTIC_COMPARATOR_INFRA_MISSING=comparator"
    exit 4
  }
fi

if [[ -z "${COMPARATOR_LANDRUN:-}" ]]; then
  command -v landrun >/dev/null 2>&1 || {
    echo "SEMANTIC_COMPARATOR_INFRA_MISSING=landrun"
    exit 4
  }
fi

if [[ -z "${COMPARATOR_LEAN4EXPORT:-}" ]]; then
  command -v lean4export >/dev/null 2>&1 || {
    echo "SEMANTIC_COMPARATOR_INFRA_MISSING=lean4export"
    exit 4
  }
fi

command -v systemd-run >/dev/null 2>&1 || {
  echo "SEMANTIC_COMPARATOR_INFRA_MISSING=systemd-run"
  exit 4
}

# Fail loudly and specifically on an exporter/toolchain mismatch.
EXPECTED_LEAN="$(tr -d '[:space:]' < lean-toolchain | sed 's|.*:v||')"
EXPORT_BIN="${COMPARATOR_LEAN4EXPORT:-lean4export}"
ACTUAL_LEAN="$("$EXPORT_BIN" --version 2>/dev/null \
  | sed -n 's/.*"lean":{[^}]*"version":"\([^"]*\)".*/\1/p')"
if [[ "$ACTUAL_LEAN" != "$EXPECTED_LEAN" ]]; then
  echo "SEMANTIC_COMPARATOR_TOOLCHAIN_MISMATCH=1"
  echo "EXPECTED_LEAN=$EXPECTED_LEAN"
  echo "LEAN4EXPORT_LEAN=${ACTUAL_LEAN:-unknown}"
  echo "HINT=build leanprover/comparator and leanprover/lean4export with lean-toolchain v$EXPECTED_LEAN and point COMPARATOR_TOOLCHAIN_BIN at them"
  exit 5
fi

SYSTEMD_ENV=(-E "PATH=$PATH")
if [[ -n "${COMPARATOR_LANDRUN:-}" ]]; then
  SYSTEMD_ENV+=(-E "COMPARATOR_LANDRUN=$COMPARATOR_LANDRUN")
fi
if [[ -n "${COMPARATOR_LEAN4EXPORT:-}" ]]; then
  SYSTEMD_ENV+=(-E "COMPARATOR_LEAN4EXPORT=$COMPARATOR_LEAN4EXPORT")
fi
if [[ -n "${COMPARATOR_NANODA:-}" ]]; then
  SYSTEMD_ENV+=(-E "COMPARATOR_NANODA=$COMPARATOR_NANODA")
fi

systemd-run   --property=RestrictAddressFamilies=~AF_UNIX   --user --pty   "${SYSTEMD_ENV[@]}"   --working-directory "$ROOT"   -- bash -lc "lake env '$COMPARATOR_BIN' Certification/semantic_comparator.json"

echo "SEMANTIC_COMPARATOR=PASS"
echo "SEMANTIC_CHALLENGE_BLOB=$EXPECTED_BLOB"
