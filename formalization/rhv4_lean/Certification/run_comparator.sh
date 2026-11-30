#!/usr/bin/env bash
# RHV4 configuration of the official Comparator used by RHV3.
# Same sandbox, exporter version check, Lean replay and nanoda mechanism.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
sha256sum --check Certification/FROZEN_INPUTS.sha256
lake env lean Certification/SinglePremiseAudit.lean
COMPARATOR_TOOLCHAIN_BIN="${COMPARATOR_TOOLCHAIN_BIN:-$HOME/.local/rhv2-comparator/bin}"
export PATH="$COMPARATOR_TOOLCHAIN_BIN:$PATH"
COMPARATOR_BIN="${COMPARATOR_BIN:-comparator}"
EXPORT_BIN="${COMPARATOR_LEAN4EXPORT:-lean4export}"
EXPECTED_LEAN="$(sed 's|.*:v||' lean-toolchain | tr -d '[:space:]')"
ACTUAL_LEAN="$("$EXPORT_BIN" --version | python3 -c 'import json,sys; print(json.load(sys.stdin)["meta"]["lean"]["version"])')"
[[ "$EXPECTED_LEAN" == "$ACTUAL_LEAN" ]]
SYSTEMD_ENV=(-E "PATH=$PATH")
if [[ -z "${COMPARATOR_NANODA:-}" && -x /usr/local/bin/nanoda_bin ]]; then
  COMPARATOR_NANODA=/usr/local/bin/nanoda_bin
fi
for var in COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA; do
  [[ -z "${!var:-}" ]] || SYSTEMD_ENV+=(-E "$var=${!var}")
done
systemd-run --property=RestrictAddressFamilies=~AF_UNIX --user --pty \
  "${SYSTEMD_ENV[@]}" --working-directory "$ROOT" \
  -- bash -lc "lake env '$COMPARATOR_BIN' Certification/comparator.json" 2>&1 | cat
echo "RHV4_COMPARATOR=PASS"
echo "LEAN_FINAL_RH_CERTIFIED=false"
