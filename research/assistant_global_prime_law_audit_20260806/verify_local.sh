#!/usr/bin/env bash
set -euo pipefail

MODE="${1:-lean}"
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
LEAN_ROOT="$REPO_ROOT/formalization/rh_gap_criterion"
RESEARCH_ROOT="$REPO_ROOT/research/assistant_global_prime_law_audit_20260806"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: lake is not available in PATH." >&2
  exit 2
fi

if [[ "$(tr -d '\r\n' < "$LEAN_ROOT/lean-toolchain")" != "leanprover/lean4:v4.31.0" ]]; then
  echo "ERROR: unexpected Lean toolchain." >&2
  exit 3
fi

FILES=(
  RhGapCriterion/Round26B4GlobalPrimeLawConstructiveAudit.lean
  RhGapCriterion/Round26B4GlobalPrimeLawLaguerreReduction.lean
  RhGapCriterion/Round26B4GlobalPrimeLawRecursiveLaguerre.lean
  RhGapCriterion/Round26B4GlobalPrimeLawVonMangoldt.lean
  RhGapCriterion/Round26B4GlobalPrimeLawPositiveMeasureObstruction.lean
  RhGapCriterion/Round26B4GlobalPrimeLawLowDegree.lean
  RhGapCriterion/Round26B4GlobalPrimeLawTrend.lean
  RhGapCriterion/LiZeroSideAmplification.lean
  RhGapCriterion/Round26B4GlobalPrimeLawPointwiseStaircase.lean
)

for file in "${FILES[@]}"; do
  if grep -nE '\b(sorry|admit)\b|^axiom[[:space:]]' "$LEAN_ROOT/$file"; then
    echo "ERROR: forbidden placeholder or new axiom in $file" >&2
    exit 4
  fi
done

cd "$LEAN_ROOT"
for file in "${FILES[@]}"; do
  echo "==> lake env lean $file"
  lake env lean "$file"
done

case "$MODE" in
  lean)
    ;;
  quick)
    cd "$RESEARCH_ROOT"
    python3 structural_negative_controls.py
    ;;
  full)
    cd "$RESEARCH_ROOT"
    python3 finite_global_law_scan.py --output finite_global_law_scan_local.json
    python3 structural_negative_controls.py
    python3 high_index_li_scan.py
    ;;
  *)
    echo "Usage: $0 [lean|quick|full]" >&2
    exit 5
    ;;
esac

echo "LOCAL_VERIFICATION_MODE=$MODE"
echo "LOCAL_VERIFICATION_STATUS=PASS"
