#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

lake build RHV2Fresh.Prelude

fn_source_dependencies="$(lake env lean --src-deps -R . RHV2Fresh/Prelude.lean)"
printf '%s\n' "$fn_source_dependencies"

if printf '%s\n' "$fn_source_dependencies" | rg -i \
    '(^|/)(RhGapCriterion|RiemannHypothesisProof|Zeta23|formal-math)(/|\.|$)'; then
  echo "F00 import closure contains a forbidden dependency" >&2
  exit 1
fi

if rg -n --glob '*.lean' '\b(sorry|admit)\b' RHV2Fresh; then
  echo "F00 production contains a proof hole" >&2
  exit 1
fi

if rg -n --glob '*.lean' \
    '^[[:space:]]*(axiom|constant)[[:space:]]' RHV2Fresh; then
  echo "F00 production contains a new axiom-like declaration" >&2
  exit 1
fi

echo "F00 audit passed"
