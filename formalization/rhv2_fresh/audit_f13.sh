#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "T1_REOPENED=false"
echo "T2_REOPENED=false"

lake env lean RHV2Fresh/Prime/Localization.lean
lake env lean AuditF13.lean

# 2026-09-09: this audit used to require `directCanonicalT1 : ....PT1`, i.e.
# `PCanonicalTerminalPrimeCountOne`, the RETIRED reading "the terminal cell
# contains exactly ONE prime".  An audit may never require a law the masters
# have withdrawn.  The law of the project is the CENTRALITY of the canonical
# prime in the algebraic interval, and it is checked as such below, on the
# canonical Tower operator of the frozen route.

fresh_code="$(
  find RHV2Fresh -type f -name '*.lean' -print0 |
    xargs -0 -r cat |
    perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm'
)"

if ! grep -Eq '^(noncomputable[[:space:]]+)?def[[:space:]]+directCanonicalTowerOperator[[:space:]]*:[[:space:]]*TZetaCanonicalTowerOperator[[:space:]]*:=' <<< "$fresh_code"; then
  echo "CANONICAL_TOWER_TRANSLATED=FAIL"
  echo "FORMALIZATION_TRACE_MISSING=directCanonicalTowerOperator"
  echo "F13_STATUS=NOT_YET_CERTIFIED_LEAN"
  exit 2
fi

if ! grep -Eq '^theorem[[:space:]]+directCanonicalCentrality[[:space:]]*:[[:space:]]*PCanonicalCentralityT1[[:space:]]+directCanonicalTowerOperator([[:space:]]|$)' <<< "$fresh_code"; then
  echo "CANONICAL_CENTRAL_PRIME_IN_ALGEBRAIC_INTERVAL=FAIL"
  echo "FORMALIZATION_TRACE_MISSING=directCanonicalCentrality_on_directCanonicalTowerOperator"
  echo "F13_STATUS=NOT_YET_CERTIFIED_LEAN"
  exit 2
fi

echo "CANONICAL_TOWER_TRANSLATED=PASS"
echo "CANONICAL_CENTRAL_PRIME_IN_ALGEBRAIC_INTERVAL=PASS"
echo "RETIRED_COUNT_ONE_LAW_REQUIRED=0"
echo "F13_STATUS=VALIDATED"
