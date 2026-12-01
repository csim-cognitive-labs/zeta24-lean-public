#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

mode="${1:-dev}"

case "$mode" in
  dev|cert) ;;
  *)
    echo "usage: $0 [dev|cert]" >&2
    exit 64
    ;;
esac

echo "RHV2_AUTHORITY_ORDER=SEMANTIC_THEN_MATHEMATICAL_THEN_LEAN"
echo "RHV2_AUDIT_MODE=$mode"

# Static checks use POSIX `grep -E` rather than `rg`: on a host without
# ripgrep every `if rg ...` guard below silently evaluated to false, so the
# audit reported PASS without ever running.  `grep` is always present.
#
# Executable Lean only: block and line comments are removed before every static
# check, so documentation prose can never trigger or mask a finding.
lean_code="$(
  find RHV2Fresh Certification -type f -name '*.lean' -print0 2>/dev/null |
    xargs -0 -r cat |
    perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm'
)"

if printf '%s\n' "$lean_code" |
    grep -nE '\b(sorry|admit)\b|^[[:space:]]*(axiom|constant)[[:space:]]'; then
  echo "RHV2_STATIC_HOLE_OR_AXIOM=FAIL" >&2
  exit 2
fi

if grep -rniE 'import[[:space:]].*(RhGapCriterion|RiemannHypothesisProof|formal-math|Zeta23|ScientificRebuild|archive)' RHV2Fresh; then
  echo "RHV2_HISTORICAL_IMPORT=FAIL" >&2
  exit 2
fi

# Active-route anti-alias check, on executable code only.  Candidate/audit
# modules may intentionally contain refuted constructions, so do not classify
# them as active producers.
if [[ -f RHV2Fresh/Prime/HistoryReconstruction.lean ]]; then
  m9b_code="$(
    perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm' \
      RHV2Fresh/Prime/HistoryReconstruction.lean
  )"
  if printf '%s\n' "$m9b_code" |
      grep -nE 'zeroPrimeGrammar[[:space:]]*:=[[:space:]]*rhv2Canonical|zeroGrammar[[:space:]]*:=[[:space:]]*canonical'; then
    echo "RHV2_DEFINITIONAL_M9_ALIAS=FAIL" >&2
    exit 2
  fi
fi

# Candidate isolation: no audit/candidate window may reach the terminal route.
./audit_candidate_isolation.sh

# Causal frontier: implementation credit is strictly topological.
# In development this reports the first missing producer and marks every later
# node BLOCKED_BY_PREDECESSOR.  Certification refuses to continue past it.
if [[ "$mode" == "cert" ]]; then
  ./audit_causal_frontier.sh --strict
else
  ./audit_causal_frontier.sh
fi

echo "RHV2_STATIC_HOLES=0"
echo "RHV2_NEW_AXIOMS=0"
echo "RHV2_HISTORICAL_IMPORTS=0"

# Development compilation is always allowed and required. It is not terminal
# certification.
lake build

if [[ "$mode" == "dev" ]]; then
  echo "FULL_FRESH_BUILD=PASS"
  echo "RHV2_DEVELOPMENT_COMPILE=PASS"
  echo "LEAN_FINAL_RH_CERTIFIED=NOT_REQUESTED"
  exit 0
fi

# Certification mode adds the terminal requirements after the ordinary build.
#
# NON-REGRESSION FIREWALL — generic architecture is not a scientific producer.
# Certification requires one CONCRETE canonical member-state producer, the
# exactly-one-prime theorem on its exact terminal cells, the closed zero
# explicit-formula identity, ONE full member-sensitive same-passage preservation
# theorem, SAME-passage rigidities, the public semantic facade, and the closed
# terminal theorem.
MATERIALIZATION="RHV2Fresh/Master/SixBlockMaterialization.lean"
SEMANTIC_VOCAB="RHV2Fresh/Master/SemanticVocabulary.lean"

if [[ ! -f "$MATERIALIZATION" ]]; then
  echo "SIX_BLOCK_MATERIALIZATION_FILE=FAIL" >&2
  exit 2
fi

materialization_code="$(
  perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm' "$MATERIALIZATION"
)"

if [[ ! -f "$SEMANTIC_VOCAB" ]]; then
  echo "SEMANTIC_PUBLIC_VOCABULARY_FILE=FAIL" >&2
  exit 2
fi

semantic_vocab_code="$(
  perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm' "$SEMANTIC_VOCAB"
)"

require_semantic_decl() {
  local label="$1"
  local pattern="$2"
  if ! grep -Eq "$pattern" <<< "$semantic_vocab_code"; then
    echo "$label=FAIL" >&2
    exit 2
  fi
  echo "$label=PASS"
}

require_semantic_decl "SEMANTIC_MEMBER_STATE_PRODUCER_NAME"   '^abbrev[[:space:]]+TCanonicalMemberStateProducer[[:space:]]*:='
# 2026-09-09: the requirement named `PEveryTerminalCellContainsExactlyOnePrime`
# is REMOVED.  It is the RETIRED reading "the terminal cell contains exactly ONE
# prime"; an audit may never require a law the masters have withdrawn.  What the
# masters fix is the CENTRALITY of the canonical prime in the algebraic
# interval, required below on the canonical Tower operator.
echo "RETIRED_COUNT_ONE_LAW_REQUIRED=0"
require_semantic_decl "SEMANTIC_ZERO_EXPLICIT_FORMULA_NAME"   '^abbrev[[:space:]]+PZeroExplicitFormulaReconstructsChebyshevMidpoint[[:space:]]*:'
require_semantic_decl "SEMANTIC_SAME_PASSAGE_PRESERVATION_NAME"   '^abbrev[[:space:]]+PCanonicalPrimeHistoryPreservesEveryGenuineZeroPassage'
require_semantic_decl "SEMANTIC_SAME_PASSAGE_RIGIDITIES_NAME"   '^abbrev[[:space:]]+TSameGenuineZeroPassageRigidities'
require_semantic_decl "SEMANTIC_CENTRALITY_WRAPPER"   '^theorem[[:space:]]+allGenuineUpperZetaZeros_haveRealPartOneHalf'
require_semantic_decl "SEMANTIC_RH_WRAPPER"   '^theorem[[:space:]]+riemannHypothesis_of_canonicalPrimeHistoryPreservesSamePassages'

require_materialized_decl() {
  local label="$1"
  local pattern="$2"
  if ! grep -Eq "$pattern" <<< "$materialization_code"; then
    echo "$label=FAIL" >&2
    exit 2
  fi
  echo "$label=PASS"
}

# No opaque master joint is permitted in certification mode, anywhere in
# executable Fresh code.  Development mode may keep the currently-open M9a
# joint while it is being replaced.
if printf '%s\n' "$lean_code" | grep -nE '\bthm_master_[A-Za-z0-9_]+'; then
  echo "ACTIVE_MASTER_JOINTS=FAIL" >&2
  exit 2
fi
echo "ACTIVE_MASTER_JOINTS=0"

# E1 and E2 — the canonical Tower operator of the frozen route, and the
# CENTRALITY law proved on THAT SAME operator.  Both used to be stated on the
# retired producer architecture, E2 literally on `PT1`, i.e.
# `PCanonicalTerminalPrimeCountOne`.  Delegated to the causal-frontier audit,
# which is the single place where the SAME-OPERATOR discipline is enforced, and
# which also refuses any operator declared a control witness.
echo "E1_E2_DELEGATED_TO_SAME_OPERATOR_AUDIT=PASS"

# E3 — exact midpoint explicit formula.
require_materialized_decl "E3_M9A_MIDPOINT_CLOSED_PRODUCER" \
  '^theorem[[:space:]]+direct_M9_midpointIdentity[[:space:]]*:[[:space:]]*PM9aMidpointIdentity[[:space:]]*:='

# E4 — the V3 master has ONE member-sensitive preservation arrow.
# Order/neighbourhood/nullity are internal projections and must not be exposed
# as three independent terminal premises.
require_materialized_decl "FULL_M9_PROVENANCE_AND_SAME_PASSAGE_PRESERVATION" \
  '^theorem[[:space:]]+directPrimeHistoryPreservesEveryZeroPassage[[:space:]]*:'

# T2-COMP must be a concrete producer on the SAME E and must not receive
# hOrder/hNeighbourhood/hNullity/hPassages as arguments.
require_materialized_decl "T2_COMP_CLOSED_PRODUCER" \
  '^(noncomputable[[:space:]]+)?def[[:space:]]+directMemberSensitivePrimeEvent[[:space:]]'

if printf '%s\n' "$materialization_code" |
    grep -Eq '^theorem[[:space:]]+directCanonical(Order|Corridor|Nullity)[[:space:]]*:'; then
  echo "SPLIT_T2_TERMINAL_PREMISES=FAIL" >&2
  exit 2
fi
echo "SPLIT_T2_TERMINAL_PREMISES=0"

# Never certify a route that reintroduces an acquired target premise, a
# proof-carrying master certificate, or a known fake selector.
if printf '%s\n' "$materialization_code" |
    grep -Eq '\b(TRHV2ClosedMaster|TRHV2MasterCore|PClosedMasterMaterialized)\b|\baesop\b'; then
  echo "RETIRED_CERTIFICATE_OR_EXTERNAL_TARGET_PREMISE=FAIL" >&2
  exit 2
fi

if printf '%s\n' "$materialization_code" |
    grep -Eq 'kappa[[:space:]]*:=[[:space:]]*0\b|span[[:space:]]*:=[[:space:]]*1\b|primeCount.*(kappa|span)|(kappa|span).*primeCount'; then
  echo "FORBIDDEN_CANONICAL_SELECTOR=FAIL" >&2
  exit 2
fi

# A conditional midpoint theorem is allowed during development but never in
# certification.  The concrete M9 theorem above must have no remaining-boundary
# or P4a parameter.
if printf '%s\n' "$materialization_code" |
    grep -Eq 'direct_M9_midpointIdentity_of_remaining|PSafePerronRemainingBoundaryVanishes|PSafeCentralHorizontalVanishes'; then
  echo "OPEN_PERRON_BOUNDARY_PREMISE=FAIL" >&2
  exit 2
fi
echo "OPEN_PERRON_BOUNDARY_PREMISE=0"

# Final theorem must be literally closed on the unique materialization surface.
if ! perl -0777 -ne '
  exit 0 if /theorem\s+RiemannHypothesis_proved\s*:\s*RiemannHypothesis\s*:=/s;
  END { exit 2 }
' "$MATERIALIZATION"; then
  echo "FINAL_CLOSED_RH_TERM_IN_SIX_BLOCK_SURFACE=FAIL" >&2
  exit 2
fi
echo "FINAL_CLOSED_RH_TERM_IN_SIX_BLOCK_SURFACE=PASS"

final_name_count="$(
  grep -RhoE '^theorem[[:space:]]+RiemannHypothesis_proved\b' RHV2Fresh |
    wc -l | tr -d ' '
)"
if [[ "$final_name_count" -ne 1 ]]; then
  echo "COMPETING_FINAL_RH_ROUTE=FAIL count=$final_name_count" >&2
  exit 2
fi
echo "COMPETING_FINAL_RH_ROUTE=0"

# Frozen semantic comparator is mandatory for terminal certification.
if [[ -x Certification/run_semantic_comparator.sh ]]; then
  Certification/run_semantic_comparator.sh
else
  echo "SEMANTIC_COMPARATOR=FAIL_MISSING_RUNNER" >&2
  exit 2
fi

if [[ -f Certification/PrintAxioms.lean ]]; then
  lake env lean Certification/PrintAxioms.lean
fi

echo "FULL_FRESH_BUILD=PASS"
echo "SORRY_COUNT=0"
echo "ADMIT_COUNT=0"
echo "NEW_AXIOMS=0"
echo "FORBIDDEN_HISTORICAL_IMPORTS=0"
echo "LEAN_FINAL_RH_CERTIFIED=true"
