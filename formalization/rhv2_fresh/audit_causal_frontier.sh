#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

strict="${1:-}"
case "$strict" in
  ""|--strict) ;;
  *)
    echo "usage: $0 [--strict]" >&2
    exit 64
    ;;
esac

# 2026-09-09 — REALIGNMENT ON THE FROZEN LAW.
#
# C02 and C05 used to demand `directCanonicalStateProducer : TCanonicalStateProducer`
# and `directCanonicalT1 : directCanonicalStateProducer.PT1`.  The second is
# literally the RETIRED reading "the terminal cell contains exactly ONE prime"
# (`PCanonicalTerminalPrimeCountOne`), which CLAUDE.md section 6.4 and the three
# V3 masters forbid from ever returning.  A certification gate must never
# REQUIRE a retired law: the code is downstream of the masters.
#
# Both nodes are therefore retargeted onto the frozen route: the canonical
# Tower operator of `Master/ZetaCanonicalTowerOutput.lean`, and the CENTRALITY
# law of `Master/LocalLawAndCentrality.lean` (`PCanonicalCentralityT1`), which
# is the law the masters actually fix — several found numbers in the algebraic
# interval, the canonical prime being the central one.
#
# C09, C10 and C11 are retargeted onto the faithful triple/journey surfaces
# produced on 2026-09-09.  C12 is UNCHANGED and remains the hard gate: a public
# `theorem RiemannHypothesis_proved : RiemannHypothesis` with no argument.
#
# Nothing here was loosened: every node still demands a term, and the strict
# mode still refuses to continue past the first missing one.

MATERIALIZATION="RHV2Fresh/Master/SixBlockMaterialization.lean"
SEMANTIC_VOCAB="RHV2Fresh/Master/SemanticVocabulary.lean"

if [[ ! -f "$MATERIALIZATION" || ! -f "$SEMANTIC_VOCAB" ]]; then
  echo "CAUSAL_FRONTIER_AUDIT=FAIL_MISSING_SURFACE" >&2
  exit 2
fi

materialization_code="$(
  perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm' "$MATERIALIZATION"
)"
semantic_vocab_code="$(
  perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm' "$SEMANTIC_VOCAB"
)"

# NOTE (2026-09-09): these helpers must NOT be written as
# `printf ... | grep -Eq`.  Under `set -o pipefail`, `grep -q` exits as soon as
# it matches, `printf` then dies of SIGPIPE, and the pipeline reports failure
# for a check that actually SUCCEEDED — silently turning a satisfied node into
# a missing producer.  The herestring form has no pipe and no such failure mode.
has_materialization() {
  grep -Eq "$1" <<< "$materialization_code"
}

fresh_code="$(
  find RHV2Fresh -type f -name '*.lean' -print0 |
    xargs -0 -r cat |
    perl -0777 -pe 's{/-.*?-/}{}gs; s/--.*$//gm'
)"

has_fresh_code() {
  grep -Eq "$1" <<< "$fresh_code"
}

# --------------------------------------------------------------------------
# SAME-OPERATOR discipline (2026-09-09).
#
# The frozen order is: zero -> its own Tower -> kappa, m -> contacts -> cell ->
# centrality and the counting at the two edges -> the counting rigidity -> the
# two rigidities of the transport -> triple -> OFF -> contradiction.
#
# Every node from the operator onwards must therefore speak of ONE AND THE SAME
# canonical Tower operator.  A control witness that merely shows some concrete
# operator carries centrality must never make a terminal causal node pass, and
# two different operators must never be spliced into one chain.
#
# The master Lean fixes the terminal transcription name
# `directCanonicalTowerOperator`.  Do NOT guess it by taking the first value of
# type `TZetaCanonicalTowerOperator` found anywhere in Fresh: candidate,
# audit and control modules deliberately contain legal inhabitants of that type
# which are NOT the master's operator (for example `arbitraryTowerOperator`
# and `canonicalWideOperator`).  A causal audit must therefore require the
# named terminal producer itself.
MASTER_OPERATOR_NAME='directCanonicalTowerOperator'

if grep -Eq "^(noncomputable[[:space:]]+)?def[[:space:]]+${MASTER_OPERATOR_NAME}[[:space:]]*:[[:space:]]*TZetaCanonicalTowerOperator[[:space:]]*:=" <<< "$fresh_code"; then
  master_operator="$MASTER_OPERATOR_NAME"
else
  master_operator=""
fi

echo "MASTER_OPERATOR=${master_operator:-NONE}"
echo "MASTER_OPERATOR_REQUIRED_NAME=${MASTER_OPERATOR_NAME}"

# A node stated on the master operator, by name.  Absent master operator, every
# such node is missing by construction: nothing can be stated on it.
on_master_operator() {
  [[ -n "$master_operator" ]] || return 1
  grep -Eq "$1[[:space:]]+${master_operator}([[:space:]]|$)" <<< "$fresh_code"
}

has_semantic() {
  grep -Eq "$1" <<< "$semantic_vocab_code"
}

labels=(
  "C01_ZERO_TO_TOWER"
  "C02_TOWER_TO_CANONICAL_STATE"
  "C03_STATE_TO_CONTACTS_AND_CELL"
  "C05_CELL_TO_T1_C3"
  "C06_ZERO_CHANNEL_TO_CANONICAL_HISTORY"
  "C07_LOCAL_LAW_ON_MASTER_OPERATOR"
  "C08_NULLITY_RIGIDITY_ON_MASTER_OPERATOR"
  "C09_TRIPLE_SINGLE_MIDDLE_RECOLLAGE"
  "C10_TWO_STRICTLY_POSITIVE_ZERO_GAPS"
  "C11_OFF_SAME_E_CONTRADICTION"
  "C12_RIEMANN_HYPOTHESIS"
)

checks=(
  "has_semantic '^abbrev[[:space:]]+TCanonicalMemberStateProducer[[:space:]]*:=' && has_materialization '^noncomputable[[:space:]]+def[[:space:]]+directFirstEntryAddress'"
  "[[ -n \"$master_operator\" ]]"
  "has_materialization '^theorem[[:space:]]+contactMinus_eq[[:space:]]*:' && has_materialization '^theorem[[:space:]]+contactPlus_eq[[:space:]]*:' && has_materialization '^theorem[[:space:]]+terminalCell_recovers_member[[:space:]]*:'"
  "on_master_operator 'PCanonicalCentralityT1'"
  "has_materialization '^theorem[[:space:]]+direct_M9_midpointIdentity[[:space:]]*:[[:space:]]*PM9aMidpointIdentity[[:space:]]*:='"
  "on_master_operator 'PCentralLocalLawPassageIsPlace'"
  "on_master_operator 'PCentralPassageNullityConservation'"
  "has_fresh_code '^theorem[[:space:]]+thm_tripleAdjacent_of_centralLocalLaw[[:space:]]*$'"
  "has_fresh_code '^theorem[[:space:]]+thm_tripleTwoHeightGaps_positive_withoutPositivityInput[[:space:]]*$'"
  "has_fresh_code '^theorem[[:space:]]+thm_offSameEJourney_contradiction_withoutPositivityInput[[:space:]]*$'"
  "has_materialization '^theorem[[:space:]]+RiemannHypothesis_proved[[:space:]]*:[[:space:]]*RiemannHypothesis[[:space:]]*:='"
)

frontier=""
blocked=0

echo "CAUSAL_ORDER=C01_TO_C12"
for i in "${!labels[@]}"; do
  label="${labels[$i]}"
  if [[ "$blocked" -eq 1 ]]; then
    echo "$label=BLOCKED_BY_PREDECESSOR"
    continue
  fi
  if eval "${checks[$i]}"; then
    echo "$label=PASS"
  else
    frontier="$label"
    blocked=1
    echo "$label=FIRST_MISSING_PRODUCER"
  fi
done

if [[ -z "$frontier" ]]; then
  echo "CAUSAL_FRONTIER=COMPLETE"
  exit 0
fi

echo "CAUSAL_FRONTIER=$frontier"
echo "DOWNSTREAM_PROGRESS_COUNTS=false"
if [[ "$strict" == "--strict" ]]; then
  exit 2
fi
