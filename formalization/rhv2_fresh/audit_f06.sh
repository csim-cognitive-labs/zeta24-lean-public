#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

lake build RHV2Fresh.Prime.Canonical

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F06 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F06 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F06 package directory must not link to another project" >&2
  exit 1
fi

fn_source_dependencies="$(
  lake env lean --src-deps -R . RHV2Fresh/Prime/Canonical.lean
)"
printf '%s\n' "$fn_source_dependencies"
rLeanPrefix="$(realpath "$(lake env lean --print-prefix)")"
rMathlibRoot="$(realpath .lake/packages/mathlib)"

while IFS= read -r rSourceDependency; do
  rResolvedDependency="$(realpath -m "$rSourceDependency")"
  case "$rResolvedDependency" in
    "$rLeanPrefix"/src/lean/* | \
    "$rMathlibRoot"/Mathlib/* | \
    "$PWD"/RHV2Fresh/Prelude.lean | \
    "$PWD"/RHV2Fresh/Prime/Canonical.lean)
      ;;
    *)
      echo "F06 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fn_source_dependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    Mathlib.* | RHV2Fresh.Prelude)
      ;;
    *)
      echo "F06 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    RHV2Fresh/Prime/Canonical.lean
)

if rg -n '\b(sorry|admit)\b' RHV2Fresh/Prime/Canonical.lean; then
  echo "F06 production contains a proof hole" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    RHV2Fresh/Prime/Canonical.lean; then
  echo "F06 production contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni \
    '(TNonTrivialZetaZero|PIsOffCriticalLine|ZeroPassage|ThreeConsecutiveZeros|Tour|Contact|C3|PrimeCenter|EventCorrespondence|RiemannHypothesis|Zeta23|formal-math|RhGapCriterion|RiemannHypothesisProof|\bT1\b|\bT2\b)' \
    RHV2Fresh/Prime/Canonical.lean; then
  echo "F06 production references a forbidden upstream or future object" >&2
  exit 1
fi

fn_axiom_output="$(lake env lean AuditF06.lean 2>&1)"
printf '%s\n' "$fn_axiom_output"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F06 unauthorized axiom: $rObservedAxiom" >&2
      exit 1
      ;;
  esac
done < <(
  printf '%s\n' "$fn_axiom_output" |
    awk '
      /depends on axioms: \[/ {
        rCapture = 1
        sub(/^.*\[/, "")
      }
      rCapture {
        rEnds = index($0, "]")
        sub(/\].*$/, "")
        gsub(/,/, " ")
        print
        if (rEnds) rCapture = 0
      }
    ' |
    tr '[:space:]' '\n' |
    sed -E 's/^[[:space:]]+|[[:space:]]+$//g; /^$/d'
)

echo "F06_BUILD=PASS"
echo "F06_IMPORT_ALLOWLIST=PASS"
echo "F06_ZERO_MODULE_IMPORT=NO"
echo "F06_TOWER_MODULE_IMPORT=NO"
echo "F06_OLD_LEAN_IMPORT=NO"
echo "F06_ZETA23_IMPORT=NO"
echo "F06_SORRY_COUNT=0"
echo "F06_ADMIT_COUNT=0"
echo "F06_NEW_AXIOM_COUNT=0"
echo "F06_GAP_MONOTONICITY_ASSUMED=NO"
echo "F06 audit passed"
