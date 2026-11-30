#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

rCoreSource="RHV2Fresh/Tower/Core.lean"
rAuditSource="AuditF07.lean"

echo "LEAN_TOOLCHAIN=$(cat lean-toolchain)"
echo "LEAN_VERSION=$(lake env lean --version | head -n 1)"
echo "MATHLIB_HEAD=$(git -C .lake/packages/mathlib rev-parse HEAD)"
echo "GIT_HEAD=$(git rev-parse HEAD)"

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F07 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F07 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F07 package directory must not link to another project" >&2
  exit 1
fi

lake env lean "$rCoreSource"
lake build RHV2Fresh.Tower.Core

fn_source_dependencies="$(lake env lean --src-deps -R . "$rCoreSource")"
printf '%s\n' "$fn_source_dependencies"
rLeanPrefix="$(realpath "$(lake env lean --print-prefix)")"
rMathlibRoot="$(realpath .lake/packages/mathlib)"

while IFS= read -r rSourceDependency; do
  rResolvedDependency="$(realpath -m "$rSourceDependency")"
  case "$rResolvedDependency" in
    "$rLeanPrefix"/src/lean/* | \
    "$rMathlibRoot"/Mathlib/* | \
    "$PWD"/RHV2Fresh/Prelude.lean | \
    "$PWD"/RHV2Fresh/Zeta/ZeroDomain.lean | \
    "$PWD"/RHV2Fresh/Tower/Core.lean)
      ;;
    *)
      echo "F07 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fn_source_dependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan | \
    RHV2Fresh.Zeta.ZeroDomain)
      ;;
    *)
      echo "F07 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    "$rCoreSource"
)

if rg -n '\b(sorry|admit)\b' "$rCoreSource" "$rAuditSource"; then
  echo "F07 contains a proof hole" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni '(RhGapCriterion|RiemannHypothesisProof|Zeta23|formal-math)' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 references a forbidden historical source" >&2
  exit 1
fi
if rg -ni '(RHV2Fresh\.(Tower\.(RaysContacts|Geometry|Inversion)|Prime\.(CellCounting|VonMangoldt|Localization|History)|Correspondence|Dynamics|Composition|Off|Final))' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 imports or references an F08+ module" >&2
  exit 1
fi
if rg -ni '(Nat\.Prime|primeCounting|Chebyshev|VonMangoldt|\bpivot\b|\bC3\b)' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 references forbidden arithmetic" >&2
  exit 1
fi
if rg -ni '^[[:space:]]*(noncomputable[[:space:]]+)?def[[:space:]]+(kappa|TerminalEvent|globalSpan|selectedAddress)\b' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 defines a forbidden selector" >&2
  exit 1
fi
if rg -n '(Classical\.choose|Nat\.sInf|Int\.floor|Nat\.floor)' \
    "$rCoreSource" "$rAuditSource"; then
  echo "F07 uses a forbidden occurrence-selection operator" >&2
  exit 1
fi

fn_axiom_output="$(lake env lean "$rAuditSource" 2>&1)"
printf '%s\n' "$fn_axiom_output"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F07 unauthorized axiom: $rObservedAxiom" >&2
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

echo "F07_CORE_COMPILE=PASS"
echo "F07_AUDIT_COMPILE=PASS"
echo "F07_IMPORT_ALLOWLIST=PASS"
echo "F07_SORRY_COUNT=0"
echo "F07_ADMIT_COUNT=0"
echo "F07_NEW_AXIOM_COUNT=0"
echo "F07_HISTORICAL_IMPORTS=0"
echo "F07_PRIME_DEPENDENCIES=0"
echo "F07_SELECTORS=0"
echo "F07 audit passed"
