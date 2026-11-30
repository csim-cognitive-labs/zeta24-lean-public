#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

lake build RHV2Fresh.Zero.ThreeZeros

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F05 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F05 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F05 package directory must not link to another project" >&2
  exit 1
fi

fn_source_dependencies="$(
  lake env lean --src-deps -R . RHV2Fresh/Zero/ThreeZeros.lean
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
    "$PWD"/RHV2Fresh/Zeta/ZeroDomain.lean | \
    "$PWD"/RHV2Fresh/Zeta/ReflectionAnalytic.lean | \
    "$PWD"/RHV2Fresh/Zeta/MirrorSystem.lean | \
    "$PWD"/RHV2Fresh/Zero/FiberOrder.lean | \
    "$PWD"/RHV2Fresh/Zero/ThreeZeros.lean)
      ;;
    *)
      echo "F05 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fn_source_dependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    RHV2Fresh.Zero.FiberOrder)
      ;;
    *)
      echo "F05 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    RHV2Fresh/Zero/ThreeZeros.lean
)

if rg -n '\b(sorry|admit)\b' RHV2Fresh/Zero/ThreeZeros.lean; then
  echo "F05 production contains a proof hole" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    RHV2Fresh/Zero/ThreeZeros.lean; then
  echo "F05 production contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni '(Zeta23|formal-math|RhGapCriterion|RiemannHypothesisProof)' \
    RHV2Fresh/Zero/ThreeZeros.lean; then
  echo "F05 production references a forbidden Lean source" >&2
  exit 1
fi
if rg -ni '\b(Tour|C3|prime|premier|VonMangoldt|T1|T2)\b' \
    RHV2Fresh/Zero/ThreeZeros.lean; then
  echo "F05 production references a future campaign object" >&2
  exit 1
fi

fn_axiom_output="$(lake env lean AuditF05.lean 2>&1)"
printf '%s\n' "$fn_axiom_output"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F05 unauthorized axiom: $rObservedAxiom" >&2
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

echo "F05_BUILD=PASS"
echo "F05_IMPORT_ALLOWLIST=PASS"
echo "F05_OLD_LEAN_IMPORT=0"
echo "F05_ZETA23_IMPORT=0"
echo "F05_SORRY_COUNT=0"
echo "F05_ADMIT_COUNT=0"
echo "F05_NEW_AXIOM_COUNT=0"
echo "F05 audit passed"
