#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

rProductionSource="RHV2Fresh/Tower/Inversion.lean"
rAuditSource="AuditF10.lean"

echo "LEAN_TOOLCHAIN=$(cat lean-toolchain)"
echo "LEAN_VERSION=$(lake env lean --version | head -n 1)"
echo "MATHLIB_HEAD=$(git -C .lake/packages/mathlib rev-parse HEAD)"
echo "GIT_HEAD=$(git rev-parse HEAD)"

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F10 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F10 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F10 package directory must not link to another project" >&2
  exit 1
fi

lake env lean "$rProductionSource"
lake build RHV2Fresh.Tower.Inversion

fnSourceDependencies="$(lake env lean --src-deps -R . "$rProductionSource")"
printf '%s\n' "$fnSourceDependencies"
rLeanPrefix="$(realpath "$(lake env lean --print-prefix)")"
rMathlibRoot="$(realpath .lake/packages/mathlib)"

while IFS= read -r rSourceDependency; do
  rResolvedDependency="$(realpath -m "$rSourceDependency")"
  case "$rResolvedDependency" in
    "$rLeanPrefix"/src/lean/* | \
    "$rMathlibRoot"/Mathlib/* | \
    "$PWD"/RHV2Fresh/Prelude.lean | \
    "$PWD"/RHV2Fresh/Zeta/ZeroDomain.lean | \
    "$PWD"/RHV2Fresh/Tower/Core.lean | \
    "$PWD"/RHV2Fresh/Tower/RaysContacts.lean | \
    "$PWD"/RHV2Fresh/Tower/Geometry.lean | \
    "$PWD"/RHV2Fresh/Tower/Inversion.lean)
      ;;
    *)
      echo "F10 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fnSourceDependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    RHV2Fresh.Tower.Geometry)
      ;;
    *)
      echo "F10 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    "$rProductionSource"
)

if rg -n '\b(sorry|admit)\b' "$rProductionSource" "$rAuditSource"; then
  echo "F10 contains a proof hole" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni '(RhGapCriterion|RiemannHypothesisProof|Zeta23|formal-math)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 references a forbidden historical source" >&2
  exit 1
fi
if rg -ni '(RHV2Fresh\.(Prime\.(CellCounting|VonMangoldt|Localization|History)|Correspondence|Dynamics|Composition|Off|Final))' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 imports or references an F11+ module" >&2
  exit 1
fi
if rg -ni '(Nat\.Prime|primeCounting|Chebyshev|VonMangoldt|PMarkedCell|\bpivot\b|\bC3\b|prime gap)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 references a forbidden prime dependency" >&2
  exit 1
fi
if rg -ni '(kappa|selectedAddress|globalSpan|TerminalEvent)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 references a forbidden selector" >&2
  exit 1
fi
if rg -n '(Classical\.choose|Nat\.sInf|Int\.floor|Nat\.floor)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 uses a forbidden occurrence-selection operator" >&2
  exit 1
fi
if rg -n '(^|[^[:alnum:]_])k[[:space:]]*=[[:space:]]*0([^[:alnum:]_]|$)|(^|[^[:alnum:]_])m[[:space:]]*=[[:space:]]*1([^[:alnum:]_]|$)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 forces a winding or span" >&2
  exit 1
fi
if rg -ni '(beta_eq_half|isCentral|critical line|OFF contradiction|\bRH\b)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 references forbidden centrality or terminal material" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(noncomputable[[:space:]]+)?def[[:space:]]+(rTowerPhase|rTowerDensity|rTowerLogIncidence|rTowerIncidence|rTowerLeftContact|rTowerRightContact|rTowerElementaryCell|tTowerElementaryInitialState|tTowerElementaryTerminalState|tCompositeTowerCell|TCompositeTowerCell\.left|TCompositeTowerCell\.right|TCompositeTowerCell\.logDiameter|TCompositeTowerCell\.normalizedLogDiameter)\b' \
    "$rProductionSource"; then
  echo "F10 redefines an F07/F08/F09 object" >&2
  exit 1
fi
if rg -nU 'def[[:space:]]+TCompositeTowerCell\.recoveredHeight[^:]*:[^:]*:=[[:space:]]*\n?[[:space:]]*rZeroHeight[[:space:]]+[^\n]*sourceZero|def[[:space:]]+TCompositeTowerCell\.recoveredRadialPosition[^:]*:[^:]*:=[[:space:]]*\n?[[:space:]]*rZeroRadialPosition[[:space:]]+[^\n]*sourceZero' \
    "$rProductionSource"; then
  echo "F10 recovery definition reads its answer directly from sourceZero" >&2
  exit 1
fi
if rg -ni '(open question|open obligation|missing bridge|new lock|T3|T1_REOPENED[[:space:]]*=[[:space:]]*true|T2_REOPENED[[:space:]]*=[[:space:]]*true)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F10 reopens a closed normative question" >&2
  exit 1
fi

fnAxiomOutput="$(lake env lean "$rAuditSource" 2>&1)"
printf '%s\n' "$fnAxiomOutput"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F10 unauthorized axiom: $rObservedAxiom" >&2
      exit 1
      ;;
  esac
done < <(
  printf '%s\n' "$fnAxiomOutput" |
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

echo "F10_INVERSION_COMPILE=PASS"
echo "F10_AUDIT_COMPILE=PASS"
echo "F10_IMPORT_ALLOWLIST=PASS"
echo "F10_SORRY_COUNT=0"
echo "F10_ADMIT_COUNT=0"
echo "F10_NEW_AXIOM_COUNT=0"
echo "F10_HISTORICAL_IMPORTS=0"
echo "F10_F11_PLUS_IMPORTS=0"
echo "F10_PRIME_DEPENDENCIES=0"
echo "F10_SELECTORS=0"
echo "F10_F07_F08_F09_REDEFINITIONS=0"
echo "F10 audit passed"
