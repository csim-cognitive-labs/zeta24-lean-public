#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

rProductionSource="RHV2Fresh/Prime/VonMangoldt.lean"
rAuditSource="AuditF12.lean"

echo "LEAN_TOOLCHAIN=$(cat lean-toolchain)"
echo "LEAN_VERSION=$(lake env lean --version | head -n 1)"
echo "MATHLIB_HEAD=$(git -C .lake/packages/mathlib rev-parse HEAD)"
echo "GIT_HEAD=$(git rev-parse HEAD)"

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F12 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F12 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F12 package directory must not link to another project" >&2
  exit 1
fi

lake env lean "$rProductionSource"
lake build RHV2Fresh.Prime.VonMangoldt
lake env lean "$rAuditSource"
lake build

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
    "$PWD"/RHV2Fresh/Prime/Canonical.lean | \
    "$PWD"/RHV2Fresh/Prime/CellCounting.lean | \
    "$PWD"/RHV2Fresh/Prime/VonMangoldt.lean)
      ;;
    *)
      echo "F12 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fnSourceDependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    RHV2Fresh.Prime.CellCounting | Mathlib.NumberTheory.Chebyshev)
      ;;
    *)
      echo "F12 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    "$rProductionSource"
)

if rg -n '\b(sorry|admit)\b' "$rProductionSource" "$rAuditSource"; then
  echo "F12 contains a proof hole" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni '(RhGapCriterion|RiemannHypothesisProof|Zeta23|formal-math)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 references a forbidden historical source" >&2
  exit 1
fi
if rg -ni '(RHV2Fresh\.(Prime\.(Localization|History)|Correspondence|Dynamics|Composition|Off|Final))' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 imports or references an F13+ module" >&2
  exit 1
fi
if rg -ni '(selectedCell|markedCell|canonicalCell|temporalPrimeCell|selectedAddress|\bkappa\b|\bpivot\b|\bC3\b|Classical\.choose|Nat\.sInf)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 references a forbidden selector" >&2
  exit 1
fi
if rg -nU '(selectedAddress|startAddress|span)[^\n]*(Nat\.floor)|Nat\.floor[^\n]*(selectedAddress|startAddress|span)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 uses Nat.floor in an address/span selector" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(noncomputable[[:space:]]+)?def[[:space:]]+(rTowerPhase|rTowerDensity|rTowerLogIncidence|rTowerIncidence|rTowerLeftContact|rTowerRightContact|rTowerElementaryCell|tTowerCompositeCell|tCompositeTowerCell|TCompositeTowerCell\.left|TCompositeTowerCell\.right|TCompositeTowerCell\.carrier|fnPrimeAtRank|fnPrimeSuccessor|fnPrimePredecessor|TCompositeTowerCell\.primesInCell|TCompositeTowerCell\.primeCount)\b' \
    "$rProductionSource"; then
  echo "F12 redefines an F01-F11 object" >&2
  exit 1
fi
if rg -n '^[[:space:]]*(noncomputable[[:space:]]+)?def[[:space:]]+(Chebyshev\.psi|ArithmeticFunction\.vonMangoldt)\b' \
    "$rProductionSource"; then
  echo "F12 redefines a Mathlib arithmetic function" >&2
  exit 1
fi
if rg -ni '(open question|open obligation|missing bridge|new lock|T1_REOPENED[[:space:]]*=[[:space:]]*true|T2_REOPENED[[:space:]]*=[[:space:]]*true|OFF_CONTRADICTION_REOPENED[[:space:]]*=[[:space:]]*true|RH_STATUS_REOPENED[[:space:]]*=[[:space:]]*true)' \
    "$rProductionSource" "$rAuditSource"; then
  echo "F12 reopens a closed normative question" >&2
  exit 1
fi

# The unconditioned positive-increment theorem must conclude IsPrimePow.
if ! sed -n '/theorem thm_positive_psiIncrement_gives_primePower/,/:= by/p' \
    "$rProductionSource" | rg -q 'IsPrimePow'; then
  echo "F12 positive psi theorem does not preserve prime-power support" >&2
  exit 1
fi
# Any positive-increment theorem concluding primality must carry the proper-power exclusion.
if ! sed -n '/theorem thm_positive_psi_plus_no_properPowers_gives_prime/,/:= by/p' \
    "$rProductionSource" | rg -q 'hNoProper.*properPrimePowersInCell|properPrimePowersInCell.*=.*∅'; then
  echo "F12 contains or permits an unconditioned psi-to-prime shortcut" >&2
  exit 1
fi

fnAxiomOutput="$(lake env lean "$rAuditSource" 2>&1)"
printf '%s\n' "$fnAxiomOutput"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F12 unauthorized axiom: $rObservedAxiom" >&2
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

echo "F12_VON_MANGOLDT_COMPILE=PASS"
echo "F12_AUDIT_COMPILE=PASS"
echo "FRESH_BUILD=PASS"
echo "F12_IMPORT_ALLOWLIST=PASS"
echo "F12_SORRY_COUNT=0"
echo "F12_ADMIT_COUNT=0"
echo "F12_NEW_AXIOM_COUNT=0"
echo "F12_HISTORICAL_IMPORTS=0"
echo "F12_F13_PLUS_IMPORTS=0"
echo "F12_SELECTORS=0"
echo "F12_F01_F11_REDEFINITIONS=0"
echo "F12_PSI_NOT_USED_AS_PRIME_COUNT=PASS"
echo "F12_J_MOBIUS_LAYER=DEFERRED_EXACTLY_NOT_FAKED"
echo "F12 audit passed"
