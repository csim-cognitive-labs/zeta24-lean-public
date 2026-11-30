#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

rComparatorSource="${COMPARATOR_F03_SOURCE:-}"
if [[ -z "$rComparatorSource" ]]; then
  echo "F03 requires COMPARATOR_F03_SOURCE at comparator commit 2312244a" >&2
  exit 1
fi
rComparatorSource="$(realpath "$rComparatorSource")"
rComparatorBinary="${COMPARATOR_F03_BIN:-$rComparatorSource/.lake/build/bin/comparator}"

if [[ "$(git -C "$rComparatorSource" rev-parse HEAD)" != \
    "2312244ac716564a61cc0bf4e107d9abf1757a61" ]]; then
  echo "F03 Comparator source does not match the frozen commit" >&2
  exit 1
fi
if [[ ! -x "$rComparatorBinary" ]]; then
  echo "F03 exact Comparator binary is unavailable" >&2
  exit 1
fi

rLean4ExportSource="${LEAN4EXPORT_F03_SOURCE:-}"
if [[ -z "$rLean4ExportSource" ]]; then
  echo "F03 requires LEAN4EXPORT_F03_SOURCE at the Lean v4.33.0-rc2 tag" >&2
  exit 1
fi
rLean4ExportSource="$(realpath "$rLean4ExportSource")"
if [[ "$(git -C "$rLean4ExportSource" rev-parse HEAD)" != \
    "9fb131bb100eb32ccf6836f14e4f8328d13b6792" ]]; then
  echo "F03 lean4export source is not the frozen Lean v4.33.0-rc2 revision" >&2
  exit 1
fi
rLean4ExportBinary="$rLean4ExportSource/.lake/build/bin/lean4export"
if [[ ! -x "$rLean4ExportBinary" ]]; then
  echo "F03 compatible lean4export binary is unavailable" >&2
  exit 1
fi
export COMPARATOR_LEAN4EXPORT="$rLean4ExportBinary"

if [[ ! -x /usr/local/bin/nanoda_bin ]]; then
  echo "F03 external nanoda kernel is unavailable" >&2
  exit 1
fi

sha256sum -c Certification/F03_FROZEN_SHA256

lake build RHV2Fresh.Zeta.MirrorSystem Certification.Solution

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.33.0-rc2" ]]; then
  echo "F03 Lean toolchain does not match the frozen version" >&2
  exit 1
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F03 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi
if [[ -L .lake/packages ]]; then
  echo "F03 package directory must not link to another project" >&2
  exit 1
fi

fn_source_dependencies="$(
  lake env lean --src-deps -R . RHV2Fresh/Zeta/MirrorSystem.lean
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
    "$PWD"/RHV2Fresh/Zeta/MirrorSystem.lean)
      ;;
    *)
      echo "F03 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fn_source_dependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    Mathlib.* | RHV2Fresh.Prelude | RHV2Fresh.Zeta.ZeroDomain | \
      RHV2Fresh.Zeta.ReflectionAnalytic)
      ;;
    *)
      echo "F03 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    RHV2Fresh/Zeta/MirrorSystem.lean
)

if rg -n '\b(sorry|admit)\b' RHV2Fresh/Zeta/MirrorSystem.lean \
    Certification/ChallengeDeps.lean Certification/Solution.lean \
    Certification/PrintAxioms.lean; then
  echo "F03 production or solution contains a proof hole" >&2
  exit 1
fi
if [[ "$(rg -o '\bsorry\b' Certification/Challenge.lean | wc -l)" -ne 7 ]]; then
  echo "F03 Challenge must contain exactly seven theorem placeholders" >&2
  exit 1
fi
if rg -n '\badmit\b' Certification/Challenge.lean; then
  echo "F03 Challenge contains an unexpected admit" >&2
  exit 1
fi

if rg -n '^[[:space:]]*(axiom|constant)[[:space:]]' \
    RHV2Fresh/Zeta/MirrorSystem.lean Certification; then
  echo "F03 contains a new axiom-like declaration" >&2
  exit 1
fi
if rg -ni '(Zeta23|formal-math|RhGapCriterion|RiemannHypothesisProof)' \
    RHV2Fresh/Zeta/MirrorSystem.lean Certification; then
  echo "F03 references a forbidden Lean source" >&2
  exit 1
fi

fn_axiom_output="$(lake env lean AuditF03.lean 2>&1)"
printf '%s\n' "$fn_axiom_output"
fn_solution_axiom_output="$(lake env lean Certification/PrintAxioms.lean 2>&1)"
printf '%s\n' "$fn_solution_axiom_output"

for fn_output in "$fn_axiom_output" "$fn_solution_axiom_output"; do
  while IFS= read -r rObservedAxiom; do
    case "$rObservedAxiom" in
      propext | Classical.choice | Quot.sound)
        ;;
      *)
        echo "F03 unauthorized axiom: $rObservedAxiom" >&2
        exit 1
        ;;
    esac
  done < <(
    printf '%s\n' "$fn_output" |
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
done

lake env "$rComparatorBinary" Certification/comparator.json

echo "F03 audit and Comparator external-kernel replay passed"
