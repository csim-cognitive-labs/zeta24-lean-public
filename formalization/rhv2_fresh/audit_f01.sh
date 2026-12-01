#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

lake build RHV2Fresh.Zeta.ZeroDomain

if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != \
    "51e6992efd06126df61a496bebf8f49482a4e129" ]]; then
  echo "F01 Mathlib checkout does not match the frozen commit" >&2
  exit 1
fi

if [[ -L .lake/packages ]]; then
  echo "F01 package directory must not link to another project" >&2
  exit 1
fi

fn_source_dependencies="$(
  lake env lean --src-deps -R . RHV2Fresh/Zeta/ZeroDomain.lean
)"
printf '%s\n' "$fn_source_dependencies"
rLeanPrefix="$(realpath "$(lake env lean --print-prefix)")"
rMathlibRoot="$(realpath .lake/packages/mathlib)"

while IFS= read -r rSourceDependency; do
  rResolvedDependency="$(realpath -m "$rSourceDependency")"
  case "$rResolvedDependency" in
    "$rLeanPrefix"/src/lean/* | \
    "$rMathlibRoot"/Mathlib/* | \
    "$PWD"/RHV2Fresh/Prelude.lean)
      ;;
    *)
      echo "F01 import allowlist violation: $rResolvedDependency" >&2
      exit 1
      ;;
  esac
done <<< "$fn_source_dependencies"

while IFS= read -r rImportedModule; do
  case "$rImportedModule" in
    Mathlib.* | RHV2Fresh.Prelude)
      ;;
    *)
      echo "F01 direct import allowlist violation: $rImportedModule" >&2
      exit 1
      ;;
  esac
done < <(
  sed -nE 's/^[[:space:]]*import[[:space:]]+([^[:space:]]+).*$/\1/p' \
    RHV2Fresh/Zeta/ZeroDomain.lean
)

if rg -n --glob '*.lean' '\b(sorry|admit)\b' RHV2Fresh; then
  echo "F01 production contains a proof hole" >&2
  exit 1
fi

if rg -n --glob '*.lean' \
    '^[[:space:]]*(axiom|constant)[[:space:]]' RHV2Fresh; then
  echo "F01 production contains a new axiom-like declaration" >&2
  exit 1
fi

fn_axiom_output="$(lake env lean AuditF01.lean 2>&1)"
printf '%s\n' "$fn_axiom_output"

while IFS= read -r rObservedAxiom; do
  case "$rObservedAxiom" in
    propext | Classical.choice | Quot.sound)
      ;;
    *)
      echo "F01 unauthorized axiom: $rObservedAxiom" >&2
      exit 1
      ;;
  esac
done < <(
  printf '%s\n' "$fn_axiom_output" |
    sed -nE 's/^.*depends on axioms: \[(.*)\]$/\1/p' |
    tr ',' '\n' |
    sed -E 's/^[[:space:]]+|[[:space:]]+$//g'
)

echo "F01 audit passed"
