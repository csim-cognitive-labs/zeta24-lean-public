#!/usr/bin/env bash
set -euo pipefail

ROOT="$(git rev-parse --show-toplevel)"
cd "$ROOT"
OUT="research/tour10df_true_zero_grammar_holonomy_audit_20260815"
mkdir -p "$OUT"

PATTERN='IntrinsicZeroTransport|RealizesTowerTransport|twistedTowerCharacter|towerCharacter|[Hh]olonomy|chi_?3|sigma|prime.?power|argument.?lift|integer.?lift|zetaZeroMultiplicity|logDeriv|explicit.?formula|sourcePrime|cross|tau11|tau55|partialIsometry'

{
  echo "HEAD=$(git rev-parse HEAD)"
  echo "DATE=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo
  git branch -a
} > "$OUT/AUDIT_CONTEXT.txt"

git log --all --oneline --decorate -- \
  formalization/rh_gap_criterion/RhGapCriterion research docs \
  > "$OUT/ALL_HISTORY_COMMITS.txt"

git log --all -G"$PATTERN" --format='%H%x09%ad%x09%s' --date=iso -- \
  formalization/rh_gap_criterion/RhGapCriterion research docs \
  > "$OUT/PATTERN_COMMITS.tsv"

: > "$OUT/ALL_HISTORY_MATCHES.tsv"
while read -r commit; do
  git grep -n -I -E "$PATTERN" "$commit" -- \
    formalization/rh_gap_criterion/RhGapCriterion research docs 2>/dev/null \
    | sed "s#^#${commit}\t#" >> "$OUT/ALL_HISTORY_MATCHES.tsv" || true
done < <(git rev-list --all)

sort -u "$OUT/ALL_HISTORY_MATCHES.tsv" -o "$OUT/ALL_HISTORY_MATCHES.tsv"

echo "Wrote:"
echo "  $OUT/AUDIT_CONTEXT.txt"
echo "  $OUT/ALL_HISTORY_COMMITS.txt"
echo "  $OUT/PATTERN_COMMITS.tsv"
echo "  $OUT/ALL_HISTORY_MATCHES.tsv"
