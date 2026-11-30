#!/usr/bin/env bash
# RHV2 candidate-isolation audit.
#
# RHV2 V3 Lean master: candidate/audit modules govern nothing
# unless proved extensionally equal to the canonical zeta/Tower output.  This
# script checks the machine-verifiable half of that rule: no candidate module
# may appear in the transitive import closure of the active terminal module.
#
# 2026-09-09: `Master.CanonicalEntryEvent` was SPLIT.  The module now holds
# only the general zero-only entry operator, which commit d444f2f7 deliberately
# materialized INTO the final route, so listing it as a candidate window kept
# this guard permanently red and therefore blind.  Its candidate half, the
# negative audit of the multiplicative origin against the RETIRED reading
# `PCanonicalTerminalPrimeCountOne`, was relocated unchanged to
# `Master.CanonicalEntryOriginRefutation`, which takes its place in the list
# below.  The rule enforced is unchanged: no candidate/audit window, and no
# statement of the retired law, may be reachable from the certification surface.
#
# The list also covers the retired certificate architecture
# (DirectTranscription / CertificateAudit / T2StrengthAudit), whose
# TRHV2MasterCore stores T1 and M9 as fields.  Keeping it out of the closure is
# what makes T1_AS_PREMISE = 0 and T2_AS_PREMISE = 0 machine-checked rather than
# asserted.
set -euo pipefail
cd "$(dirname "$0")"

# The terminal audit starts from the unique certification/materialization
# surface.  SemanticProofChain is imported transitively by that surface; using
# SixBlockMaterialization here prevents a candidate from entering through a
# materialization-only import without being seen.  CanonicalSuccessionT2 remains
# auxiliary and must not become the certification root.
ROUTE="${RHV2_TERMINAL_MODULE:-Master.SixBlockMaterialization}"

python3 - "$ROUTE" <<'PY'
import sys, os, re

ROOT = 'RHV2Fresh'
CANDIDATES = [
    'Master.CanonicalOccurrenceCandidateA',
    'Master.CanonicalEntryOriginCandidate',
    'Master.ReferenceAnchoredWindow',
    'Master.T1T2QuantitativeObstruction',
    'Master.CanonicalEntryOriginRefutation',
    'Master.CanonicalOperatorArbitrarinessAudit',
    'Master.CanonicalSuccessionT2',
    'Master.DirectTranscription',
    'Master.CertificateAudit',
    'Master.T2StrengthAudit',
]

def imports(module):
    path = os.path.join(ROOT, module.replace('.', '/') + '.lean')
    if not os.path.exists(path):
        return []
    return re.findall(r'^import RHV2Fresh\.(\S+)', open(path).read(), re.M)

target = sys.argv[1]
seen, stack = set(), [target]
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    stack.extend(imports(m))

print(f"RHV2_TERMINAL_MODULE={target}")
print(f"RHV2_TERMINAL_IMPORT_CLOSURE={len(seen)}")
offenders = [c for c in CANDIDATES if c in seen]
for c in CANDIDATES:
    print(("IN_FINAL_ROUTE " if c in seen else "NOT_IN_FINAL_ROUTE ") + c)
print(f"CANDIDATE_WINDOW_IN_FINAL_ROUTE={len(offenders)}")
sys.exit(2 if offenders else 0)
PY
