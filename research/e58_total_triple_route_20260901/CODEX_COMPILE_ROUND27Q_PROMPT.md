# CODEX — COMPILE ROUND27Q CONTACT-COUNT BRIDGE

Work only on `main` of `csim-cognitive-labs/neuro-symbolic-consensus`.

Authoritative new files:

- `formalization/rh_gap_criterion/RhGapCriterion/Round27QContactAlgebraicThreePrimeInterval.lean`
- `formalization/rh_gap_criterion/RhGapCriterion/Round27QMasterIntegration.lean`

The semantic direction is fixed and MUST NOT be reversed:

```text
true zero
-> exactly two true contacts
-> algebraic interval [contact-left, contact-right]
-> exact local arithmetic prime count = 3 for an admissible cell
-> start rank = prime count at the LEFT contact
-> three canonical primes p(n), p(n+1), p(n+2)
-> pivot p(n+1)
-> two gaps gnat(n), gnat(n+1)
-> two indexed transition occurrences
-> von-Mangoldt count/position/gap/occurrence/grammar locks
```

There is NO externally supplied `primeIndex` or `eventStart`; do not add one.
There is NO nearest-prime selector, no rank matching, no branch search and no stage search.
Von Mangoldt certifies the objects reconstructed from the contact interval; it does not choose them.

Compile:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/Round27QContactAlgebraicThreePrimeInterval.lean
lake env lean RhGapCriterion/Round27QMasterIntegration.lean
lake env lean RhGapCriterion/MasterLeanE58TotalTripleRoute.lean
lake build
```

Repair only namespace qualification, existing theorem names, coercions, floor/count bookkeeping, syntax and imports.

Important strengthening during compilation: if the existing `piReal` / `Nat.count` / `Nat.nth` lemmas suffice, prove explicitly that `arithmetic_count_three` together with `startRank = floor(piReal left)` identifies the three interval primes as exactly `p(startRank)`, `p(startRank+1)`, `p(startRank+2)` and excludes `p(startRank+3)` from the interval; do NOT encode those containments as new fields or assumptions merely to make the file compile.

Forbidden:

- `sorry`
- `admit`
- new axiom
- RH or beta=1/2 premise
- externally supplied prime rank
- arbitrary `eventStart`
- contact equality under OFF
- same-prime-edge assumption under OFF
- experimental branch/stage selection as proof

Return:

```text
HEAD=
ROUND27Q_COMPILES=
Q_MASTER_INTEGRATION_COMPILES=
START_RANK_DERIVED_FROM_LEFT_COUNT=true/false
EXACT_THREE_PRIME_ENUMERATION_PROVED=true/false
PIVOT_DERIVED=true/false
TWO_GAPS_DERIVED=true/false
VON_MANGOLDT_LOCKS_COMPILE=true/false
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
FULL_BUILD_GREEN=
```
