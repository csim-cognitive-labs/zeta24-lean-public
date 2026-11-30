# Codex VPS replay status — 2026-08-28

```text
START_SHA = d3c85d126832d78a5becf003a971314fe9e6a327
P0_COMPILES_BEFORE = true
P0_COMPILES_AFTER = true
P0_BLOB_SHA = 50b0e625b7220d5fc6ea2d0e04048636c68f1063
PRIME_GRAMMAR_FREE_PARAMETER_COUNT = 0
VON_MANGOLDT_TO_PRIME_GRAMMAR = exact
MZ_EQ_M = exact
OFF_TRUE_ZERO_IDENTITY = exact
SYNTHETIC_OFF_USED = false
CONTACT_RECOVERS_BETA = exact
CONTACT_RECOVERS_GAMMA = exact
SAME_MEMBER_CONTACT_TOWER = true
PRIME_GRAMMAR_RETURN = exact
OFF_MEMBER_REFLECTION_NONRETURN = exact
RETURN_FRACTURE = exact
FINAL_LOCK_SCOPE = actual_fully_aligned_first_return
C1_C99_INVENTORY = 99/99
C1_C99_WITNESS_MATRIX = not_produced
FINAL_SEMANTIC_LOCK_EQUIV_RH = LEAN_PROVED
FINAL_SEMANTIC_LOCK_PROVED = false
LOCAL_OFF_CONTRADICTION_COMPILES = false_unconditionally
RIEMANN_HYPOTHESIS_PROVED = false
RH_FOUND = FALSE
ROOT_COMPILES = true
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
```

## Exact boundary

After introducing `T` and `X`, the first underivable goal is:

```lean
MemberReflectionReturn X.start X.finish X.zero
```

Its normalized scalar equality is:

```text
(p X.finish / p X.start)^(-(Re(X.zero) - 1/2)) = 1.
```

The von-Mangoldt theorem identifies the reconstructed and canonical collective
`CompleteGrammarBlock` values. It contains no member-indexed equality forcing the normalized
radial term above to be `1`. Lean certifies instead:

```text
FINAL_SEMANTIC_LOCK ↔ RiemannHypothesis
```

and, for the same fully aligned context:

```text
M^Z = M
AND PrimeGrammarReturn
AND NOT MemberReflectionReturn.
```

Consequently no unconditional RH term is claimed by this replay.
