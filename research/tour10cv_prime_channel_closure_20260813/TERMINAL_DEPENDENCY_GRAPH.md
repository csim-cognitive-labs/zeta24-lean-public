# Tour 10CV Terminal Dependency Graph — 2026-08-13

Status labels:
- COMPILED: checked by local Lean in this tour
- OPEN: exact independent theorem not currently compiled
- TARGET-STRENGTH / FORBIDDEN: would be circular as an input

```text
RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero
  [Round26CPPrimeChannelPoleIsolation.lean] COMPILED
↓
prime-valued support = canonical prime enumeration for Dirichlet weights
  RhGap.prime_enumeration_dirichlet_reindexing
  [Round26CQThetaPrimeDirichletBridge.lean] COMPILED
↓
theta Mellin bridge to canonical prime Dirichlet weights
  blocked first by `summable_integral_norm_primeThetaMellinValueTerm`
  [Round26CQThetaPrimeDirichletBridge.lean] OPEN
↓
zeta = grammar + harmonic correction on Re > 1
  [Round26CQThetaPrimeDirichletBridge.lean] OPEN
↓
primeGrammarChannelContinuation = four grammar sectors on Re > 1
  [Round26CQThetaPrimeDirichletBridge.lean] OPEN
↓
four-sector basis decomposition
  [Round26B4GrammarSpectralSectors.lean] COMPILED for coefficients
↓
coordinate continuation/exclusion theorems
  [Round26CRPrimeGrammarCoordinateContinuation.lean] OPEN
↓
right-half pole contradiction
  [Round26CSTerminalPoleContradiction.lean] OPEN
↓
reflection closure
  [Round26CTRiemannHypothesisClosure.lean] OPEN
↓
RH
  OPEN
```

No conceptual-only arrow is marked compiled. The first open formal arrow is the exact
`L¹` summability theorem required before the theta Mellin layer-cake exchange can be closed.
