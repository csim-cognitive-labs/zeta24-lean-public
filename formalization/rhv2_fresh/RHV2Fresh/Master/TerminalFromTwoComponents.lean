/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.LocalLawAndCentrality
import RHV2Fresh.Master.Definitive.NullPassageEquivalence

/-!
# Terminal step from the two named components of T2 — retired, fidelity correction

## Why this module now declares nothing

This module used to derive `RiemannHypothesis` from two hypotheses
`hLocal : PT2LocalLawPassageIsPrimeGrammarPlace O hT1` and
`hNullity : PT2PassageNullityConservation O hT1`
(`Master/LocalLawAndCentrality.lean`), under the explicit claim that the
terminal theorem "consumes the local law and the nullity conservation, and
nothing else."

That claim was FALSE. Both hypotheses are stated relative to
`fnCentralPrime O hT1`, i.e. `O.c3 hT1` (`Master/CanonicalT1.lean`), which
requires `hT1 : O.PCanonicalT1` — the RETIRED reading
`PCanonicalTerminalPrimeCountOne`, "the terminal cell contains exactly ONE
prime" — as a silent third hypothesis, auto-bound by the file-level
`variable {hT1 : O.PCanonicalT1}` and never listed among what the theorem
"consumes". A `RiemannHypothesis` obtained under that silent premise is not
faithful to the frozen centrality law (GEL TERMINAL RHV2 — 2026-09-08): the
general law is that the algebraic interval holds an ORDERED SET of found
numbers, IN GENERAL SEVERAL, never a set forced to a single element.

The fully faithful, `hT1`-free replacement of both theorems that used to live
here is `Master/CentralPrimeRoute.lean`:

```text
thm_noOffCriticalLineUpperZero_of_twoComponents  -> (no longer needed: the
                                                      centrality route derives
                                                      RiemannHypothesis directly)
riemannHypothesis_of_twoComponents               -> riemannHypothesis_of_centralTwoComponents
```

This module is kept, with its two imports, only so that
`Master/CentralPrimeRoute.lean` (which imports it) keeps a stable import path
into `Master/LocalLawAndCentrality.lean` and
`Master/Definitive/NullPassageEquivalence.lean`; it introduces no declaration
of its own. Removing it entirely from the perimeter would be exactly as safe,
since nothing outside this module ever consumed its content
(`riemannHypothesis_of_twoComponents` and
`thm_noOffCriticalLineUpperZero_of_twoComponents` have no other caller in the
repository); keeping the file as a documented pointer is the more
conservative correction of the two.

This is not a new problem, obligation, lock, verrou or synonym: it retires
one, and names the theorem that already, faithfully, replaces it in this same
audit perimeter.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/
