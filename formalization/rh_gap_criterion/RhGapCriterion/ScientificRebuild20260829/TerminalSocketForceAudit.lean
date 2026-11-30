/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/

import RhGapCriterion.ScientificRebuild20260829.SingletonPassageEncZFactorization
import RhGapCriterion.ScientificRebuild20260829.MirrorGapFourRouteAudit

/-!
# Force audit of the terminal socket `FiberedMZEqM`

`docs/RH_STRATEGIE_SEMANTIQUE.md` is authoritative; a Lean force audit never rewrites it.

`ActualFiberedGrammar.lean` proves `FiberedMZEqM -> RiemannHypothesis`.  Standing alone, that
does not say how strong the socket is.  This module closes the audit in the other direction and
records the exact scope of what is compiled.

The result, already compiled in `MirrorGapStrengthAudit` and reused here rather than reproved,
is:

```text
FiberedMZEqM  <->  RiemannHypothesis.
```

What this module adds on top of that classification is the ENTRY-LEVEL reason for it, and the
contrast with the genuinely pre-terminal seam.

Consequences, stated exactly:

* `FiberedMZEqM` is a TERMINAL socket, not a pre-terminal construction target.  Per the mission
  discipline, an allegedly pre-terminal object that is constructible iff RH is badly decomposed
  and must be decomposed further, never adopted as a premise.
* The two component predicates are individually settled and carry no residual freedom:
  `ZeroEntryIsNull` is proved for every entry, `PrimeEntryIsNull` is refuted for every entry.
  So `FiberedGapNullityFidelity` on a constructed entry is exactly `True <-> False`.  The whole
  discriminating content therefore sits in whether such an entry can be CONSTRUCTED for a genuine
  OFF member, and nowhere in the nullity statement itself.
* This is a diagnostic.  It does not refute the semantic master, and it does not authorize
  stopping at the proposition: it says the pre-terminal seam
  (`SingletonPassageEncZFactorization`) is where the work has to continue.

Strength audit:

```text
USES_RH=true          -- deliberately, and only inside this audit's reverse direction
USES_FALSE=false
USED_AS_PREMISE_ELSEWHERE=false
```
-/

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- **Force audit, reused not redeclared.**  `MirrorGapStrengthAudit` already proves that the
socket `FiberedMZEqM` is exactly RH-strength.  It is restated here only as the named entry point
of this audit; no second proof of the same fact is introduced. -/
theorem terminalSocket_is_rh_strength : FiberedMZEqM ↔ RiemannHypothesis :=
  fiberedMZEqM_iff_riemannHypothesis

/-- The zero side of any constructed entry is settled: it is always null. -/
theorem zeroEntry_always_null
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (E : FiberedMirrorGapEntry T rho) : E.ZeroEntryIsNull :=
  E.zeroEntryIsNull

/-- The prime side of any constructed entry is settled: it is never null. -/
theorem primeEntry_never_null
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (E : FiberedMirrorGapEntry T rho) : ¬ E.PrimeEntryIsNull :=
  E.primeEntryIsNotNull

/-- Hence the nullity fidelity of a CONSTRUCTED entry carries no residual freedom at all: it is
`True <-> False`, and is therefore never the place where discriminating content can live. -/
theorem fiberedGapNullityFidelity_iff_false
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (E : FiberedMirrorGapEntry T rho) :
    E.FiberedGapNullityFidelity ↔ False :=
  ⟨fun h => E.false_of_fiberedGapNullityFidelity h, fun h => h.elim⟩

/-- The seam built in `SingletonPassageEncZFactorization` is, by contrast, genuinely
pre-terminal: it is constructible for every positive OFF member, with no RH input. -/
theorem seam_is_constructible_without_rh
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (SingletonPassageCrosswalk T rho) := by
  obtain ⟨S⟩ := sameEventSingletonPassageRaccord_exists T rho hmem hoff
  exact ⟨singletonPassageCrosswalk S⟩

#print axioms RhGap.ScientificRebuild20260829.terminalSocket_is_rh_strength
#print axioms RhGap.ScientificRebuild20260829.fiberedGapNullityFidelity_iff_false
#print axioms RhGap.ScientificRebuild20260829.seam_is_constructible_without_rh

end RhGap.ScientificRebuild20260829
