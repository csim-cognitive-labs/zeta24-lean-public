/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.RealObjectsSpine
import RhGapCriterion.XiAGRiemannVonMangoldtBudget

/-!
# Local prime-gap / von-Mangoldt / tangent-contact spine

Typed mirror of the active 2026-08-28 reasoning.

The objects are unchanged:

* zero-side relation = genuine zeta-zero relation;
* prime-side object = genuine consecutive-prime gap `gnat n`;
* von-Mangoldt reconstruction = canonical prime history exactly;
* contact cell = tangent cell of the SAME genuine zero, recovering its actual beta and gamma.

The selected prime gap is FORCED to be `p (n+1)-p n`; it is not a free label.  On the same
canonical prime endpoints the complete zero channel recovers exact Chebyshev/von-Mangoldt
`DeltaPsi`.  Independently, the genuine tangent cell recovers the zero coordinates exactly.

No theorem identifies zero-history and prime-history indices, no contact is identified with a
prime, and no collective formula is distributed termwise.

The remaining boundary is split deliberately into TWO independent statements:

1. a contact cell must first be proved arithmetically compatible with the selected forced prime
   cell;
2. only then must one prove that this compatibility neutralizes the corrected E44 defect.

Neither statement is assumed or proved here.  This prevents the desired conclusion `beta=1/2`
from being hidden inside the definition of the missing bridge.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. Forced arithmetic cell -/

noncomputable def localPrimeIndex {T : ℝ} (S : RealObjectBoundaryState T) : ℕ :=
  S.weld.partnership.block.pStart

noncomputable def localPrimeLeft {T : ℝ} (S : RealObjectBoundaryState T) : ℝ :=
  (RhGap.p (localPrimeIndex S) : ℝ)

noncomputable def localPrimeRight {T : ℝ} (S : RealObjectBoundaryState T) : ℝ :=
  (RhGap.p (localPrimeIndex S + 1) : ℝ)

noncomputable def localPrimeGap {T : ℝ} (S : RealObjectBoundaryState T) : ℕ :=
  RhGap.gnat (localPrimeIndex S)

noncomputable def localPrimeDeltaPsi {T : ℝ} (S : RealObjectBoundaryState T) : ℝ :=
  RhGap.e44DeltaPsi (localPrimeLeft S) (localPrimeRight S)

/-- The zero reconstruction is forced to return the genuine consecutive-prime gap. -/
theorem localVonMangoldtForcesExactPrimeGap
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.zerosPrimeGap (localPrimeIndex S) = localPrimeGap S := by
  unfold localPrimeGap
  exact RhGap.zeros_prime_gaps_eq_prime_gaps (localPrimeIndex S)

/-- The forced arithmetic gap is strictly positive. -/
theorem localForcedPrimeGapPositive
    {T : ℝ} (S : RealObjectBoundaryState T) :
    0 < localPrimeGap S := by
  unfold localPrimeGap
  exact RhGap.gnat_pos (localPrimeIndex S)

/-- Both reconstructed prime positions are exactly the canonical consecutive primes. -/
theorem localVonMangoldtForcesExactPrimeEndpoints
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.zerosPrimePosition (localPrimeIndex S) = RhGap.p (localPrimeIndex S)
      ∧ RhGap.zerosPrimePosition (localPrimeIndex S + 1) = RhGap.p (localPrimeIndex S + 1) := by
  exact ⟨RhGap.zeros_prime_positions_eq_prime_positions (localPrimeIndex S),
    RhGap.zeros_prime_positions_eq_prime_positions (localPrimeIndex S + 1)⟩

/-- On those exact prime endpoints, the complete zero channel recovers exact DeltaPsi. -/
theorem localVonMangoldtForcesExactDeltaPsi
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.e44RecoveredDeltaPsi (localPrimeLeft S) (localPrimeRight S)
      = (localPrimeDeltaPsi S : ℂ) := by
  have hL : (2 : ℝ) ≤ localPrimeLeft S := by
    unfold localPrimeLeft
    exact_mod_cast RhGap.two_le_p (localPrimeIndex S)
  have hR : (2 : ℝ) ≤ localPrimeRight S := by
    unfold localPrimeRight
    exact_mod_cast RhGap.two_le_p (localPrimeIndex S + 1)
  unfold localPrimeDeltaPsi
  exact RhGap.e44RecoveredDeltaPsi_eq_deltaPsi hL hR

/-! ## 2. Riemann--von Mangoldt global counting constraint -/

/-- The repository Riemann--von Mangoldt contract is retained verbatim as a global height-count
constraint.  It complements, but does not replace, the local forced-gap reconstruction. -/
theorem riemannVonMangoldtGlobalConstraint
    {b₁ b₂ b₃ T : ℝ}
    (hRvM : riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃)
    (hT : 2 ≤ T) :
    |riemannZeta.N T -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))
          - T / (2 * Real.pi) + 7 / 8)|
      ≤ riemannZeta.RvM b₁ b₂ b₃ T :=
  hRvM T hT

/-! ## 3. Corrected tangent cell of the same genuine zero -/

/-- Membership in `positiveRepresentatives T` contains positive height. -/
theorem boundaryZeroGammaPositive
    {T : ℝ} (S : RealObjectBoundaryState T) :
    0 < (S.zero : ℂ).im := by
  have h := S.zero_mem
  simp [RhGap.positiveRepresentatives] at h
  exact h.2

noncomputable def localContactLeft
    {T : ℝ} (S : RealObjectBoundaryState T) : ℝ :=
  RhGap.trueZeroTangentContact S.zero S.contactIndex

noncomputable def localContactRight
    {T : ℝ} (S : RealObjectBoundaryState T) : ℝ :=
  RhGap.trueZeroTangentStageRight S.zero S.contactIndex S.stage

/-- Corrected multi-stage E44 law on the genuine contact pair. -/
theorem localContactSatisfiesCorrectedE44
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.E44TangentEliminatedLaw
      (localContactLeft S) (localContactRight S) S.stage (S.zero : ℂ).re := by
  unfold localContactLeft localContactRight
  exact RhGap.trueZero_tangentStage_satisfies_corrected_E44
    S.zero (boundaryZeroGammaPositive S) S.stage_pos S.contactIndex

/-- The true contact cell recovers the actual height exactly. -/
theorem localContactRecoversGamma
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.e44RecoveredGamma (localContactLeft S) (localContactRight S) S.stage
      = (S.zero : ℂ).im := by
  unfold localContactLeft localContactRight
  exact RhGap.e44RecoveredGamma_tangentStage
    (ne_of_gt (boundaryZeroGammaPositive S)) S.stage_pos S.contactIndex

/-- The corrected tangent cell recovers the actual real coordinate beta exactly. -/
theorem localContactRecoversBeta
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.e44TangentRecoveredBeta (localContactLeft S) (localContactRight S) S.stage
      = (S.zero : ℂ).re := by
  have hbeta : (S.zero : ℂ).re ≠ 0 :=
    ne_of_gt (RhGap.isNontrivialZetaZero_re_mem_Ioo S.zero.property).1
  exact RhGap.e44TangentRecoveredBeta_eq S.stage_pos hbeta
    (localContactSatisfiesCorrectedE44 S)

/-- Explicit corrected multi-stage beta formula. -/
theorem localContactBetaFormula
    {T : ℝ} (S : RealObjectBoundaryState T) :
    (S.zero : ℂ).re
      = (S.stage : ℝ) * Real.pi /
          (RhGap.e44Delta (localContactLeft S) (localContactRight S)
            * Real.tan
              (((S.stage : ℝ) * Real.pi * Real.log (localContactLeft S)) /
                RhGap.e44Delta (localContactLeft S) (localContactRight S))) := by
  symm
  exact localContactRecoversBeta S

/-- Vanishing corrected contact defect is equivalent to criticality. -/
theorem localContactDefect_zero_iff_critical
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.e44TangentCriticalDefect
        (localContactLeft S) (localContactRight S) S.stage = 0
      ↔ (S.zero : ℂ).re = 1 / 2 := by
  rw [RhGap.e44TangentCriticalDefect_eq_radial (localContactSatisfiesCorrectedE44 S)]
  have hbeta : (S.zero : ℂ).re ≠ 0 :=
    ne_of_gt (RhGap.isNontrivialZetaZero_re_mem_Ioo S.zero.property).1
  exact RhGap.e44RadialDefectFromBeta_eq_zero_iff S.stage_pos hbeta

/-- Therefore an active OFF state has a nonzero corrected tangent defect. -/
theorem localOffLineContactDefectNonzero
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.e44TangentCriticalDefect
        (localContactLeft S) (localContactRight S) S.stage ≠ 0 := by
  intro hzero
  exact S.offLine ((localContactDefect_zero_iff_critical S).mp hzero)

/-- OFF remains visible on the true same-height mirror pair at the same contact index. -/
theorem localOffLineMirrorContactsDistinct
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.trueZeroTangentContact S.zero S.contactIndex
      ≠ RhGap.trueZeroTangentContact (RhGap.reflectConjZero S.zero) S.contactIndex :=
  RhGap.trueOffline_tangentContact_ne_mirror S.zero
    (boundaryZeroGammaPositive S) S.offLine S.contactIndex

/-! ## 4. Strongest currently proved local bundle -/

/-- Every currently proved local constraint, on one active real-object state. -/
theorem exactLocalGapVonMangoldtContactBundle
    {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.zerosPrimeGap (localPrimeIndex S) = localPrimeGap S
      ∧ 0 < localPrimeGap S
      ∧ (RhGap.zerosPrimePosition (localPrimeIndex S) = RhGap.p (localPrimeIndex S)
        ∧ RhGap.zerosPrimePosition (localPrimeIndex S + 1) = RhGap.p (localPrimeIndex S + 1))
      ∧ RhGap.e44RecoveredDeltaPsi (localPrimeLeft S) (localPrimeRight S)
          = (localPrimeDeltaPsi S : ℂ)
      ∧ RhGap.E44TangentEliminatedLaw
          (localContactLeft S) (localContactRight S) S.stage (S.zero : ℂ).re
      ∧ RhGap.e44RecoveredGamma
          (localContactLeft S) (localContactRight S) S.stage = (S.zero : ℂ).im
      ∧ RhGap.e44TangentRecoveredBeta
          (localContactLeft S) (localContactRight S) S.stage = (S.zero : ℂ).re
      ∧ RhGap.e44TangentCriticalDefect
          (localContactLeft S) (localContactRight S) S.stage ≠ 0 := by
  exact ⟨localVonMangoldtForcesExactPrimeGap S,
    localForcedPrimeGapPositive S,
    localVonMangoldtForcesExactPrimeEndpoints S,
    localVonMangoldtForcesExactDeltaPsi S,
    localContactSatisfiesCorrectedE44 S,
    localContactRecoversGamma S,
    localContactRecoversBeta S,
    localOffLineContactDefectNonzero S⟩

/-! ## 5. Two-stage typed boundary: compatibility first, neutrality second -/

/-- Candidate SAME-CELL compatibility relation.  It does not state criticality or defect
vanishing.  It only states that the genuine tangent cell and the selected forced prime cell carry
the same arithmetic Chebyshev/von-Mangoldt increment.

This relation is NOT currently proved for every active boundary state.  It is the first local
weld still to be derived from Tour/cocycle/partnership structure, never from rank matching.

CORRECTION (2026-08-29).  `localPrimeIndex S` is the STORED pair-sensitive defect column of the
weld, whose provenance is the classical existential of
`RhGap.offline_orbit_internal_defect_ge_two`.
It is not proved to be the prime pointed at by the center of the member's own true contact
pair.
The canonical UPGRADE of this boundary — same shape, stated on the true contact-center event
column — is

```text
RhGap.ScientificRebuild20260829.TrueEventContactPrimeCellCompatibility
```

and the two are literally the same proposition once the columns agree, by

```text
RhGap.ScientificRebuild20260829.trueEventCompatibility_eq_localCompatibility.
```

Neither version is proved. -/
def LocalContactPrimeCellCompatibility
    {T : ℝ} (S : RealObjectBoundaryState T) : Prop :=
  RhGap.e44DeltaPsi (localContactLeft S) (localContactRight S)
    = localPrimeDeltaPsi S

/-- Second missing statement: IF the same-cell compatibility above is independently established,
then that compatibility forces the corrected E44 defect to vanish.  This implication is itself
NOT proved here.

Crucially, the antecedent is an independently meaningful arithmetic equality; the definition does
not hide `beta=1/2` or `defect=0`. -/
def LocalGapVonMangoldtForcesContactNeutrality : Prop :=
  ∀ {T : ℝ} (S : RealObjectBoundaryState T),
    LocalContactPrimeCellCompatibility S →
      RhGap.e44TangentCriticalDefect
        (localContactLeft S) (localContactRight S) S.stage = 0

/-- Only after BOTH missing ingredients are independently supplied does an OFF boundary state
become impossible.  This theorem is a transparent logical composition and proves neither missing
ingredient. -/
theorem noOffBoundaryState_of_localCompatibility_and_neutrality
    (hcompat : ∀ {T : ℝ} (S : RealObjectBoundaryState T),
      LocalContactPrimeCellCompatibility S)
    (hneutral : LocalGapVonMangoldtForcesContactNeutrality) :
    ∀ {T : ℝ}, IsEmpty (RealObjectBoundaryState T) := by
  intro T
  refine ⟨fun S => ?_⟩
  exact localOffLineContactDefectNonzero S (hneutral S (hcompat S))

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.localVonMangoldtForcesExactPrimeGap
#print axioms RhGap.ScientificRebuild20260828.localVonMangoldtForcesExactDeltaPsi
#print axioms RhGap.ScientificRebuild20260828.riemannVonMangoldtGlobalConstraint
#print axioms RhGap.ScientificRebuild20260828.localContactRecoversGamma
#print axioms RhGap.ScientificRebuild20260828.localContactRecoversBeta
#print axioms RhGap.ScientificRebuild20260828.localContactDefect_zero_iff_critical
#print axioms RhGap.ScientificRebuild20260828.exactLocalGapVonMangoldtContactBundle
#print axioms RhGap.ScientificRebuild20260828.noOffBoundaryState_of_localCompatibility_and_neutrality
