/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.E44LocalVonMangoldtPivot
import RhGapCriterion.ScientificRebuild20260828.SameEventPivotVonMangoldtContactComposition

/-!
# True contact cell / canonical event axis / canonical prime

This module is the faithful replacement for the revoked metric-midpoint route from
`TrueContactCenterPrimeEvent.lean`.

The canonical center is NOT `(L+R)/2` and is NOT recomputed from the metric endpoints.
For a genuine two-transition arithmetic event starting at prime edge `n`, its canonical axis is
occupied by the already-proved Tour pivot

  `tourPivotPrime n = p (n+1)`.

The true tangent contacts remain the member-sensitive geometric cell and retain exact recovery of
Gamma/Beta.  The event axis is the arithmetic/grammatical axis of that SAME event.

No RH, beta=1/2, nullity transfer, nearest-prime rule, rank matching, or midpoint formula occurs
in this file.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260829

open RhGap.ScientificRebuild20260828

/-- Canonical geometric/algebraic axis occupant of a two-transition event.
It is the actual central prime of that event, never an arithmetic midpoint of contacts. -/
def canonicalEventAxisPrime (eventStart : ℕ) : ℕ :=
  tourPivotPrime eventStart

@[simp] theorem canonicalEventAxisPrime_eq (eventStart : ℕ) :
    canonicalEventAxisPrime eventStart = RhGap.p (eventStart + 1) := by
  rfl

/-- Real coordinate of the canonical event axis. -/
def canonicalEventAxis (eventStart : ℕ) : ℝ :=
  (canonicalEventAxisPrime eventStart : ℝ)

/-- The axis occupant is a genuine prime. -/
theorem canonicalEventAxisPrime_isPrime (eventStart : ℕ) :
    Nat.Prime (canonicalEventAxisPrime eventStart) := by
  exact tourPivotPrime_isPrime eventStart

/-- The canonical event axis is rigid once the event start is fixed. -/
theorem canonicalEventAxis_rigid {n₁ n₂ : ℕ}
    (h : canonicalEventAxisPrime n₁ = canonicalEventAxisPrime n₂) : n₁ = n₂ := by
  unfold canonicalEventAxisPrime at h
  have hp : RhGap.p (n₁ + 1) = RhGap.p (n₂ + 1) := by simpa using h
  have hi : n₁ + 1 = n₂ + 1 := RhGap.p_strictMono.injective hp
  omega

/-- Correctly typed true-contact/event incidence.

The true contact cell belongs to one genuine member, while `eventStart` names the SAME canonical
two-transition event.  `axis_inside` states only the correct geometric incidence: the canonical
axis occupant lies in the member's true cell.  It does not define the axis by the endpoints. -/
structure TrueContactCanonicalAxisPrimeEventCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (branch : ℤ) (stage : ℕ) where
  stage_pos : 1 ≤ stage
  gamma_pos : 0 < (rho : ℂ).im
  left_ge_two : 2 ≤ RhGap.trueZeroTangentContact rho branch
  eventStart : ℕ
  eventStart_ge_two : 2 ≤ eventStart
  axis_inside :
    RhGap.trueZeroTangentContact rho branch < canonicalEventAxis eventStart
      ∧ canonicalEventAxis eventStart < RhGap.trueZeroTangentStageRight rho branch stage

namespace TrueContactCanonicalAxisPrimeEventCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {branch : ℤ} {stage : ℕ}
  (C : TrueContactCanonicalAxisPrimeEventCell rho branch stage)

include C

/-- The event pivot is exactly the canonical axis occupant `p(n+1)`. -/
theorem axis_eq_tourPivotPrime :
    canonicalEventAxisPrime C.eventStart = tourPivotPrime C.eventStart := rfl

/-- Von Mangoldt reconstructs exactly that same canonical center prime. -/
theorem vonMangoldt_axis_position_lock :
    RhGap.zerosPrimePosition (tourPivotIndex C.eventStart)
      = canonicalEventAxisPrime C.eventStart := by
  simpa [canonicalEventAxisPrime] using
    (tourPivot_vonMangoldt_position_lock C.eventStart)

/-- Von Mangoldt reconstructs the outgoing gap at the same pivot index exactly. -/
theorem vonMangoldt_axis_gap_lock :
    RhGap.zerosPrimeGap (tourPivotIndex C.eventStart)
      = RhGap.gnat (tourPivotIndex C.eventStart) := by
  exact tourPivot_vonMangoldt_gap_lock C.eventStart

/-- The canonical outgoing gap at the axis is nonzero. -/
theorem canonical_axis_gap_pos :
    0 < RhGap.gnat (tourPivotIndex C.eventStart) :=
  RhGap.gnat_pos (tourPivotIndex C.eventStart)

/-- The exact same true contact pair still recovers Gamma. -/
theorem recovers_gamma :
    RhGap.e44RecoveredGamma
      (RhGap.trueZeroTangentContact rho branch)
      (RhGap.trueZeroTangentStageRight rho branch stage) stage
      = (rho : ℂ).im := by
  exact nontrivialContactSignature_recoversGamma rho branch C.stage_pos

/-- The exact same true contact pair still recovers Beta. -/
theorem recovers_beta :
    RhGap.e44TangentRecoveredBeta
      (RhGap.trueZeroTangentContact rho branch)
      (RhGap.trueZeroTangentStageRight rho branch stage) stage
      = (rho : ℂ).re := by
  exact nontrivialContactSignature_recoversBeta rho branch C.stage_pos

/-- Same-member contact/Tour transport to the rigid canonical event axis. -/
theorem contact_to_canonicalAxis_cocycle :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho branch)
        (canonicalEventAxis C.eventStart)
      = RhGap.towerCharacter (canonicalEventAxis C.eventStart) (rho : ℂ)
          / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho branch) (rho : ℂ) := by
  simpa [canonicalEventAxis, canonicalEventAxisPrime] using
    (trueContact_to_tourPivot_cocycle rho branch C.eventStart)

end TrueContactCanonicalAxisPrimeEventCell

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.canonicalEventAxisPrime_eq
#print axioms RhGap.ScientificRebuild20260829.canonicalEventAxisPrime_isPrime
#print axioms RhGap.ScientificRebuild20260829.canonicalEventAxis_rigid
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.axis_eq_tourPivotPrime
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.vonMangoldt_axis_position_lock
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.vonMangoldt_axis_gap_lock
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.canonical_axis_gap_pos
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.recovers_gamma
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.recovers_beta
#print axioms RhGap.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEventCell.contact_to_canonicalAxis_cocycle
