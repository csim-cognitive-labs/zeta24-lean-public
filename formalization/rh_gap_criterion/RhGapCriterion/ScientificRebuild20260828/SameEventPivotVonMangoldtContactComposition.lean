/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.HeightPrimeBetaDeterminacy
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.Round26FHCentralPrimePivotCarrier

/-!
# Same-event composition: Tour pivot / von Mangoldt / true contacts

Active, generic, and free of the historical OFF/contradiction contexts.

This module introduces no new scientific selector and no new terminal condition.  It only exposes
relations already present in the repository:

* the Tour two-edge window has the canonical central pivot `p (n+1)`;
* the complete zero/von-Mangoldt channel reconstructs that exact prime position and its gap;
* both Tour incidences share the same member-sensitive central pivot factor for one genuine zero;
* a true tangent contact of that same zero is connected to that exact pivot scale by the exact
  transformed-zero cocycle;
* functional reflection preserves height and complements beta;
* both the member and its mirror admit the same generic pivot/von-Mangoldt/contact readout at the
  same arithmetic event index `n`.

No `HeightPrimeContactDeterminacyLaw`, `primeIndexOfHeight`, `contactIndexOfHeightPrime`,
`leftPlacementOfHeightPrime`, OFF contradiction state, or historical closure socket is imported.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Canonical Tour pivot index of a two-transition window starting at prime edge `n`. -/
def tourPivotIndex (n : ℕ) : ℕ := n + 1

/-- Corresponding actual prime. -/
def tourPivotPrime (n : ℕ) : ℕ := RhGap.p (tourPivotIndex n)

@[simp] theorem tourPivotIndex_eq (n : ℕ) : tourPivotIndex n = n + 1 := rfl
@[simp] theorem tourPivotPrime_eq (n : ℕ) : tourPivotPrime n = RhGap.p (n + 1) := rfl

/-- The Tour pivot is an actual canonical prime. -/
theorem tourPivotPrime_isPrime (n : ℕ) : Nat.Prime (tourPivotPrime n) := by
  simpa [tourPivotPrime, tourPivotIndex] using RhGap.p_prime (n + 1)

/-- The pivot is the unique prime strictly between the two borders of the two-transition window. -/
theorem tourPivotPrime_unique
    {n q : ℕ} (hq : Nat.Prime q)
    (hL : RhGap.p n < q) (hR : q < RhGap.p (n + 2)) :
    q = tourPivotPrime n := by
  simpa [tourPivotPrime, tourPivotIndex] using
    (RhGap.central_prime_unique (n := n) hq hL hR)

/-- Von Mangoldt reconstructs exactly the same prime used as the Tour pivot. -/
theorem tourPivot_vonMangoldt_position_lock (n : ℕ) :
    RhGap.zerosPrimePosition (tourPivotIndex n) = tourPivotPrime n := by
  simpa [tourPivotPrime, tourPivotIndex] using
    (vonMangoldt_prime_position_lock (n + 1))

/-- The canonical prime gap at the same pivot index is reconstructed exactly. -/
theorem tourPivot_vonMangoldt_gap_lock (n : ℕ) :
    RhGap.zerosPrimeGap (tourPivotIndex n) = RhGap.gnat (tourPivotIndex n) := by
  simpa [tourPivotIndex] using (vonMangoldt_prime_gap_lock (n + 1))

/-- Both Tour incidences around the same pivot share the already-proved central member factor. -/
theorem tourPivot_twoIncidences_sameMemberFactor
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (s : ℂ) (n : ℕ) :
    ∃ rIn rOut : ℂ,
      RhGap.localEdgeChannelTerm (RhGap.canonicalCarrier rho) s n
          = RhGap.centralPivotCarrierFactor rho n * rIn
      ∧ RhGap.localEdgeChannelTerm (RhGap.canonicalCarrier rho) s (n + 1)
          = RhGap.centralPivotCarrierFactor rho n * rOut
      ∧ rIn = RhGap.primeDirichletWeight (s - ((rho : ℂ) - 1 / 2)) n
      ∧ rOut = RhGap.localEdgeDefect (rho : ℂ) (n + 1)
          * RhGap.primeDirichletWeight s (n + 1) :=
  RhGap.twoIncidences_share_central_member_sensitive_factor rho s n

/-- A true contact of the same member is connected to that exact pivot scale by the exact Tour
cocycle. -/
theorem trueContact_to_tourPivot_cocycle
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (n : ℕ) :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho k) (tourPivotPrime n : ℝ)
      = RhGap.towerCharacter (tourPivotPrime n : ℝ) (rho : ℂ)
          / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho k) (rho : ℂ) := by
  simpa [tourPivotPrime, tourPivotIndex] using
    (RhGap.trueZero_tangentContact_to_prime_cocycle rho k (n + 1))

/-- Generic direct-member composition: pivot provenance, contact-to-pivot transport and beta
readout coexist on the same genuine member. -/
theorem trueZero_pivot_vonMangoldt_contact_beta_spine
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (n : ℕ) :
    RhGap.zerosPrimePosition (tourPivotIndex n) = tourPivotPrime n
      ∧ Nat.Prime (tourPivotPrime n)
      ∧ RhGap.transformedZeroScaleCocycle (rho : ℂ)
          (RhGap.trueZeroTangentContact rho k) (tourPivotPrime n : ℝ)
        = RhGap.towerCharacter (tourPivotPrime n : ℝ) (rho : ℂ)
            / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho k) (rho : ℂ)
      ∧ (rho : ℂ).re =
          (rho : ℂ).im /
            Real.tan ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho k)) :=
  ⟨tourPivot_vonMangoldt_position_lock n,
   tourPivotPrime_isPrime n,
   trueContact_to_tourPivot_cocycle rho k n,
   trueZero_beta_from_height_and_leftContact rho k⟩

/-- Generic mirror-pair composition at the SAME arithmetic event index `n`.

This theorem records exactly what is already unconditional before the last uniqueness step:
member and functional mirror have the same height, complementary beta, the same canonical Tour
pivot/von-Mangoldt prime identity, and their own true-contact cocycles to that same pivot. -/
theorem mirrorPair_sameEvent_pivot_vonMangoldt_contact_spine
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (krho kmirror : ℤ) (n : ℕ) :
    RhGap.zerosPrimePosition (tourPivotIndex n) = tourPivotPrime n
      ∧ Nat.Prime (tourPivotPrime n)
      ∧ (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im
      ∧ (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re
      ∧ RhGap.transformedZeroScaleCocycle (rho : ℂ)
          (RhGap.trueZeroTangentContact rho krho) (tourPivotPrime n : ℝ)
        = RhGap.towerCharacter (tourPivotPrime n : ℝ) (rho : ℂ)
            / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho krho) (rho : ℂ)
      ∧ RhGap.transformedZeroScaleCocycle (RhGap.reflectConjZero rho : ℂ)
          (RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) kmirror)
          (tourPivotPrime n : ℝ)
        = RhGap.towerCharacter (tourPivotPrime n : ℝ) (RhGap.reflectConjZero rho : ℂ)
            / RhGap.towerCharacter
                (RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) kmirror)
                (RhGap.reflectConjZero rho : ℂ)
      ∧ (rho : ℂ).re =
          (rho : ℂ).im /
            Real.tan ((rho : ℂ).im * Real.log (RhGap.trueZeroTangentContact rho krho))
      ∧ (RhGap.reflectConjZero rho : ℂ).re =
          (RhGap.reflectConjZero rho : ℂ).im /
            Real.tan
              ((RhGap.reflectConjZero rho : ℂ).im *
                Real.log (RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) kmirror)) := by
  refine ⟨tourPivot_vonMangoldt_position_lock n,
    tourPivotPrime_isPrime n,
    RhGap.reflectConjZero_im rho,
    RhGap.reflectConjZero_re rho,
    trueContact_to_tourPivot_cocycle rho krho n,
    trueContact_to_tourPivot_cocycle (RhGap.reflectConjZero rho) kmirror n,
    trueZero_beta_from_height_and_leftContact rho krho,
    trueZero_beta_from_height_and_leftContact (RhGap.reflectConjZero rho) kmirror⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.tourPivotPrime_unique
#print axioms RhGap.ScientificRebuild20260828.tourPivot_vonMangoldt_position_lock
#print axioms RhGap.ScientificRebuild20260828.tourPivot_twoIncidences_sameMemberFactor
#print axioms RhGap.ScientificRebuild20260828.trueContact_to_tourPivot_cocycle
#print axioms RhGap.ScientificRebuild20260828.trueZero_pivot_vonMangoldt_contact_beta_spine
#print axioms RhGap.ScientificRebuild20260828.mirrorPair_sameEvent_pivot_vonMangoldt_contact_spine
