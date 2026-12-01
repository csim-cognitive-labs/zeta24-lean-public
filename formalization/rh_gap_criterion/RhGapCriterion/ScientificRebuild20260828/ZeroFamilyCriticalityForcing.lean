/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyToolFoundation
import RhGapCriterion.Round26B4HeightDeterminedPlacementConstraint

/-!
# Criticality forcing without an OFF primitive

This module changes the logical direction of the active RH route.

We do NOT begin from `Re rho != 1/2`.
Instead we establish general forcing principles on the genuine nontrivial-zero type:

1. functional reflection is internal and preserves height;
2. its fixed points are exactly `Re rho = 1/2`;
3. a fixed positive-stage contact pair is injective on genuine nontrivial zeros;
4. therefore any independently proved reflection-invariance of that SAME injective observable
   forces the member itself to be a reflection fixed point;
5. equivalently, any proof that the concrete contact signature is height-determined forces every
   nontrivial zero to lie on the critical line, because reflection preserves height.

These theorems prove the logical implication to criticality.  They do not postulate the missing
arithmetic theorem that would make the concrete contact signature reflection-invariant or
height-determined.  The point is to make the required final property exact and to derive
`beta = 1/2` as a conclusion rather than starting from an OFF witness.
-/

open Complex

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. Generic fixed-point forcing principle -/

/-- Any injective observable on genuine nontrivial zeros that is invariant under the canonical
reflection forces EVERY nontrivial zero to be a reflection fixed point, hence critical.
No OFF hypothesis is present. -/
theorem critical_of_reflectionInvariant_injective
    {alpha : Type*}
    (F : {z : ℂ // RhGap.IsNontrivialZetaZero z} → alpha)
    (hinj : Function.Injective F)
    (hreflect : ∀ rho, F (RhGap.reflectConjZero rho) = F rho) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 := by
  intro rho
  have hfixed : RhGap.reflectConjZero rho = rho :=
    hinj (hreflect rho)
  exact RhGap.reflectConjZero_eq_self_iff.mp hfixed

/-- Finite-constellation version.  This is the form directly compatible with the existing
`heightConstellation T` infrastructure and Riemann--von Mangoldt counting. -/
theorem critical_on_heightConstellation_of_reflectionInvariant_injOn
    {alpha : Type*} (T : ℝ)
    (F : {z : ℂ // RhGap.IsNontrivialZetaZero z} → alpha)
    (hinj : Set.InjOn F
      (RhGap.heightConstellation T : Set {z : ℂ // RhGap.IsNontrivialZetaZero z}))
    (hreflect : ∀ rho, rho ∈ RhGap.heightConstellation T →
      F (RhGap.reflectConjZero rho) = F rho) :
    ∀ rho, rho ∈ RhGap.heightConstellation T → (rho : ℂ).re = 1 / 2 := by
  intro rho hmem
  have hmirror : RhGap.reflectConjZero rho ∈ RhGap.heightConstellation T :=
    RhGap.reflectConjZero_mem_heightConstellation.mpr hmem
  have hfixed : RhGap.reflectConjZero rho = rho :=
    hinj hmirror hmem (hreflect rho hmem)
  exact RhGap.reflectConjZero_eq_self_iff.mp hfixed

/-! ## 2. Height itself: already reflection-invariant; injectivity would force criticality -/

/-- If the genuine height observable is injective on one real height constellation, that whole
constellation is forced onto the critical line.  This packages the existing reflection collision
mechanism in the forward direction desired by the proof. -/
theorem critical_on_heightConstellation_of_zeroHeight_injective
    (T : ℝ)
    (hinj : Set.InjOn RhGap.zeroHeight
      (RhGap.heightConstellation T : Set {z : ℂ // RhGap.IsNontrivialZetaZero z})) :
    ∀ rho, rho ∈ RhGap.heightConstellation T → (rho : ℂ).re = 1 / 2 := by
  apply critical_on_heightConstellation_of_reflectionInvariant_injOn T RhGap.zeroHeight hinj
  intro rho _
  exact RhGap.reflectConjZero_zeroHeight rho

/-- Global form: injectivity of the actual zero-height observable on every bounded constellation
forces the real coordinate of every genuine nontrivial zero to be exactly one half. -/
theorem allNontrivialZerosCritical_of_zeroHeight_injective_on_every_constellation
    (hinj : ∀ T : ℝ, Set.InjOn RhGap.zeroHeight
      (RhGap.heightConstellation T : Set {z : ℂ // RhGap.IsNontrivialZetaZero z})) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 := by
  intro rho
  let T : ℝ := |(rho : ℂ).im| + 1
  have hmem : rho ∈ RhGap.heightConstellation T := by
    rw [RhGap.mem_heightConstellation]
    dsimp [T]
    linarith [abs_nonneg (rho : ℂ).im]
  exact critical_on_heightConstellation_of_zeroHeight_injective T (hinj T) rho hmem

/-! ## 3. Contacts: injectivity is ALREADY proved, so only invariance remains -/

/-- For a single genuine zero, equality of the fixed-stage contact signature with the signature
of its functional reflection FORCES the real coordinate to one half.  This is the requested
forward conclusion: beta is the conclusion, never an initial OFF assumption. -/
theorem beta_forced_half_of_same_reflected_contact_signature
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hsame : nontrivialContactSignature k m (RhGap.reflectConjZero rho)
      = nontrivialContactSignature k m rho) :
    (rho : ℂ).re = 1 / 2 :=
  (nontrivialContactSignature_reflect_eq_iff_critical rho k hm).mp hsame

/-- Universal contact version.  Because contact-signature injectivity is already a theorem,
reflection-invariance of that concrete SAME observable is sufficient to force all nontrivial
zeros critical. -/
theorem allNontrivialZerosCritical_of_contactSignature_reflectionInvariant
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hreflect : ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      nontrivialContactSignature k m (RhGap.reflectConjZero rho)
        = nontrivialContactSignature k m rho) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 := by
  exact critical_of_reflectionInvariant_injective
    (nontrivialContactSignature k m)
    (nontrivialContactSignature_injective k hm)
    hreflect

/-- Same conclusion expressed through the existing `HeightDetermined` interface.  If arithmetic,
Tour and von-Mangoldt constraints prove that the ACTUAL two-contact signature depends only on
height, then reflection has the same height and therefore the same contact signature; beta is
forced to one half for every nontrivial zero. -/
theorem allNontrivialZerosCritical_of_contactSignature_heightDetermined
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hheight : RhGap.HeightDetermined (nontrivialContactSignature k m)) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 := by
  apply allNontrivialZerosCritical_of_contactSignature_reflectionInvariant k hm
  intro rho
  exact hheight (RhGap.reflectConjZero rho) rho
    (RhGap.reflectConjZero_zeroHeight rho)

/-! ## 4. Tool-equivalence packet: three independent criticality detectors -/

/-- On every genuine nontrivial zero, criticality is simultaneously:

* being a fixed point of functional reflection;
* having equal reflected/non-reflected injective contact signatures;
* having unit Tower norm on every chosen genuine scale `P > 1`.

This theorem contains no OFF branch. -/
theorem nontrivialCriticality_tool_equivalences
    {P : ℝ} (hP : 1 < P)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ((rho : ℂ).re = 1 / 2)
      ↔ (RhGap.reflectConjZero rho = rho
        ∧ nontrivialContactSignature k m (RhGap.reflectConjZero rho)
            = nontrivialContactSignature k m rho
        ∧ ‖RhGap.towerCharacter P (rho : ℂ)‖ = 1) := by
  constructor
  · intro hcrit
    exact ⟨RhGap.reflectConjZero_eq_self_iff.mpr hcrit,
      (nontrivialContactSignature_reflect_eq_iff_critical rho k hm).mpr hcrit,
      (nontrivialZero_tower_unitary_iff_critical hP rho).mpr hcrit⟩
  · rintro ⟨hfixed, _, _⟩
    exact RhGap.reflectConjZero_eq_self_iff.mp hfixed

/-! ## 5. Explicit audit of what is verified and what is still not -/

/-- The contact side already supplies injectivity; the height side already supplies reflection
invariance.  These are complementary halves of the same fixed-point forcing theorem. -/
theorem verified_dual_rigidities
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (nontrivialContactSignature k m)
      ∧ (∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
        RhGap.zeroHeight (RhGap.reflectConjZero rho) = RhGap.zeroHeight rho) := by
  exact ⟨nontrivialContactSignature_injective k hm,
    RhGap.reflectConjZero_zeroHeight⟩

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.critical_of_reflectionInvariant_injective
#print axioms RhGap.ScientificRebuild20260828.critical_on_heightConstellation_of_zeroHeight_injective
#print axioms RhGap.ScientificRebuild20260828.allNontrivialZerosCritical_of_zeroHeight_injective_on_every_constellation
#print axioms RhGap.ScientificRebuild20260828.beta_forced_half_of_same_reflected_contact_signature
#print axioms RhGap.ScientificRebuild20260828.allNontrivialZerosCritical_of_contactSignature_reflectionInvariant
#print axioms RhGap.ScientificRebuild20260828.allNontrivialZerosCritical_of_contactSignature_heightDetermined
#print axioms RhGap.ScientificRebuild20260828.nontrivialCriticality_tool_equivalences
#print axioms RhGap.ScientificRebuild20260828.verified_dual_rigidities
