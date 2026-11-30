/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RhGapCriterion.Round26B4HeightDeterminedPlacementConstraint

/-!
# Memberwise height/inverse contradiction

This file formalizes only the exact contradiction isolated by the E44 inverse-table audit.
It introduces no RH socket and no new placement.

If one and the same concrete map `Phi` from true nontrivial-zero members to a target type
is

1. determined by zero height, and
2. admits a left inverse on the bounded true-zero constellation,

then that constellation cannot contain an off-critical member.

The proof is purely structural: a left inverse makes `Phi` injective on the constellation,
while `Round26B4HeightDeterminedPlacementConstraint` already proves that an off-critical
same-height reflected pair makes every height-determined map non-injective.

The missing scientific task is therefore NOT to assume either property. It is to determine
whether the concrete ZERO + TOWER maps already present in the project instantiate both
properties on the SAME map.
-/

noncomputable section

open Complex

namespace RhGap

/-- A left inverse on the actual bounded constellation makes a map injective there. -/
theorem injOn_of_leftInverse_on_heightConstellation
    {α : Type*} (T : ℝ)
    (Phi : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (Psi : α → {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hleft : ∀ ρ, ρ ∈ heightConstellation T → Psi (Phi ρ) = ρ) :
    Set.InjOn Phi (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}) := by
  intro ρ hρ σ hσ hEq
  calc
    ρ = Psi (Phi ρ) := (hleft ρ hρ).symm
    _ = Psi (Phi σ) := by rw [hEq]
    _ = σ := hleft σ hσ

/-- Exact contradiction: a height-determined member map with a true memberwise left inverse
cannot coexist with an off-critical true zero in the same constellation. -/
theorem no_offline_of_heightDetermined_leftInverse
    {α : Type*} (T : ℝ)
    (Phi : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (Psi : α → {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hheight : HeightDetermined Phi)
    (hleft : ∀ ρ, ρ ∈ heightConstellation T → Psi (Phi ρ) = ρ) :
    ¬ ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2 := by
  intro hoff
  have hinj : Set.InjOn Phi
      (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}) :=
    injOn_of_leftInverse_on_heightConstellation T Phi Psi hleft
  exact
    (not_injOn_heightConstellation_of_heightDetermined_of_off_critical_line
      T Phi hheight hoff) hinj

/-- Prime-position specialization of the same contradiction. No such concrete placement is
constructed here; this theorem only fixes the exact type required by the inverse-table route. -/
theorem no_offline_of_heightDetermined_primePlacement_leftInverse
    (T : ℝ)
    (Phi : {ρ : ℂ // IsNontrivialZetaZero ρ} → ℕ)
    (Psi : ℕ → {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hheight : HeightDetermined Phi)
    (hleft : ∀ ρ, ρ ∈ heightConstellation T → Psi (Phi ρ) = ρ) :
    ¬ ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2 :=
  no_offline_of_heightDetermined_leftInverse T Phi Psi hheight hleft

#print axioms RhGap.injOn_of_leftInverse_on_heightConstellation
#print axioms RhGap.no_offline_of_heightDetermined_leftInverse
#print axioms RhGap.no_offline_of_heightDetermined_primePlacement_leftInverse

end RhGap
