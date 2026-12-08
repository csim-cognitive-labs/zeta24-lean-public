import Bridge.StepBI

/-!
# E510 (BJ2) : théorèmes A et B ensemble, par notre propre dérivation

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E510_LA_LIMITE_LOCALE_COUCHE_2_LES_CINQ_ENTREES_DE_L_INEGALITE_ETOILE_20261205.md`.
`own_exists_family_covolumeSq_le` a l'énoncé de `Data.exists_family_covolumeSq_le`, sans l'appeler.
Entrées directes laissées externes : `Data.short_forms` (théorème A), `Data.enough_forms` (théorème B),
`Data.heightPerRow_le` n'est pas appelée ici (elle est dans la preuve de `short_forms`),
`LevelPlaces.LevelForm.covolumeSq_le` (Hadamard), `Data.projectedPoincare`-définitions.
-/

open Finset LinearMap Real Submodule Module Data Parameters LevelPlaces.LevelForm

namespace RHClosure

/-- **BJ2.** Énoncé de `Data.exists_family_covolumeSq_le`. -/
theorem own_exists_family_covolumeSq_le {P} (D : Data P) :
    ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
      (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
      (∃ δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
      covolumeSq (D.Θ 1 ∘ y) σ ≤
        Real.exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  -- (A) short forms: a spanning set S of short integral columns, and the index bound
  obtain ⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩ := D.short_forms
  -- (B) enough forms: few translates nearly span the rows
  obtain ⟨-, -, t, ht, big⟩ := D.enough_forms
  -- the family of translates, and a basis extracted from it
  set Y : Set D.rows := Set.image2 (fun s φ => B s φ) (t : Set D.G) S with hYdef
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  -- the span of Y is the sum of the ranges of the translates (same simp calls as the original)
  have hspan : (⨆ s ∈ t, (D.projectedPoincare s).range) = span ℂ Y := by
    simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
    simp [hB, range_smul, q0.ne']
  have big' : (1 - 4 / D.b ^ 2) * D.rowDim ≤ (Module.finrank ℂ (span ℂ Y) : ℝ) := by
    first
      | (rw [← hspan]; exact big)
      | (rw [hspan] at big; exact big)
  -- every basis vector is in the family allowed by the index statement
  have hyY : ∀ j, y j ∈ Set.image2 (fun s φ => B s φ) (t : Set D.G) D.integralRamified :=
    fun j => Set.image2_subset_left hS (hy j)
  -- squared norm of each basis vector at every σ
  have hz : ∀ σ a, (D.Θ 1 (y a)).normSqAt σ ≤
      Real.exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget) := by
    intro σ a
    obtain ⟨s, _, φ, hφ, e⟩ := hy a
    have e' : B s φ = y a := e
    have h1 := size φ hφ s σ
    rw [e'] at h1
    exact h1
  refine ⟨_, y, i, big', ⟨(t.card : ℝ) * Module.finrank ℂ D.Column * D.budget, ?_, ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le
  · exact index t _ y hyY
  · intro σ
    exact covolumeSq_le (z := D.Θ 1 ∘ y) (σ := σ) (hz σ)

end RHClosure

assert_avoids RHClosure.own_exists_family_covolumeSq_le : Data.exists_family_covolumeSq_le star_inequality

#print axioms RHClosure.own_exists_family_covolumeSq_le

audit_external RHClosure.own_exists_family_covolumeSq_le
