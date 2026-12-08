import Bridge.StepAY

/-!
# E510 (BJ3) : théorème C (formes entières longues) par notre propre dérivation

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E510_LA_LIMITE_LOCALE_COUCHE_2_LES_CINQ_ENTREES_DE_L_INEGALITE_ETOILE_20261205.md`.
`own_integral_forms_long` a l'énoncé de `Data.integral_forms_long` (New/Endgame/LongForms.lean), sans l'appeler :
la chaîne (famille ajustée, hauteurs multipliées, produit formel, positivité de la hauteur de `1`, comparaison
`b ≤ logB · budget`) est écrite ici ; restent externes `exists_isFitFamily`, `volume_iota_eq_prod_liftVolume`,
`heightLe_volume_ratio_sq`, `heightLe_volume_rows`, `HeightLe.nonneg` (et les lemmes de calcul `HeightLe.pow/mul/mono`,
`le_of_hasLogBound`).
-/

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

namespace RHClosure

/-- **BJ3.** Énoncé de `Data.integral_forms_long`. -/
theorem own_integral_forms_long {P} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * δ := by
  -- une famille de twists ajustée, et les volumes non nuls
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  obtain ⟨c, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  -- hauteur des rapports 𝔷(θ)/𝔷(1) et des rapports de carrés 𝔷(1)²/𝔷(θ)²
  have h1 := Data.heightLe_volume_rows i hn I hV o
  have h2 := Data.heightLe_volume_ratio_sq o
  -- le produit (𝔷θ/𝔷1)² · (𝔷1²/𝔷θ²) vaut 1 partout
  have e1 : ∀ ι, (D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist)) ^ 2 *
      (D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2) = 1 := by
    intro ι
    have a := (Z (θ ι)).1
    have b := (Z (1 : D.MFoldTwist)).1
    field_simp
  -- les hauteurs s'ajoutent ; la famille constante 1 a donc cette hauteur
  have h3 := (h1.pow 2).mul h2
  have h4 : HeightLe ((2 : ℕ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight)) (1 : PrimePadicIso → ℂ) := by
    refine h3.mono le_rfl (fun ι => le_of_eq ?_)
    first
      | (simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply]; rw [e1 ι]; simp)
      | (simp [Pi.mul_apply, Pi.pow_apply, e1 ι])
  -- positivité de la hauteur de 1 (formule du produit)
  have h5 : 0 ≤ ((2 : ℕ) : ℝ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := h4.nonneg
  have h6 : 0 ≤ 2 * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := by
    first | exact_mod_cast h5 | (push_cast at h5; linarith)
  -- comparaison d'échelles : b ≤ logB · budget
  have hb : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
  have hd : (D.rowDim : ℝ) * D.b ≤ D.rowDim * (D.logB * D.budget) :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  linarith

end RHClosure

assert_avoids RHClosure.own_integral_forms_long : Data.integral_forms_long star_inequality

#print axioms RHClosure.own_integral_forms_long

audit_external RHClosure.own_integral_forms_long
