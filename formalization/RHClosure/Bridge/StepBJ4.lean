import Bridge.StepAY

/-!
# E510 (BJ4) : `finrank_rows_ne_zero` par notre propre dérivation

`own_ramifiedColumns_fill_rows` a été retiré après deux essais : voir `logs/E510BJ4_retires.txt`.

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E510_LA_LIMITE_LOCALE_COUCHE_2_LES_CINQ_ENTREES_DE_L_INEGALITE_ETOILE_20261205.md`.
-/

namespace RHClosure

section BJ4

open Filling Module Submodule

/-- **BJ4a.** Énoncé de `Data.finrank_rows_ne_zero`. Entrées directes laissées externes :
`Data.ramifiedColumns_fill_rows`, `Data.columnCoords` (nontrivialité), `Data.lt_of_hasLogBound`. -/
theorem own_finrank_rows_ne_zero {P} (D : Data P) : finrank ℂ D.rows ≠ 0 := by
  intro e
  -- (1) la propagation : le théorème de remplissage appliqué à c = 1 et F = ⊤
  obtain ⟨s, hs⟩ := D.ramifiedColumns_fill_rows 1 ⊤
  -- (2) F = ⊤ : l'image réciproque est tout, φ = 0 car les lignes sont de dimension 0
  have e' : finrank ℂ ↥(LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀)) = 0 := e
  have hT : finrank ℂ (⊤ : Submodule ℂ D.Column) = finrank ℂ D.Column := finrank_top ℂ D.Column
  simp only [Submodule.comap_top, finrank_top] at hs
  try erw [hT] at hs
  simp only [e', Nat.cast_zero, zero_div, add_zero] at hs
  -- (3) les colonnes sont non nulles
  have hc := (finrank_pos_iff (R := ℂ)).2 D.columnCoords.nontrivial
  have hcR : (0 : ℝ) < (finrank ℂ D.Column : ℝ) := by exact_mod_cast hc
  -- (4) b² > 2 par le calcul de grandeur logarithmique
  have hb2 : (2 : ℝ) < D.b ^ 2 := D.lt_of_hasLogBound
  have hbp : (0 : ℝ) < D.b ^ 2 := by linarith
  have hηpos : (0 : ℝ) < (D.b ^ 2)⁻¹ := inv_pos.2 hbp
  have hηB : (D.b ^ 2)⁻¹ * D.b ^ 2 = 1 := inv_mul_cancel₀ (ne_of_gt hbp)
  have hη : (D.b ^ 2)⁻¹ < 1 / 2 := by nlinarith [mul_pos hηpos (sub_pos.2 hb2)]
  -- (5) contradiction : C ≤ (1/2 + η) C avec C > 0 et 1/2 + η < 1
  nlinarith [mul_pos (sub_pos.2 hη) hcR]

end BJ4

end RHClosure

assert_avoids RHClosure.own_finrank_rows_ne_zero : Data.finrank_rows_ne_zero star_inequality

audit_external RHClosure.own_finrank_rows_ne_zero

#print axioms RHClosure.own_finrank_rows_ne_zero
