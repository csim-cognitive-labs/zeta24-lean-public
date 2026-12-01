/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Harmonic

namespace RhGap

/-!
# Round 13 — audit algébrique Hardy–Cayley

Ce module formalise les identités algébriques sans lesquelles le stockage de
bord pourrait être pris à tort pour un verrou plus faible que la rigidité.
La partie fonctionnelle complète sur `L²(ℝ)` reste documentée au niveau papier.
-/

/-- Identité locale tête–queue : si `q=h/2-dh` et `Tq=h/2+dh`, la différence
 des carrés est exactement le flux `2*h*dh`. -/
theorem harmonic_head_tail_square_identity (h dh : ℝ) :
    (dh + h / 2) ^ 2 - (h / 2 - dh) ^ 2 = 2 * h * dh := by
  ring

/-- Le stockage `x|H(x)|²` d'un mode `H(x)~x^(σ-1)` porte le même exposant
 `2σ-1` que l'énergie locale du mode `Q(x)~x^σ`. -/
theorem boundary_mode_rate_identity (σ : ℝ) :
    1 + 2 * (σ - 1) = 2 * σ - 1 := by
  ring

/-- Le gain de Cayley et la perte de projection de bord sont réciproques. -/
theorem head_tail_gain_reciprocal (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (A / B) * (B / A) = 1 := by
  field_simp [hA, hB] <;> ring

/-- Défaut symétrique exact d'un gain positif et de son inverse. -/
theorem reciprocal_gain_defect (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    A / B + B / A - 2 = (A - B) ^ 2 / (A * B) := by
  field_simp [hA, hB] <;> ring

/-- Le défaut symétrique est non négatif pour deux normes carrées positives. -/
theorem reciprocal_gain_defect_nonneg (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 ≤ A / B + B / A - 2 := by
  rw [reciprocal_gain_defect A B (ne_of_gt hA) (ne_of_gt hB)]
  exact div_nonneg (sq_nonneg (A - B)) (le_of_lt (mul_pos hA hB))

/-- Pour les deux normes carrées de `ρ` et `1-ρ`, le numérateur du défaut
 symétrique est exactement `(2σ-1)²`. -/
theorem cayley_symmetric_defect_numerator (σ γ : ℝ) :
    ((σ ^ 2 + γ ^ 2) - ((σ - 1) ^ 2 + γ ^ 2)) ^ 2 = (2 * σ - 1) ^ 2 := by
  ring

end RhGap

#print axioms RhGap.harmonic_head_tail_square_identity
#print axioms RhGap.boundary_mode_rate_identity
#print axioms RhGap.head_tail_gain_reciprocal
#print axioms RhGap.reciprocal_gain_defect
#print axioms RhGap.reciprocal_gain_defect_nonneg
#print axioms RhGap.cayley_symmetric_defect_numerator
