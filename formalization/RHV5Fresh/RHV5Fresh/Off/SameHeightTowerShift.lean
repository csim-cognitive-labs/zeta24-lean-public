/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.PassageTravel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Déplacement exact entre deux Tours de même hauteur, barreau par barreau

Correction de portée (2026-09-19) : le maître mathématique §2 ne retenait que
`0 < φ(z) − φ(z*) < π/2`. La borne exacte est bien plus fine : les deux phases vivent dans
`(arctan T, π/2)` parce que `0 < β < 1`, donc

```
|φ(w) − φ(z)| < π/2 − arctan T = arctan(1/T) ≤ 1/T .
```

Au même barreau `k`, les contacts des deux Tours sont donc décalés en logarithme de moins de
`arctan(1/T)/T ≤ 1/T²`, soit moins de `1/(πT)` de la largeur `π/T` d'une cellule
(2,25 % à `T = 14,13`, cf. E64 §2). C'est l'énoncé universel derrière l'observation
« la différence entre les deux zéros ne permet pas aux contacts d'atteindre le premier
suivant » : un point `q` gagné par la cellule de `w` au barreau `k` sans être dans celle de
`z` vérifie `log q − log C⁺(z,k) < 1/T²` (fenêtre de gain), et symétriquement pour un point
perdu (fenêtre de perte). Aucun premier n'entre ici ; aucune définition, aucune `Prop`.
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. La phase d'un vrai membre est dans `(arctan T, π/2)` -/

theorem thm_phase_gt_arctan_height (z : TUpperNonTrivialZetaZero) :
    Real.arctan (rZeroHeight z.1) < (trueTowerOf z).phase := by
  rw [thm_trueTower_phase]
  apply Real.arctan_strictMono
  have hT := thm_trueMember_height_positive z
  have hb := thm_zeroRadialPosition_positive z.1
  have hb1 := thm_zeroRadialPosition_lt_one z.1
  rw [lt_div_iff₀ hb]
  nlinarith

theorem thm_phase_lt_halfPi (z : TUpperNonTrivialZetaZero) :
    (trueTowerOf z).phase < Real.pi / 2 := by
  rw [thm_trueTower_phase]
  exact Real.arctan_lt_pi_div_two _

/-! ## 2. Écart de phase à même hauteur : `< arctan(1/T) ≤ 1/T` -/

theorem thm_sameHeight_phaseShift_lt_arctan_inv (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    |(trueTowerOf w).phase - (trueTowerOf z).phase| < Real.arctan (rZeroHeight z.1)⁻¹ := by
  have hT := thm_trueMember_height_positive z
  rw [Real.arctan_inv_of_pos hT, abs_lt]
  have h1 := thm_phase_gt_arctan_height z
  have h2 := thm_phase_gt_arctan_height w
  have h3 := thm_phase_lt_halfPi z
  have h4 := thm_phase_lt_halfPi w
  rw [hH] at h2
  constructor <;> linarith

theorem thm_arctan_inv_le_inv {T : ℝ} (hT : 0 < T) : Real.arctan T⁻¹ ≤ T⁻¹ := by
  have h0 : 0 ≤ Real.arctan T⁻¹ := (Real.arctan_pos.mpr (inv_pos.mpr hT)).le
  have h1 : Real.arctan T⁻¹ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have := Real.le_tan h0 h1
  rwa [Real.tan_arctan] at this

theorem thm_sameHeight_phaseShift_lt_inv (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    |(trueTowerOf w).phase - (trueTowerOf z).phase| < (rZeroHeight z.1)⁻¹ :=
  lt_of_lt_of_le (thm_sameHeight_phaseShift_lt_arctan_inv z w hH)
    (thm_arctan_inv_le_inv (thm_trueMember_height_positive z))

/-! ## 3. Décalage logarithmique des contacts au même barreau -/

theorem thm_sameRung_logShift_plus (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k) =
      ((trueTowerOf w).phase - (trueTowerOf z).phase) / rZeroHeight z.1 := by
  have h := thm_sameHeight_crossDisplacement hH k k
  simpa using h

theorem thm_sameRung_logShift_minus (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    Real.log (contactMinusAt w k) - Real.log (contactMinusAt z k) =
      ((trueTowerOf w).phase - (trueTowerOf z).phase) / rZeroHeight z.1 := by
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  rw [thm_log_contactMinusAt, thm_log_contactMinusAt, hH]
  field_simp
  ring

/-- **Borne exacte** : au même barreau, `|log C⁺(w,k) − log C⁺(z,k)| < arctan(1/T)/T`. -/
theorem thm_sameRung_logShift_plus_lt (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k)| <
      Real.arctan (rZeroHeight z.1)⁻¹ / rZeroHeight z.1 := by
  have hT := thm_trueMember_height_positive z
  rw [thm_sameRung_logShift_plus z w hH k, abs_div, abs_of_pos hT]
  exact div_lt_div_of_pos_right (thm_sameHeight_phaseShift_lt_arctan_inv z w hH) hT

theorem thm_sameRung_logShift_minus_lt (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |Real.log (contactMinusAt w k) - Real.log (contactMinusAt z k)| <
      Real.arctan (rZeroHeight z.1)⁻¹ / rZeroHeight z.1 := by
  have hT := thm_trueMember_height_positive z
  rw [thm_sameRung_logShift_minus z w hH k, abs_div, abs_of_pos hT]
  exact div_lt_div_of_pos_right (thm_sameHeight_phaseShift_lt_arctan_inv z w hH) hT

/-- **Forme simple** : le décalage est `< 1/T²`. -/
theorem thm_sameRung_logShift_plus_lt_inv_sq (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k)| <
      1 / rZeroHeight z.1 ^ 2 := by
  have hT := thm_trueMember_height_positive z
  refine lt_of_lt_of_le (thm_sameRung_logShift_plus_lt z w hH k) ?_
  have := thm_arctan_inv_le_inv hT
  calc Real.arctan (rZeroHeight z.1)⁻¹ / rZeroHeight z.1
      ≤ (rZeroHeight z.1)⁻¹ / rZeroHeight z.1 := div_le_div_of_nonneg_right this hT.le
    _ = 1 / rZeroHeight z.1 ^ 2 := by field_simp

theorem thm_sameRung_logShift_minus_lt_inv_sq (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |Real.log (contactMinusAt w k) - Real.log (contactMinusAt z k)| <
      1 / rZeroHeight z.1 ^ 2 := by
  have hT := thm_trueMember_height_positive z
  refine lt_of_lt_of_le (thm_sameRung_logShift_minus_lt z w hH k) ?_
  have := thm_arctan_inv_le_inv hT
  calc Real.arctan (rZeroHeight z.1)⁻¹ / rZeroHeight z.1
      ≤ (rZeroHeight z.1)⁻¹ / rZeroHeight z.1 := div_le_div_of_nonneg_right this hT.le
    _ = 1 / rZeroHeight z.1 ^ 2 := by field_simp

/-- **Fraction de la largeur** : le décalage vaut moins de `1/(πT)` de la largeur `π/T`. -/
theorem thm_sameRung_logShift_lt_width_fraction (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    |Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k)| <
      (Real.pi / rZeroHeight z.1) * (1 / (Real.pi * rZeroHeight z.1)) := by
  have hT := thm_trueMember_height_positive z
  have hpi := Real.pi_pos
  refine lt_of_lt_of_eq (thm_sameRung_logShift_plus_lt_inv_sq z w hH k) ?_
  field_simp

/-! ## 4. Fenêtres de gain et de perte au même barreau -/

/-- **Fenêtre de gain** : un point `q` atteint par `C⁺(w,k)` mais pas par `C⁺(z,k)` est à
moins de `1/T²` (en logarithme) de `C⁺(z,k)`. Le contact de `w` ne peut donc pas
« atteindre » un point situé au-delà de cette fenêtre. -/
theorem thm_sameRung_gain_window (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) {q : ℝ}
    (hlo : contactPlusAt z k < q) (hhi : q ≤ contactPlusAt w k) :
    Real.log q - Real.log (contactPlusAt z k) < 1 / rZeroHeight z.1 ^ 2 := by
  have hz := thm_trueTower_incidence_positive z (k + 1)
  have hq : 0 < q := lt_trans hz hlo
  have h1 : Real.log q ≤ Real.log (contactPlusAt w k) := Real.log_le_log hq hhi
  have h2 := thm_sameRung_logShift_plus_lt_inv_sq z w hH k
  rw [abs_lt] at h2
  linarith [h2.2]

/-- **Fenêtre de perte** : un point `q` perdu par `C⁻(w,k)` (i.e. `q ≤ C⁻(w,k)`) alors
qu'il est au-dessus de `C⁻(z,k)` est à moins de `1/T²` de `C⁻(z,k)`. -/
theorem thm_sameRung_loss_window (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) {q : ℝ}
    (hlo : contactMinusAt z k < q) (hhi : q ≤ contactMinusAt w k) :
    Real.log q - Real.log (contactMinusAt z k) < 1 / rZeroHeight z.1 ^ 2 := by
  have hz := thm_trueTower_incidence_positive z k
  have hq : 0 < q := lt_trans hz hlo
  have h1 : Real.log q ≤ Real.log (contactMinusAt w k) := Real.log_le_log hq hhi
  have h2 := thm_sameRung_logShift_minus_lt_inv_sq z w hH k
  rw [abs_lt] at h2
  linarith [h2.2]

/-! ## 5. Persistance d'un point au même barreau hors des bandes de bord -/

/-- **Même barreau, même point** : un point `q` de la cellule `(C⁻(z,k), C⁺(z,k)]` situé à
plus de `1/T²` (en logarithme) de chacun des deux bords est aussi dans la cellule de `w` au
même barreau. Hors des deux bandes de bord d'épaisseur `1/T²`, la cellule de la seconde
Tour contient exactement les mêmes points que celle de la première (E64 §3). -/
theorem thm_sameRung_point_persists (z w : TUpperNonTrivialZetaZero)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) {q : ℝ} (hq : 0 < q)
    (hlo : Real.log (contactMinusAt z k) + 1 / rZeroHeight z.1 ^ 2 ≤ Real.log q)
    (hhi : Real.log q + 1 / rZeroHeight z.1 ^ 2 ≤ Real.log (contactPlusAt z k)) :
    contactMinusAt w k < q ∧ q ≤ contactPlusAt w k := by
  have hm := thm_sameRung_logShift_minus_lt_inv_sq z w hH k
  have hp := thm_sameRung_logShift_plus_lt_inv_sq z w hH k
  rw [abs_lt] at hm hp
  have hwm := thm_trueTower_incidence_positive w k
  have hwp := thm_trueTower_incidence_positive w (k + 1)
  constructor
  · have : Real.log (contactMinusAt w k) < Real.log q := by linarith [hm.2]
    exact (Real.log_lt_log_iff hwm hq).mp this
  · have : Real.log q ≤ Real.log (contactPlusAt w k) := by linarith [hp.1]
    exact (Real.log_le_log_iff hq hwp).mp this

end RHV5Fresh
