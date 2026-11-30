/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.StateSeparation

/-!
# Jonction de même hauteur

Port RHV5, sur les états authentiques, du fait RHV2 `thm_succession_forces_same_member` :
deux membres de même hauteur dont les états sont exactement joints (le contact inférieur
du second égale le contact supérieur du premier) sont le même membre. Aucune hypothèse.
La phase des deux Tours diffère de moins d'un demi-barreau, donc une jonction exacte
force l'égalité des phases, donc des positions radiales.
-/

namespace RHV5Fresh
open RHV3Lean

/-- Même hauteur et même phase ⇒ même membre. -/
theorem thm_sameHeight_samePhase_same_member {z w : TUpperNonTrivialZetaZero}
    (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hφ : (trueTowerOf w).phase = (trueTowerOf z).phase) : z = w := by
  rw [thm_trueTower_phase, thm_trueTower_phase, hH] at hφ
  have hT := thm_trueMember_height_positive z
  have hβz := thm_zeroRadialPosition_positive z.1
  have hβw := thm_zeroRadialPosition_positive w.1
  have hdiv := Real.arctan_inj.mp hφ
  have hβ : rZeroRadialPosition w.1 = rZeroRadialPosition z.1 := by
    have := (div_eq_div_iff hβw.ne' hβz.ne').mp hdiv
    exact (mul_left_cancel₀ hT.ne' this).symm
  apply Subtype.ext; apply Subtype.ext; apply Complex.ext
  · exact hβ.symm
  · exact hH.symm

/-- Deux membres de même hauteur dont les états authentiques sont exactement joints
sont le même membre. -/
theorem thm_sameHeight_junction_forces_same_member {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hJoin : Sw.contactMinus = Sz.contactPlus) : z = w := by
  have hT := thm_trueMember_height_positive z
  have hlog : Real.log Sw.contactMinus = Real.log Sz.contactPlus := by rw [hJoin]
  rw [thm_stateAddress_minus Sw, thm_stateAddress_plus Sz, (trueTowerOf w).logIncidence_eq,
    (trueTowerOf z).logIncidence_eq, hH] at hlog
  have hnum : (trueTowerOf w).phase + (stateAddress Sw : ℝ) * Real.pi =
      (trueTowerOf z).phase + ((stateAddress Sz + 1 : ℤ) : ℝ) * Real.pi :=
    (div_left_inj' hT.ne').mp hlog
  have hφ := thm_sameHeight_phaseShift_lt_halfPi z w hH
  rw [abs_lt] at hφ
  set m : ℤ := stateAddress Sz + 1 - stateAddress Sw with hm
  have hdiff : (trueTowerOf w).phase - (trueTowerOf z).phase = (m : ℝ) * Real.pi := by
    rw [hm]; push_cast; push_cast at hnum; linarith
  have hpi := Real.pi_pos
  have hlo : (-1 : ℝ) / 2 < (m : ℝ) := by
    by_contra h; push_neg at h; nlinarith [hφ.1, hdiff]
  have hhi : (m : ℝ) < 1 / 2 := by
    by_contra h; push_neg at h; nlinarith [hφ.2, hdiff]
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by
      by_contra h; push_neg at h
      have : (m : ℝ) ≤ -1 := by exact_mod_cast h
      linarith
    have h2 : m < 1 := by
      by_contra h; push_neg at h
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      linarith
    omega
  have hφeq : (trueTowerOf w).phase = (trueTowerOf z).phase := by
    rw [hm0] at hdiff; push_cast at hdiff; linarith
  exact thm_sameHeight_samePhase_same_member hH hφeq

/-- Contraposée : deux membres distincts de même hauteur ne sont jamais joints. -/
theorem thm_sameHeight_distinct_noJunction {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (hne : z ≠ w) :
    Sw.contactMinus ≠ Sz.contactPlus :=
  fun h => hne (thm_sameHeight_junction_forces_same_member Sz Sw hH h)

end RHV5Fresh
