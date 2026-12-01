/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Bridge.CellExit

/-!
# RHV5 State Separation — phase shifts and log gaps under equal height

This module studies the geometric consequences of two authentic tower states
at equal heights reading the same internal address.

Key results:
- Equal height ⇒ phase shift is bounded by π/2
- Same height + same rung ⇒ exact log-gap formula
- Same height + same rung ⇒ later state is inside earlier cell
- Same height + same rung ⇒ cell exit is impossible
-/

namespace RHV5Fresh

open RHV3Lean

/-- Two towers of equal height have phases differing by less than π/2. -/
theorem thm_sameHeight_phaseShift_lt_halfPi (z w : TUpperNonTrivialZetaZero)
    (_hH : rZeroHeight w.1 = rZeroHeight z.1) :
    |(trueTowerOf w).phase - (trueTowerOf z).phase| < Real.pi / 2 := by
  rw [thm_trueTower_phase, thm_trueTower_phase]
  have hz_arg : 0 < rZeroHeight z.1 / rZeroRadialPosition z.1 :=
    div_pos (thm_trueMember_height_positive z) (thm_zeroRadialPosition_positive z.1)
  have hw_arg : 0 < rZeroHeight w.1 / rZeroRadialPosition w.1 :=
    div_pos (thm_trueMember_height_positive w) (thm_zeroRadialPosition_positive w.1)
  have hlo_z := Real.arctan_pos.mpr hz_arg
  have hlo_w := Real.arctan_pos.mpr hw_arg
  have hhi_z := Real.arctan_lt_pi_div_two (rZeroHeight z.1 / rZeroRadialPosition z.1)
  have hhi_w := Real.arctan_lt_pi_div_two (rZeroHeight w.1 / rZeroRadialPosition w.1)
  -- Both phases are in (0, π/2), so their difference is in (-π/2, π/2)
  have h_bounds : -Real.pi / 2 < Real.arctan (rZeroHeight w.1 / rZeroRadialPosition w.1) -
      Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) ∧
      Real.arctan (rZeroHeight w.1 / rZeroRadialPosition w.1) -
      Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) < Real.pi / 2 := by
    constructor <;> linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Same height and same rung: exact log-gap between the later lower contact
    and the earlier upper contact. -/
theorem thm_sameRung_sameHeight_logGap {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (hR : PSameRung Sz Sw) :
    Real.log Sw.contactMinus - Real.log Sz.contactPlus =
      ((trueTowerOf w).phase - (trueTowerOf z).phase - Real.pi) / rZeroHeight z.1 := by
  have hT_ne : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  rw [thm_stateAddress_minus Sw, thm_stateAddress_plus Sz]
  rw [(trueTowerOf w).logIncidence_eq, (trueTowerOf z).logIncidence_eq]
  unfold PSameRung at hR
  rw [hR, hH]
  push_cast
  field_simp [hT_ne]
  ring

/-- Same height and same rung ⇒ the later state is still inside the earlier cell. -/
theorem thm_sameRung_sameHeight_insideCell {z w}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (hR : PSameRung Sz Sw) :
    Sw.contactMinus < Sz.contactPlus := by
  have hT_pos := thm_trueMember_height_positive z
  have h_gap := thm_sameRung_sameHeight_logGap Sz Sw hH hR
  have h_phase := thm_sameHeight_phaseShift_lt_halfPi z w hH
  -- Extract bounds from phase shift: phase_w - phase_z ∈ (-π/2, π/2)
  rw [abs_lt] at h_phase
  -- The numerator is strictly negative
  have h_numerator : (trueTowerOf w).phase - (trueTowerOf z).phase - Real.pi < 0 := by
    have : (trueTowerOf w).phase - (trueTowerOf z).phase < Real.pi / 2 := h_phase.2
    linarith [Real.pi_pos]
  -- Therefore: log Sw.contactMinus - log Sz.contactPlus < 0
  have h_log_diff : Real.log Sw.contactMinus - Real.log Sz.contactPlus < 0 := by
    rw [h_gap]
    exact div_neg_of_neg_of_pos h_numerator hT_pos
  -- Convert to the inequality needed for log_lt_log_iff
  have h_log_lt : Real.log Sw.contactMinus < Real.log Sz.contactPlus := by linarith
  -- Conclude with log monotonicity
  have h_iff := Real.log_lt_log_iff Sw.contactMinus_pos Sz.contactPlus_pos
  exact h_iff.mp h_log_lt

/-- Same height and same rung ⇒ cell exit is impossible. -/
theorem thm_sameHeightPair_cellExit_impossible {z w}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hH : rZeroHeight w.1 = rZeroHeight z.1) (hR : PSameRung Sz Sw) :
    ¬ PCellExit Sz Sw := by
  intro h_exit
  have h_inside := thm_sameRung_sameHeight_insideCell Sz Sw hH hR
  unfold PCellExit at h_exit
  exact absurd h_inside (not_lt.mpr h_exit.le)

end RHV5Fresh
