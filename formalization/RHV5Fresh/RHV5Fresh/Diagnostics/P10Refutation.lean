/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.TowerOfTrueZero

/-!
# Diagnostic — l'énoncé actuel de P10 est réfuté pour tout passage consécutif

`thm_projectedLater_outside_previousCell` compare les incidences `k = 0` des
deux Tours (paire de contrôle `betaTContactState`, cf. `AuthenticContacts.lean`).
Or `logIncidence 0 = arctan(T/β)/T ∈ (0, π/(2T))` et un passage consécutif ne
diminue jamais la hauteur. L'incidence `0` du membre suivant est donc TOUJOURS
strictement à l'intérieur de la première maille du membre précédent.

Ce module ne contient aucun `sorry` et n'est PAS un consommateur de P10 : il
établit que P10, tel qu'écrit, n'est pas démontrable (il serait contradictoire
avec l'existence d'un seul passage consécutif).
-/

namespace RHV5Fresh

open RHV3Lean

/-- L'incidence d'origine d'une Tour propre est strictement dans `(0, π/(2T))`. -/
theorem thm_trueTower_logIncidence_zero_bounds (z : TUpperNonTrivialZetaZero) :
    0 < (trueTowerOf z).logIncidence 0 ∧
      (trueTowerOf z).logIncidence 0 < Real.pi / (2 * rZeroHeight z.1) := by
  have hT := thm_trueMember_height_positive z
  have hArg := div_pos hT (thm_zeroRadialPosition_positive z.1)
  have hlo := Real.arctan_pos.mpr hArg
  have hhi := Real.arctan_lt_pi_div_two (rZeroHeight z.1 / rZeroRadialPosition z.1)
  rw [(trueTowerOf z).logIncidence_eq, thm_trueTower_phase]
  simp only [Int.cast_zero, zero_mul, add_zero]
  constructor
  · exact div_pos hlo hT
  · have : Real.pi / (2 * rZeroHeight z.1) = (Real.pi / 2) / rZeroHeight z.1 := by ring
    rw [this]
    exact div_lt_div_of_pos_right hhi hT

/-- Un passage consécutif ne diminue jamais la hauteur (rigidité O7). -/
theorem thm_consecutive_height_le
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    rZeroHeight z.1 ≤ rZeroHeight w.1 := by
  have h := thm_zeroPairHeightGap_nonnegative hConsecutive.1
  unfold rZeroPairHeightGap at h
  linarith

/-- **RÉFUTATION.** Pour tout passage consécutif, l'énoncé de
`thm_projectedLater_outside_previousCell` est faux. -/
theorem thm_P10_statement_refuted
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    ¬ ((trueTowerOf w).logIncidence 0 >
        (trueTowerOf z).logIncidence 0 + (Real.pi / rZeroHeight z.1)) := by
  intro hP10
  have hTz := thm_trueMember_height_positive z
  have hTw := thm_trueMember_height_positive w
  have hle := thm_consecutive_height_le z w hConsecutive
  obtain ⟨hz0, _⟩ := thm_trueTower_logIncidence_zero_bounds z
  obtain ⟨_, hw1⟩ := thm_trueTower_logIncidence_zero_bounds w
  -- π/(2T_w) ≤ π/(2T_z) < π/T_z
  have h1 : Real.pi / (2 * rZeroHeight w.1) ≤ Real.pi / (2 * rZeroHeight z.1) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have h2 : Real.pi / (2 * rZeroHeight z.1) < Real.pi / rZeroHeight z.1 := by
    have : Real.pi / (2 * rZeroHeight z.1) = (Real.pi / rZeroHeight z.1) / 2 := by ring
    rw [this]
    have hpos := div_pos Real.pi_pos hTz
    linarith
  linarith

/-- Conséquence : si P10 était démontré, aucun passage consécutif ne pourrait
exister — la route terminale ne serait plus conditionnelle mais vide. -/
theorem thm_P10_implies_noConsecutivePassage
    (hP10 : ∀ z w : TUpperNonTrivialZetaZero, PZeroMembersConsecutive z.1 w.1 →
      (trueTowerOf w).logIncidence 0 >
        (trueTowerOf z).logIncidence 0 + (Real.pi / rZeroHeight z.1)) :
    ∀ z w : TUpperNonTrivialZetaZero, ¬ PZeroMembersConsecutive z.1 w.1 :=
  fun z w h => thm_P10_statement_refuted z w h (hP10 z w h)

end RHV5Fresh
