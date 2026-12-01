/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.AuthenticContacts

/-!
# RHV5 Tower State Address

Every authentic tower state sits on an integer rung of the tower. This module
establishes the tower address coordinate and its fundamental uniqueness property.

The key insight: the tangent law and consecutive width law uniquely determine
the state's position within the infinite tower family, identified by an integer
rung address.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Every authentic state sits on an integer rung of the tower. -/
theorem thm_state_hasTowerAddress {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    ∃ k : ℤ, Real.log S.contactMinus = (trueTowerOf z).logIncidence k := by
  let T := rZeroHeight z.1
  let β := rZeroRadialPosition z.1
  let x := T * Real.log S.contactMinus

  have hT_pos := thm_trueMember_height_positive z
  have hβ_pos := thm_zeroRadialPosition_positive z.1
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos

  -- From tangent_law: β * tan(T * log(contactMinus)) = T
  -- Therefore: tan(x) = T/β
  have hTan : Real.tan x = T / β := by
    change Real.tan (T * Real.log S.contactMinus) = T / β
    rw [eq_div_iff (ne_of_gt hβ_pos), mul_comm]
    exact S.tangent_law

  -- T/β is positive
  have hTanPos : 0 < T / β := div_pos hT_pos hβ_pos

  -- Let k be the nearest integer to x/π
  let k : ℤ := Int.floor (x / Real.pi + 1 / 2)

  -- Define y = x - k*π, which satisfies -π/2 ≤ y < π/2
  let y := x - ↑k * Real.pi

  -- tan(y) = tan(x) = T/β by π-periodicity of tan
  have hTan_y : Real.tan y = T / β := by
    change Real.tan (x - ↑k * Real.pi) = T / β
    rw [Real.tan_periodic.sub_int_mul_eq k]
    exact hTan

  have hpi := Real.pi_pos
  have hk_le : (k : ℝ) ≤ x / Real.pi + 1 / 2 := Int.floor_le _
  have hk_lt : x / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hscale : (x / Real.pi + 1 / 2) * Real.pi = x + Real.pi / 2 := by
    field_simp
  have hy_lo : -(Real.pi / 2) ≤ y := by
    change -(Real.pi / 2) ≤ x - ↑k * Real.pi
    have := mul_le_mul_of_nonneg_right hk_le hpi.le
    linarith
  have hy_hi : y < Real.pi / 2 := by
    change x - ↑k * Real.pi < Real.pi / 2
    have := mul_lt_mul_of_pos_right hk_lt hpi
    linarith

  -- y = -π/2 is excluded: there tan vanishes, but tan y = T/β > 0
  have hy_valid : -(Real.pi / 2) < y ∧ y < Real.pi / 2 := by
    refine ⟨?_, hy_hi⟩
    rcases lt_or_eq_of_le hy_lo with h | h
    · exact h
    · exfalso
      have hzero : Real.tan y = 0 := by
        rw [← h, Real.tan_neg, Real.tan_pi_div_two, neg_zero]
      rw [hTan_y] at hzero
      exact (ne_of_gt hTanPos) hzero

  -- In (-π/2, π/2), we have arctan(tan(y)) = y
  have hy_arctan : y = Real.arctan (Real.tan y) := by
    exact (Real.arctan_tan hy_valid.1 hy_valid.2).symm

  -- So y = arctan(T/β)
  have hy_val : y = Real.arctan (T / β) := by
    rw [hy_arctan, hTan_y]

  -- Therefore x = arctan(T/β) + k*π
  have hx : x = Real.arctan (T / β) + ↑k * Real.pi := by linarith [hy_val]

  -- Dividing by T: log(contactMinus) = (arctan(T/β) + k*π) / T
  have hLog : Real.log S.contactMinus = (Real.arctan (T / β) + ↑k * Real.pi) / T := by
    have h_eq : T * Real.log S.contactMinus = Real.arctan (T / β) + ↑k * Real.pi := hx
    -- From h_eq: T * log(...) = arctan(...) + k*π
    -- Divide by T: log(...) = (arctan(...) + k*π) / T
    have : Real.log S.contactMinus * T = Real.arctan (T / β) + ↑k * Real.pi := by
      rw [mul_comm]
      exact h_eq
    have : Real.log S.contactMinus = (Real.arctan (T / β) + ↑k * Real.pi) / T := by
      field_simp [hT_ne]
      exact this
    exact this

  use k
  rw [(trueTowerOf z).logIncidence_eq, thm_trueTower_phase]
  exact hLog

noncomputable def stateAddress {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℤ :=
  Classical.choose (thm_state_hasTowerAddress S)

theorem thm_stateAddress_minus {z} (S : TTrueHarmonicTowerState z) :
    Real.log S.contactMinus = (trueTowerOf z).logIncidence (stateAddress S) :=
  Classical.choose_spec (thm_state_hasTowerAddress S)

theorem thm_stateAddress_plus {z} (S : TTrueHarmonicTowerState z) :
    Real.log S.contactPlus = (trueTowerOf z).logIncidence (stateAddress S + 1) := by
  have h_minus := thm_stateAddress_minus S
  have h_consecutive := thm_trueTower_consecutive_width z (stateAddress S)

  -- Convert the incidence formula to logIncidence form
  have h_log_ring : (trueTowerOf z).logIncidence (stateAddress S + 1) -
      (trueTowerOf z).logIncidence (stateAddress S) = Real.pi / rZeroHeight z.1 := by
    have : Real.log ((trueTowerOf z).incidence (stateAddress S + 1)) -
        Real.log ((trueTowerOf z).incidence (stateAddress S)) =
        Real.pi / rZeroHeight z.1 := h_consecutive
    rw [(trueTowerOf z).incidence_eq, (trueTowerOf z).incidence_eq] at this
    simp only [Real.log_exp] at this
    exact this

  calc Real.log S.contactPlus
    = Real.log S.contactMinus + (Real.log S.contactPlus - Real.log S.contactMinus) := by ring
    _ = Real.log S.contactMinus + Real.pi / rZeroHeight z.1 := by rw [S.consecutive_width]
    _ = (trueTowerOf z).logIncidence (stateAddress S) + Real.pi / rZeroHeight z.1 := by rw [h_minus]
    _ = (trueTowerOf z).logIncidence (stateAddress S + 1) := by linarith [h_log_ring]

theorem thm_logIncidence_injective (z : TUpperNonTrivialZetaZero) {k l : ℤ}
    (h : (trueTowerOf z).logIncidence k = (trueTowerOf z).logIncidence l) : k = l := by
  have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero

  rw [(trueTowerOf z).logIncidence_eq, (trueTowerOf z).logIncidence_eq] at h
  -- h : (phase + k*π) / T = (phase + l*π) / T

  -- Multiply both sides by T to cancel the division
  have h_mult : (trueTowerOf z).phase + ↑k * Real.pi = (trueTowerOf z).phase + ↑l * Real.pi := by
    field_simp [hT] at h
    have : Real.pi * ↑l = ↑l * Real.pi := by ring
    rw [this] at h
    exact h

  -- Cancel phase: k*π = l*π
  have h_diff : (k : ℝ) * Real.pi = l * Real.pi := by linarith

  -- Divide by π: k = l
  have h_real : (k : ℝ) = l := by
    have := congr_arg (· / Real.pi) h_diff
    simp only [mul_div_assoc, div_self hπ, mul_one] at this
    exact this

  exact_mod_cast h_real

theorem thm_stateAddress_unique {z} (S : TTrueHarmonicTowerState z) (k : ℤ)
    (h : Real.log S.contactMinus = (trueTowerOf z).logIncidence k) : k = stateAddress S := by
  have h_addr := thm_stateAddress_minus S
  have eq : (trueTowerOf z).logIncidence k = (trueTowerOf z).logIncidence (stateAddress S) := by
    calc (trueTowerOf z).logIncidence k
      = Real.log S.contactMinus := h.symm
      _ = (trueTowerOf z).logIncidence (stateAddress S) := h_addr
  exact thm_logIncidence_injective z eq

theorem thm_baseContacts_address (z : TUpperNonTrivialZetaZero) :
    stateAddress (baseContacts z) = 0 := by
  have incidence_eq : (trueTowerOf z).incidence 0 = Real.exp ((trueTowerOf z).logIncidence 0) :=
    (trueTowerOf z).incidence_eq 0
  have h1 : Real.log ((baseContacts z).contactMinus) = Real.log ((trueTowerOf z).incidence 0) := by
    rw [thm_baseContactMinus_eq_incidence_zero]
    -- contactMinusAt z 0 = (trueTowerOf z).incidence 0 by definition
    rfl
  have h2 : Real.log ((trueTowerOf z).incidence 0) = Real.log (Real.exp ((trueTowerOf z).logIncidence 0)) := by
    rw [← incidence_eq]
  have h3 : Real.log (Real.exp ((trueTowerOf z).logIncidence 0)) = (trueTowerOf z).logIncidence 0 := by
    rw [Real.log_exp]
  have h_log : Real.log ((baseContacts z).contactMinus) = (trueTowerOf z).logIncidence 0 :=
    Eq.trans (Eq.trans h1 h2) h3
  have key := thm_stateAddress_unique (baseContacts z) 0 h_log
  exact key.symm

/-! ## État de Tour à une adresse explicite (coordonnée interne, aucun premier) -/

/-- État de Tour à une adresse explicite quelconque : T1 par largeur interne,
T2 par π-périodicité de `tan`. Aucun premier n'intervient. -/
noncomputable def towerStateAt (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    TTrueHarmonicTowerState z where
  contactMinus := contactMinusAt z k
  contactPlus := contactPlusAt z k
  contactMinus_pos := thm_contactMinusAt_positive z k
  contactPlus_pos := thm_contactPlusAt_positive z k
  ordered := thm_contactAt_ordered z k
  consecutive_width := thm_contactAt_consecutive_logWidth z k
  tangent_law := by
    have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt (thm_trueMember_height_positive z)
    have hβ : rZeroRadialPosition z.1 ≠ 0 := ne_of_gt (thm_zeroRadialPosition_positive z.1)
    unfold contactMinusAt
    rw [(trueTowerOf z).incidence_eq, Real.log_exp, (trueTowerOf z).logIncidence_eq,
      thm_trueTower_phase]
    have harg : rZeroHeight z.1 *
        ((Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) + (k : ℝ) * Real.pi) /
          rZeroHeight z.1) =
        Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) + (k : ℝ) * Real.pi := by
      field_simp
    rw [harg, (Real.tan_periodic.int_mul k) _, Real.tan_arctan]
    field_simp

theorem thm_towerStateAt_address (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    stateAddress (towerStateAt z k) = k := by
  symm
  apply thm_stateAddress_unique
  change Real.log (contactMinusAt z k) = _
  unfold contactMinusAt
  rw [(trueTowerOf z).incidence_eq, Real.log_exp]

end RHV5Fresh
