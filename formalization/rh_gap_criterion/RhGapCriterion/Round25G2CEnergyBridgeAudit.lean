/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CEnergyBridge

/-! # Axiom audit and contract checks — Round 25-G2C (M.45) stabilized canonical `T` energy -/

#print axioms RhGap.p_ge_add_two
#print axioms RhGap.energyTerm_eq_zero_of_snd_dominates
#print axioms RhGap.energyTerm_eq_zero_of_fst_dominates
#print axioms RhGap.VTkernel_succ_eq_of_dominates
#print axioms RhGap.VTkernel_eq_of_ge_horizon
#print axioms RhGap.canonicalTHorizon_dominates
#print axioms RhGap.canonicalTLocalEnergy_eq_VTkernel_of_ge_horizon
#print axioms RhGap.canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon
#print axioms RhGap.offlineOrbitEnergy_eq_weightedP5OrbitProjectionEnergy
#print axioms RhGap.weightedP5OrbitProjectionEnergy_eq_exp_growth

namespace RhGap

/-- Anti-vacuity: the horizon really depends on `U` (it is not a constant), witnessed by
two different real inputs giving two different horizons. -/
example : canonicalTHorizon 0 ≠ canonicalTHorizon 10 := by
  unfold canonicalTHorizon
  have h0 : Nat.ceil (Real.exp (0 : ℝ)) = 1 := by rw [Real.exp_zero]; norm_num
  have h10lb : (10 : ℝ) < Real.exp (10 : ℝ) := by
    have := Real.add_one_le_exp (10 : ℝ); linarith
  have h10 : 10 < Nat.ceil (Real.exp (10 : ℝ)) := Nat.lt_ceil.mpr h10lb
  rw [h0]; omega

/-- Anti-vacuity/contract example: `canonicalTEnergy` at `U = 0` really unfolds to a
genuine (nonzero-horizon) instance of `VTkernel aT`, not a vacuous `N = 0` sum. -/
example : canonicalTEnergy 0 = VTkernel aT (Real.exp 0) (canonicalTHorizon 0) := rfl

/-- Contract example: `weightedP5OrbitProjectionEnergy` really depends on `ρ`
(materially, via `offlineZeroAmplitude`), matching
`weightedP5OrbitProjectionEnergy_eq_exp_growth`. -/
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) (U : ℝ) :
    0 < weightedP5OrbitProjectionEnergy ρ hzero U := by
  rw [weightedP5OrbitProjectionEnergy_eq_exp_growth hzero U]
  have hA : offlineZeroAmplitude ρ ≠ 0 := offline_zero_mode_amplitude_ne_zero hzero hoff
  have hAnorm : 0 < ‖offlineZeroAmplitude ρ‖ := norm_pos_iff.mpr hA
  positivity

end RhGap
