/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26ADiscreteMellinBridge
import RhGapCriterion.Round25G2CNormalizedWindowEnergy

/-!
# Tour 26-A (M.55) — pont corrigé discret → continu, poids exacts M.49

Mission M.55. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.1 (as corrected) is the
mathematical authority for the scope of this file.
-/

noncomputable section

namespace RhGap

open MeasureTheory Real Finset

/-! ## 1. General two-scale ramp-difference identity -/

/-- General identity: for `a ≤ b` and `X1 ≤ X2`, the difference of two nested "clipped
ramp" values is exactly the clipped length of `[a,b] ∩ [X1,X2]`. -/
theorem min_sub_min_two_scale (a b X1 X2 : ℝ) (hab : a ≤ b) (hX : X1 ≤ X2) :
    (min b X2 - min a X2) - (min b X1 - min a X1)
      = max 0 (min b X2 - max a X1) := by
  rcases le_total a X1 with h1 | h1 <;>
  rcases le_total b X1 with h2 | h2 <;>
  rcases le_total a X2 with h3 | h3 <;>
  rcases le_total b X2 with h4 | h4 <;>
  simp_all <;>
  linarith

/-! ## 2. `gramWindowWeight 2 (U + log 2)` is the exact prime-gap window length -/

/-- **`gramWindowWeight_two_shift_eq_prime_gap_window_length` (mission §2).** With
`V = U + log 2` and `X = exp U`, `gramWindowWeight 2 V j` is exactly the length of
`[p(j+1), p(j+2)] ∩ [X, 2X]` (as a clipped-at-zero interval-intersection length; the
right endpoint `2X` uses `≤`, the left endpoint `X` uses `≤` on the `p(j+1)` side via
`max`, so this is the length up to the measure-zero boundary convention at `X`). -/
theorem gramWindowWeight_two_shift_eq_prime_gap_window_length (U : ℝ) (j : ℕ) :
    gramWindowWeight 2 (U + Real.log 2) j
      = max 0 (min (p (j + 2) : ℝ) (2 * Real.exp U) - max (p (j + 1) : ℝ) (Real.exp U)) := by
  have hV1 : Real.exp (U + Real.log 2) = 2 * Real.exp U := (mellin_window_upper_eq_M49 U).symm
  have hV2 : Real.exp (U + Real.log 2) / 2 = Real.exp U := (mellin_window_lower_eq_M49 U).symm
  unfold gramWindowWeight gramWeight
  rw [hV2, hV1]
  have hab : (p (j + 1) : ℝ) ≤ (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 2)
  have hX : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  exact min_sub_min_two_scale (p (j + 1) : ℝ) (p (j + 2) : ℝ) (Real.exp U) (2 * Real.exp U) hab hX

/-! ## 3. Quadratic (no `g²`/`g³`) local bound via `correctedTAtPrime` and `aT` -/

/-- **`thetaErrorReal_sq_le_corrected_sq_add_aT_sq` (mission §3).** For `t` in the piece of
the gap `[p k, p (k+1))` that lies below the window's right edge `2 exp U`, the θ-error
squared is bounded purely by `correctedTAtPrime k`, `aT k`, and the explicit constant
`U + log 2` — no `g k` (and in particular no `g k ^ 2` or `g k ^ 3`) appears in the bound. -/
theorem thetaErrorReal_sq_le_corrected_sq_add_aT_sq {k : ℕ} (hk : 1 ≤ k) {U t : ℝ}
    (ht1 : (p k : ℝ) ≤ t) (ht2 : t < (p (k + 1) : ℝ)) (htU : t < 2 * Real.exp U) :
    (thetaErrorReal t) ^ 2
      ≤ 2 * (correctedTAtPrime k) ^ 2 + 4 * (aT k) ^ 2 + 4 * (U + Real.log 2) ^ 2 := by
  have haff : thetaErrorReal t = (t - (p k : ℝ)) + correctedTAtPrime k :=
    thetaErrorReal_between_primes hk ht1 ht2
  have hu_nonneg : 0 ≤ t - (p k : ℝ) := by linarith
  have hgeq := gReal_eq k
  have hu_le_g : t - (p k : ℝ) ≤ (g k : ℝ) := by linarith [ht2.le, hgeq]
  have hpk_pos : (0 : ℝ) < (p k : ℝ) := by have := two_le_p_real k; linarith
  have hpk_lt_expV : (p k : ℝ) < Real.exp (U + Real.log 2) := by
    rw [← mellin_window_upper_eq_M49]
    exact lt_of_le_of_lt ht1 htU
  have hlog_lt : Real.log (p k) < U + Real.log 2 := by
    have h := Real.log_lt_log hpk_pos hpk_lt_expV
    rwa [Real.log_exp] at h
  have hg_eq : (g k : ℝ) = aT k + Real.log (p k) := by unfold aT; ring
  have hu_le_aTV : t - (p k : ℝ) ≤ aT k + (U + Real.log 2) := by
    rw [hg_eq] at hu_le_g
    linarith
  have hu_sq : (t - (p k : ℝ)) ^ 2 ≤ 2 * (aT k) ^ 2 + 2 * (U + Real.log 2) ^ 2 := by
    have hnn : 0 ≤ aT k + (U + Real.log 2) := le_trans hu_nonneg hu_le_aTV
    have h1 : (t - (p k : ℝ)) ^ 2 ≤ (aT k + (U + Real.log 2)) ^ 2 := by
      nlinarith [hu_nonneg, hu_le_aTV, hnn]
    have h2 := sq_add_le_two_mul_add_two_mul (aT k) (U + Real.log 2)
    linarith
  rw [haff]
  have h3 := sq_add_le_two_mul_add_two_mul (t - (p k : ℝ)) (correctedTAtPrime k)
  nlinarith [hu_sq, h3]

/-! ## 4. Canonical local energy of the `aT` innovation, M.49 weights -/

/-- **`normalizedATWindowEnergy` (mission §4).** The local window energy of the exact
canonical innovation `aT`, using the SAME M.49 Gram window weights `gramWindowWeight` and
the same `exp(-2U)` normalization as `normalizedRWindowEnergy` / `normalizedCorrectedSampleEnergy`
— not a new channel, only the innovation's own local energy under the acquired weights. -/
noncomputable def normalizedATWindowEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U) *
    ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (aT (j + 1)) ^ 2

theorem normalizedATWindowEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    0 ≤ normalizedATWindowEnergy r U := by
  unfold normalizedATWindowEnergy
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (gramWindowWeight_nonneg hr U j) (sq_nonneg _)

/-! ## 5. Window-clamped breakpoints and the corrected terminal bridge -/

/-- **Window breakpoint**: the prime height `p (i+1)`, clamped into `[exp U, 2 exp U]`. -/
noncomputable def windowBreak (U : ℝ) (i : ℕ) : ℝ :=
  max (Real.exp U) (min (p (i + 1) : ℝ) (2 * Real.exp U))

/-- General clamp-difference identity, the "clamp" analogue of `min_sub_min_two_scale`. -/
theorem max_min_clamp_diff (a1 a2 X1 X2 : ℝ) (hle : a1 ≤ a2) (hX : X1 ≤ X2) :
    max X1 (min a2 X2) - max X1 (min a1 X2) = max 0 (min a2 X2 - max a1 X1) := by
  rcases le_total a1 X1 with h1 | h1 <;>
  rcases le_total a2 X1 with h2 | h2 <;>
  rcases le_total a1 X2 with h3 | h3 <;>
  rcases le_total a2 X2 with h4 | h4 <;>
  simp_all <;>
  linarith

/-- If the clamp of `a2` strictly exceeds the clamp of `a1` (both into `[X1,X2]`), then `a1`
is already at or below its own clamped value, and `a2`'s clamp is at or below `a2` itself —
i.e. the nondegenerate clamped breakpoints stay inside `[a1,a2]`. -/
theorem clamp_diff_pos_bounds (a1 a2 X1 X2 : ℝ) (_hle : a1 ≤ a2) (hX : X1 ≤ X2)
    (hlt : max X1 (min a1 X2) < max X1 (min a2 X2)) :
    a1 ≤ max X1 (min a1 X2) ∧ max X1 (min a2 X2) ≤ a2 := by
  rcases le_total a1 X1 with h1 | h1 <;>
  rcases le_total a2 X1 with h2 | h2 <;>
  rcases le_total a1 X2 with h3 | h3 <;>
  rcases le_total a2 X2 with h4 | h4 <;>
  simp_all <;> (try constructor) <;> linarith

/-- **Adjacent breakpoint difference is exactly the M.49 window weight.** -/
theorem windowBreak_diff_eq_gramWindowWeight (U : ℝ) (i : ℕ) :
    windowBreak U (i + 1) - windowBreak U i = gramWindowWeight 2 (U + Real.log 2) i := by
  unfold windowBreak
  have hle : (p (i + 1) : ℝ) ≤ (p (i + 1 + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : i + 1 ≤ i + 1 + 1)
  have hX : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  rw [max_min_clamp_diff (p (i + 1) : ℝ) (p (i + 1 + 1) : ℝ) (Real.exp U) (2 * Real.exp U) hle hX]
  rw [gramWindowWeight_two_shift_eq_prime_gap_window_length]

/-- **Nonnegative step**: consecutive breakpoints are nondecreasing. -/
theorem windowBreak_step_nonneg (U : ℝ) (i : ℕ) : windowBreak U i ≤ windowBreak U (i + 1) := by
  have h := windowBreak_diff_eq_gramWindowWeight U i
  have hnn : 0 ≤ gramWindowWeight 2 (U + Real.log 2) i := gramWindowWeight_nonneg (by norm_num) _ i
  linarith

/-- **Left endpoint of the breakpoint chain is the window's left edge.** -/
theorem windowBreak_zero_eq {U : ℝ} (hU : Real.log 3 ≤ U) : windowBreak U 0 = Real.exp U := by
  unfold windowBreak
  have heU3 : (3 : ℝ) ≤ Real.exp U := by
    have hmono := Real.exp_le_exp.mpr hU
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 3)] at hmono
  have hp1 : (p (0 + 1) : ℝ) = 3 := by exact_mod_cast p_one
  rw [hp1]
  have h1 : min (3:ℝ) (2 * Real.exp U) = 3 := by
    apply min_eq_left; linarith
  rw [h1]
  exact max_eq_left heU3

/-- **Right endpoint of the breakpoint chain, at the M.49 horizon of `U + log 2`, is the
window's right edge.** -/
theorem windowBreak_horizon_eq (U : ℝ) :
    windowBreak U (canonicalTHorizon (U + Real.log 2)) = 2 * Real.exp U := by
  unfold windowBreak
  have hdom := canonicalTHorizon_dominates (U + Real.log 2)
  rw [← mellin_window_upper_eq_M49] at hdom
  have h1 : min (p (canonicalTHorizon (U + Real.log 2) + 1) : ℝ) (2 * Real.exp U) = 2 * Real.exp U :=
    min_eq_right hdom
  rw [h1]
  have hX : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  exact max_eq_right hX

theorem windowBreak_ge (U : ℝ) (i : ℕ) : Real.exp U ≤ windowBreak U i := le_max_left _ _

theorem windowBreak_le_two (U : ℝ) (i : ℕ) : windowBreak U i ≤ 2 * Real.exp U := by
  unfold windowBreak
  apply max_le
  · nlinarith [Real.exp_pos U]
  · exact min_le_right _ _

/-- **Integrability of the θ-Mellin energy density on each window-clamped piece.** -/
theorem windowBreak_intervalIntegrable (U : ℝ) (i : ℕ) :
    IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2) MeasureTheory.volume
      (windowBreak U i) (windowBreak U (i + 1)) := by
  rcases eq_or_lt_of_le (windowBreak_step_nonneg U i) with heq | hlt
  · rw [← heq]
  · have hgap := thetaLocalEnergy_prime_gap_intervalIntegrable (m := i + 1) (by omega)
    have hle : (p (i + 1) : ℝ) ≤ (p (i + 1 + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : i + 1 ≤ i + 1 + 1)
    have hX : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
    have hbounds := clamp_diff_pos_bounds (p (i + 1) : ℝ) (p (i + 1 + 1) : ℝ)
      (Real.exp U) (2 * Real.exp U) hle hX hlt
    apply hgap.mono_set
    rw [Set.uIcc_of_le (windowBreak_step_nonneg U i), Set.uIcc_of_le hle]
    exact Set.Icc_subset_Icc hbounds.1 hbounds.2

/-- **Local energy bound on a single window-clamped piece**, purely in terms of
`correctedTAtPrime (i+1)`, `aT (i+1)`, and the M.49 window weight `gramWindowWeight` — no
`g`-dependence, and the weight is exactly the length of the piece (§2). -/
theorem windowPiece_energy_le (U : ℝ) (i : ℕ) :
    (∫ t in (windowBreak U i)..(windowBreak U (i + 1)), (thetaErrorReal t) ^ 2 / t ^ 2)
      ≤ gramWindowWeight 2 (U + Real.log 2) i
          * (2 * (correctedTAtPrime (i + 1)) ^ 2 + 4 * (aT (i + 1)) ^ 2
              + 4 * (U + Real.log 2) ^ 2)
          / (Real.exp U) ^ 2 := by
  rcases eq_or_lt_of_le (windowBreak_step_nonneg U i) with heq | hlt
  · rw [← heq, intervalIntegral.integral_same]
    have h0 := windowBreak_diff_eq_gramWindowWeight U i
    rw [← heq] at h0
    have : gramWindowWeight 2 (U + Real.log 2) i = 0 := by linarith
    rw [this]
    positivity
  · set a : ℝ := windowBreak U i with ha
    set b : ℝ := windowBreak U (i + 1) with hb
    have hab : a ≤ b := hlt.le
    have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
        MeasureTheory.volume a b := windowBreak_intervalIntegrable U i
    have hXpos : (0 : ℝ) < Real.exp U := Real.exp_pos U
    have hle_gap : (p (i + 1) : ℝ) ≤ (p (i + 1 + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : i + 1 ≤ i + 1 + 1)
    have hXle : Real.exp U ≤ 2 * Real.exp U := by nlinarith
    have hbounds := clamp_diff_pos_bounds (p (i + 1) : ℝ) (p (i + 1 + 1) : ℝ)
      (Real.exp U) (2 * Real.exp U) hle_gap hXle hlt
    set C : ℝ := 2 * (correctedTAtPrime (i + 1)) ^ 2 + 4 * (aT (i + 1)) ^ 2
        + 4 * (U + Real.log 2) ^ 2 with hCdef
    have hIg : IntervalIntegrable (fun _ : ℝ => C / (Real.exp U) ^ 2)
        MeasureTheory.volume a b := intervalIntegrable_const
    have hCnn : 0 ≤ C := by
      have h1 := sq_nonneg (correctedTAtPrime (i + 1))
      have h2 := sq_nonneg (aT (i + 1))
      have h3 := sq_nonneg (U + Real.log 2)
      rw [hCdef]; positivity
    have hpt : ∀ t ∈ Set.Ioo a b, (thetaErrorReal t) ^ 2 / t ^ 2 ≤ C / (Real.exp U) ^ 2 := by
      intro t ht
      have ht1 : a ≤ t := ht.1.le
      have ht2 : t < b := ht.2
      have htp1 : (p (i + 1) : ℝ) ≤ t := le_trans hbounds.1 ht1
      have htp2 : t < (p (i + 1 + 1) : ℝ) := lt_of_lt_of_le ht2 hbounds.2
      have htX : Real.exp U ≤ t := le_trans (windowBreak_ge U i) ht1
      have htU : t < 2 * Real.exp U := lt_of_lt_of_le ht2 (windowBreak_le_two U (i + 1))
      have hsq := thetaErrorReal_sq_le_corrected_sq_add_aT_sq
        (k := i + 1) (by omega) htp1 htp2 htU
      have htXpos : (0 : ℝ) < t := lt_of_lt_of_le hXpos htX
      have ht2sq : (Real.exp U) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hXpos.le htX 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (thetaErrorReal t) ^ 2 * (Real.exp U) ^ 2
          ≤ C * (Real.exp U) ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ ≤ C * t ^ 2 := mul_le_mul_of_nonneg_left ht2sq hCnn
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIf hIg hpt
    rw [intervalIntegral.integral_const] at hmono
    have hdiff : b - a = gramWindowWeight 2 (U + Real.log 2) i := by
      rw [ha, hb]; exact windowBreak_diff_eq_gramWindowWeight U i
    calc (∫ t in a..b, (thetaErrorReal t) ^ 2 / t ^ 2)
        ≤ (b - a) • (C / (Real.exp U) ^ 2) := hmono
      _ = gramWindowWeight 2 (U + Real.log 2) i * (C / (Real.exp U) ^ 2) := by
          rw [smul_eq_mul, hdiff]
      _ = gramWindowWeight 2 (U + Real.log 2) i * C / (Real.exp U) ^ 2 := by ring

/-! ## 6. Corrected terminal 26-A bridge -/

/-- **`thetaMellinLocalEnergy_le_M49_discrete_energy` (mission §5 terminal).** The
continuous θ-Mellin local energy is bounded, with explicit constants, by the M.49
normalized corrected-sample energy, the (new, §4) normalized `aT`-innovation window
energy, and an explicit subexponential correction — no `g²`/`g³` term anywhere. -/
theorem thetaMellinLocalEnergy_le_M49_discrete_energy {U : ℝ} (hU : Real.log 3 ≤ U) :
    thetaMellinLocalEnergy U
      ≤ 8 * normalizedCorrectedSampleEnergy 2 (U + Real.log 2)
        + 16 * normalizedATWindowEnergy 2 (U + Real.log 2)
        + 8 * (U + Real.log 2) ^ 2 * Real.exp (-U) := by
  set V : ℝ := U + Real.log 2 with hVdef
  set N : ℕ := canonicalTHorizon V with hNdef
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t => (thetaErrorReal t) ^ 2 / t ^ 2) (a := windowBreak U) (n := N)
      (fun i _ => windowBreak_intervalIntegrable U i)
  rw [windowBreak_zero_eq hU] at hsum
  have hbrN : windowBreak U N = 2 * Real.exp U := windowBreak_horizon_eq U
  rw [hbrN] at hsum
  have hterm : ∀ i ∈ Finset.range N,
      (∫ t in (windowBreak U i)..(windowBreak U (i + 1)), (thetaErrorReal t) ^ 2 / t ^ 2)
        ≤ gramWindowWeight 2 V i
            * (2 * (correctedTAtPrime (i + 1)) ^ 2 + 4 * (aT (i + 1)) ^ 2 + 4 * V ^ 2)
            / (Real.exp U) ^ 2 :=
    fun i _ => windowPiece_energy_le U i
  have hboundsum := Finset.sum_le_sum hterm
  rw [hsum] at hboundsum
  have hthetaeq : (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2)
      = thetaMellinLocalEnergy U := rfl
  rw [hthetaeq] at hboundsum
  set S1 : ℝ := ∑ i ∈ Finset.range N, gramWindowWeight 2 V i * (correctedTAtPrime (i + 1)) ^ 2
    with hS1def
  set S2 : ℝ := ∑ i ∈ Finset.range N, gramWindowWeight 2 V i * (aT (i + 1)) ^ 2 with hS2def
  set S3 : ℝ := ∑ i ∈ Finset.range N, gramWindowWeight 2 V i with hS3def
  have hsplit : ∑ i ∈ Finset.range N,
      gramWindowWeight 2 V i
        * (2 * (correctedTAtPrime (i + 1)) ^ 2 + 4 * (aT (i + 1)) ^ 2 + 4 * V ^ 2)
        / (Real.exp U) ^ 2
      = (2 * S1 + 4 * S2 + 4 * V ^ 2 * S3) / (Real.exp U) ^ 2 := by
    rw [← Finset.sum_div]
    congr 1
    have hterm2 : ∀ i ∈ Finset.range N,
        gramWindowWeight 2 V i
          * (2 * (correctedTAtPrime (i + 1)) ^ 2 + 4 * (aT (i + 1)) ^ 2 + 4 * V ^ 2)
        = 2 * (gramWindowWeight 2 V i * (correctedTAtPrime (i + 1)) ^ 2)
            + 4 * (gramWindowWeight 2 V i * (aT (i + 1)) ^ 2)
            + 4 * V ^ 2 * gramWindowWeight 2 V i := fun i _ => by ring
    rw [Finset.sum_congr rfl hterm2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [hsplit] at hboundsum
  have hVexp : Real.exp V = 2 * Real.exp U := (mellin_window_upper_eq_M49 U).symm
  have hexp2V : Real.exp (2 * V) = 4 * Real.exp U ^ 2 := by
    have h1 : Real.exp (2 * V) = Real.exp V * Real.exp V := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, hVexp]; ring
  have hzero : (2 : ℝ) * V + -2 * V = 0 := by ring
  have hS1eq : S1 = Real.exp (2 * V) * normalizedCorrectedSampleEnergy 2 V := by
    rw [hS1def]
    unfold normalizedCorrectedSampleEnergy
    rw [← hNdef, ← mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, one_mul]
  have hS2eq : S2 = Real.exp (2 * V) * normalizedATWindowEnergy 2 V := by
    rw [hS2def]
    unfold normalizedATWindowEnergy
    rw [← hNdef, ← mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, one_mul]
  have hS3le : S3 ≤ Real.exp V := gramWindowWeight_sum_le_exp (by norm_num) V
  have hXpos : (0 : ℝ) < Real.exp U := Real.exp_pos U
  have hVsq_nonneg : (0 : ℝ) ≤ V ^ 2 := sq_nonneg V
  have hfinal : (2 * S1 + 4 * S2 + 4 * V ^ 2 * S3) / (Real.exp U) ^ 2
      ≤ 8 * normalizedCorrectedSampleEnergy 2 V
        + 16 * normalizedATWindowEnergy 2 V
        + 8 * V ^ 2 * Real.exp (-U) := by
    rw [hS1eq, hS2eq]
    rw [div_le_iff₀ (by positivity)]
    have hstep : 2 * (Real.exp (2 * V) * normalizedCorrectedSampleEnergy 2 V)
        + 4 * (Real.exp (2 * V) * normalizedATWindowEnergy 2 V) + 4 * V ^ 2 * S3
        ≤ 2 * (Real.exp (2 * V) * normalizedCorrectedSampleEnergy 2 V)
            + 4 * (Real.exp (2 * V) * normalizedATWindowEnergy 2 V) + 4 * V ^ 2 * Real.exp V := by
      have := mul_le_mul_of_nonneg_left hS3le (by positivity : (0:ℝ) ≤ 4 * V ^ 2)
      linarith
    have hrhs_eq : (8 * normalizedCorrectedSampleEnergy 2 V
          + 16 * normalizedATWindowEnergy 2 V + 8 * V ^ 2 * Real.exp (-U))
        * (Real.exp U) ^ 2
        = 2 * (Real.exp (2 * V) * normalizedCorrectedSampleEnergy 2 V)
            + 4 * (Real.exp (2 * V) * normalizedATWindowEnergy 2 V)
            + 4 * V ^ 2 * Real.exp V := by
      rw [hexp2V]
      have hexpUV : Real.exp V * (Real.exp U) ^ 2 = Real.exp U ^ 2 * (2 * Real.exp U) := by
        rw [hVexp]; ring
      have hexpUneg : Real.exp (-U) * Real.exp U ^ 2 = Real.exp U := by
        have : Real.exp (-U) * Real.exp U = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [this]
      nlinarith [hexpUV, hexpUneg]
    linarith [hstep, hrhs_eq]
  linarith [hboundsum, hfinal]

/-! ## 7. Composition: `R`- and `aT`-window subexponentiality imply `thetaMellinLocalEnergy` -/

/-- Generic closure: `Subexponential` is preserved under a nonnegative-coefficient pointwise
upper bound by (up to) four subexponential functions. -/
theorem subexponential_of_le_sum_subexponential
    (F G1 G2 G3 G4 : ℝ → ℝ) (c1 c2 c3 c4 : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hF : ∀ u ≥ 0, F u ≤ c1 * G1 u + c2 * G2 u + c3 * G3 u + c4 * G4 u)
    (h1 : Subexponential G1) (h2 : Subexponential G2)
    (h3 : Subexponential G3) (h4 : Subexponential G4) :
    Subexponential F := by
  intro ε hε
  obtain ⟨C1, hC1, hb1⟩ := h1 ε hε
  obtain ⟨C2, hC2, hb2⟩ := h2 ε hε
  obtain ⟨C3, hC3, hb3⟩ := h3 ε hε
  obtain ⟨C4, hC4, hb4⟩ := h4 ε hε
  refine ⟨c1 * C1 + c2 * C2 + c3 * C3 + c4 * C4, by positivity, ?_⟩
  intro u hu
  have e1 := mul_le_mul_of_nonneg_left (hb1 u hu) hc1.le
  have e2 := mul_le_mul_of_nonneg_left (hb2 u hu) hc2.le
  have e3 := mul_le_mul_of_nonneg_left (hb3 u hu) hc3.le
  have e4 := mul_le_mul_of_nonneg_left (hb4 u hu) hc4.le
  nlinarith [hF u hu, e1, e2, e3, e4]

/-- **Crude unconditional bound** (no `hU : log 3 ≤ U` needed), covering the compact range
of small `U` left untreated by `thetaMellinLocalEnergy_le_M49_discrete_energy`. Reuses the
already-proved global bound `thetaErrorReal_bound_global` verbatim. -/
theorem thetaMellinLocalEnergy_le_crude {U : ℝ} (hU : 0 ≤ U) :
    thetaMellinLocalEnergy U ≤ (1 + Real.log 4) ^ 2 * Real.exp U := by
  unfold thetaMellinLocalEnergy
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2) MeasureTheory.volume
      (Real.exp U) (2 * Real.exp U) := thetaErrorReal_intervalIntegrable hU
  have hIg : IntervalIntegrable (fun _ : ℝ => (1 + Real.log 4) ^ 2) MeasureTheory.volume
      (Real.exp U) (2 * Real.exp U) := intervalIntegrable_const
  have hpt : ∀ t ∈ Set.Ioo (Real.exp U) (2 * Real.exp U),
      (thetaErrorReal t) ^ 2 / t ^ 2 ≤ (1 + Real.log 4) ^ 2 := by
    intro t ht
    have htpos : 0 < t := lt_trans (Real.exp_pos U) ht.1
    have hb := thetaErrorReal_bound_global htpos.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : (thetaErrorReal t) ^ 2 ≤ ((1 + Real.log 4) * t) ^ 2 := by
      nlinarith [sq_abs (thetaErrorReal t), hb, abs_nonneg (thetaErrorReal t)]
    nlinarith [h1]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIf hIg hpt
  rw [intervalIntegral.integral_const] at hmono
  calc (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2)
      ≤ (2 * Real.exp U - Real.exp U) • (1 + Real.log 4) ^ 2 := hmono
    _ = (1 + Real.log 4) ^ 2 * Real.exp U := by rw [smul_eq_mul]; ring

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

/-- **Subexponentiality of the explicit boundary term** `(U + log 2)^2 * exp(-U)`. -/
theorem shiftedLogSq_mul_expNeg_subexponential :
    Subexponential (fun U => (U + Real.log 2) ^ 2 * Real.exp (-U)) := by
  apply polynomial_mul_nonpos_rate_subexponential _ 1 (-1) 2 (by norm_num) (by norm_num)
  intro U hU
  have hpoly : (U + Real.log 2) ^ 2 ≤ (1 + U) ^ 2 := by
    have h1 : (0:ℝ) ≤ U + Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith
    have h2 : U + Real.log 2 ≤ 1 + U := by linarith [log_two_le_one]
    nlinarith [h1, h2]
  have hexp_eq : (-1 : ℝ) * U = -U := by ring
  rw [hexp_eq]
  nlinarith [mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg (-U))]

/-- **`R_and_aT_window_subexponential_implies_theta_mellin` (mission §5/§10 terminal).**
If the M.49 normalized `R`-window energy and the (new, §4) normalized `aT`-innovation
window energy are both subexponential (as functions of `U`, at the shifted argument
`U + log 2`), then `thetaMellinLocalEnergy` is subexponential. Uses the corrected 26-A
bridge (`thetaMellinLocalEnergy_le_M49_discrete_energy`), the unconditional M.49
AM-GM comparison `normalizedCorrectedSampleEnergy_le`, and the already-proved
`normalizedRChebyshevCorrectionEnergy_subexponential` — no new hypothesis of RH
strength is introduced beyond `hR`/`haT`. -/
theorem R_and_aT_window_subexponential_implies_theta_mellin
    (hR : Subexponential (fun U => normalizedRWindowEnergy 2 (U + Real.log 2)))
    (haT : Subexponential (fun U => normalizedATWindowEnergy 2 (U + Real.log 2))) :
    Subexponential thetaMellinLocalEnergy := by
  have hRCCE : Subexponential (fun U => normalizedRChebyshevCorrectionEnergy 2 (U + Real.log 2)) := by
    intro ε hε
    obtain ⟨C, hC, hb⟩ := normalizedRChebyshevCorrectionEnergy_subexponential
      (r := 2) (by norm_num) ε hε
    refine ⟨C * Real.exp (ε * Real.log 2), by positivity, ?_⟩
    intro u hu
    have h := hb (u + Real.log 2) (by positivity)
    have heq : Real.exp (ε * (u + Real.log 2)) = Real.exp (ε * u) * Real.exp (ε * Real.log 2) := by
      rw [show ε * (u + Real.log 2) = ε * u + ε * Real.log 2 from by ring, Real.exp_add]
    rw [heq] at h
    calc normalizedRChebyshevCorrectionEnergy 2 (u + Real.log 2)
        ≤ C * (Real.exp (ε * u) * Real.exp (ε * Real.log 2)) := h
      _ = C * Real.exp (ε * Real.log 2) * Real.exp (ε * u) := by ring
  intro ε hε
  obtain ⟨C1, hC1, hb1⟩ := hR ε hε
  obtain ⟨C2, hC2, hb2⟩ := hRCCE ε hε
  obtain ⟨C3, hC3, hb3⟩ := haT ε hε
  obtain ⟨C4, hC4, hb4⟩ := shiftedLogSq_mul_expNeg_subexponential ε hε
  set K : ℝ := 3 * (1 + Real.log 4) ^ 2 with hKdef
  have hKnn : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨16 * C1 + 16 * C2 + 16 * C3 + 8 * C4 + K, by positivity, ?_⟩
  intro u hu
  by_cases hbig : Real.log 3 ≤ u
  · have hbridge := thetaMellinLocalEnergy_le_M49_discrete_energy hbig
    have hcorr := normalizedCorrectedSampleEnergy_le (r := 2) (by norm_num) (u + Real.log 2)
    have e1 : normalizedRWindowEnergy 2 (u + Real.log 2) ≤ C1 * Real.exp (ε * u) := hb1 u hu
    have e2 : normalizedRChebyshevCorrectionEnergy 2 (u + Real.log 2) ≤ C2 * Real.exp (ε * u) :=
      hb2 u hu
    have e3 : normalizedATWindowEnergy 2 (u + Real.log 2) ≤ C3 * Real.exp (ε * u) := hb3 u hu
    have e4 : (u + Real.log 2) ^ 2 * Real.exp (-u) ≤ C4 * Real.exp (ε * u) := hb4 u hu
    have hstep1 : thetaMellinLocalEnergy u
        ≤ 16 * normalizedRWindowEnergy 2 (u + Real.log 2)
          + 16 * normalizedRChebyshevCorrectionEnergy 2 (u + Real.log 2)
          + 16 * normalizedATWindowEnergy 2 (u + Real.log 2)
          + 8 * (u + Real.log 2) ^ 2 * Real.exp (-u) := by
      linarith [hbridge, hcorr]
    have t1 := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 16)
    have t2 := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 16)
    have t3 := mul_le_mul_of_nonneg_left e3 (by norm_num : (0:ℝ) ≤ 16)
    have t4 := mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 8)
    have hstep2 : (16:ℝ) * normalizedRWindowEnergy 2 (u + Real.log 2)
          + 16 * normalizedRChebyshevCorrectionEnergy 2 (u + Real.log 2)
          + 16 * normalizedATWindowEnergy 2 (u + Real.log 2)
          + 8 * (u + Real.log 2) ^ 2 * Real.exp (-u)
        ≤ 16 * C1 * Real.exp (ε * u) + 16 * C2 * Real.exp (ε * u)
            + 16 * C3 * Real.exp (ε * u) + 8 * C4 * Real.exp (ε * u) := by
      nlinarith [t1, t2, t3, t4]
    have hKexp : 0 ≤ K * Real.exp (ε * u) := mul_nonneg hKnn (Real.exp_pos (ε * u)).le
    nlinarith [hstep1, hstep2, hKexp]
  · push Not at hbig
    have hcrude := thetaMellinLocalEnergy_le_crude hu
    have hUlt : Real.exp u < 3 := by
      have h := Real.exp_lt_exp.mpr hbig
      rwa [Real.exp_log (by norm_num : (0:ℝ) < 3)] at h
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (ε * u) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have hCnn1 : 0 ≤ 16 * C1 := by positivity
    have hCnn2 : 0 ≤ 16 * C2 := by positivity
    have hCnn3 : 0 ≤ 16 * C3 := by positivity
    have hCnn4 : 0 ≤ 8 * C4 := by positivity
    nlinarith [hcrude, hUlt, hexp_ge1, hCnn1, hCnn2, hCnn3, hCnn4]

end RhGap

#print axioms RhGap.min_sub_min_two_scale
#print axioms RhGap.gramWindowWeight_two_shift_eq_prime_gap_window_length
#print axioms RhGap.thetaErrorReal_sq_le_corrected_sq_add_aT_sq
#print axioms RhGap.normalizedATWindowEnergy_nonneg
#print axioms RhGap.max_min_clamp_diff
#print axioms RhGap.clamp_diff_pos_bounds
#print axioms RhGap.windowBreak_diff_eq_gramWindowWeight
#print axioms RhGap.windowBreak_intervalIntegrable
#print axioms RhGap.windowPiece_energy_le
#print axioms RhGap.thetaMellinLocalEnergy_le_M49_discrete_energy
#print axioms RhGap.thetaMellinLocalEnergy_le_crude
#print axioms RhGap.shiftedLogSq_mul_expNeg_subexponential
#print axioms RhGap.R_and_aT_window_subexponential_implies_theta_mellin
