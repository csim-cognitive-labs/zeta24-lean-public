/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaP5Closure

/-!
# Round 23 terminal reconstruction: zeros to prime gaps
-/

open Finset BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace RhGap

noncomputable def canonicalPiCutoff (x : ℝ) : ℕ :=
  ⌊Real.log x / Real.log 2⌋₊

noncomputable def zerosWeightedCount (x : ℝ) : ℝ :=
  PiMangoldtFromZeros x

theorem zeros_weighted_count_eq_arithmetic_weighted_count
    {x : ℝ}
    (hx : 2 ≤ x) :
    zerosWeightedCount x =
      PiWeighted x (canonicalPiCutoff x) := by
  unfold zerosWeightedCount canonicalPiCutoff
  exact smoothed_formula_recovers_weighted_prime_count hx

theorem canonicalPiCutoff_eq_natLogFloor {x : ℝ} (hx : 1 ≤ x) :
    canonicalPiCutoff x = Nat.log 2 ⌊x⌋₊ := by
  unfold canonicalPiCutoff
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log x / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg hx) hlog2pos.le
  have hfloor1 : 1 ≤ ⌊x⌋₊ :=
    Nat.le_floor (by simpa using hx)
  have hfloor_ne : ⌊x⌋₊ ≠ 0 := by omega
  refine (Nat.floor_eq_iff hlog_nonneg).2 ?_
  constructor
  · have hpow_le_floor : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 2 hfloor_ne
    have hpow_le_x : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
      exact le_trans (by exact_mod_cast hpow_le_floor) (Nat.floor_le hx0)
    have hlog_le : Real.log (((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ)) ≤ Real.log x := by
      exact Real.log_le_log (by positivity) hpow_le_x
    have hlog_pow :
        Real.log (((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ))
          = (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 := by
      rw [show (((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ)) =
          (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ : ℕ) by norm_num]
      rw [Real.log_pow]
    rw [hlog_pow] at hlog_le
    exact (le_div_iff₀ hlog2pos).2 hlog_le
  · have hfloor_lt : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊
    have hx_lt_pow : x < ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
      have hx_lt_floor_succ : x < (⌊x⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one x
      have hsucc_le_pow : (⌊x⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hfloor_lt
      exact lt_of_lt_of_le hx_lt_floor_succ hsucc_le_pow
    have hlog_lt : Real.log x <
        Real.log (((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ)) := by
      exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hx) hx_lt_pow
    have hlog_pow :
        Real.log (((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ))
          = ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [show (((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ)) =
          (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1 : ℕ) by norm_num]
      rw [Real.log_pow]
    rw [hlog_pow] at hlog_lt
    have hlog_lt' :
        Real.log x < ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using hlog_lt
    exact (div_lt_iff₀ hlog2pos).2 hlog_lt'

theorem canonicalPiCutoff_one_le {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ canonicalPiCutoff x := by
  rw [canonicalPiCutoff_eq_natLogFloor (le_trans (by norm_num) hx)]
  have hfloor2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hfloor2)

/-- **Unconditional.** `canonicalPiCutoff` is monotone on `[1, ∞)`: the Round 25-G1 M.42
scope correction requires this to control the variable cutoff `canonicalPiCutoff t` for
`t ≤ x` by the FIXED cutoff `canonicalPiCutoff x`. -/
theorem canonicalPiCutoff_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    canonicalPiCutoff a ≤ canonicalPiCutoff b := by
  have hb : 1 ≤ b := le_trans ha hab
  rw [canonicalPiCutoff_eq_natLogFloor ha, canonicalPiCutoff_eq_natLogFloor hb]
  exact Nat.log_mono_right (Nat.floor_mono hab)

/-- **Unconditional.** The exact threshold characterization of membership in the cutoff:
for `t ≥ 1` and `m ≥ 1`, `m ≤ canonicalPiCutoff t ↔ 2^m ≤ t`. This is the precise fact
needed to rewrite `offlineOrbitPrimeCountPart` at a fixed outer cutoff with an exact
`if m ≤ canonicalPiCutoff t then … else 0` indicator (M.42 method A), never a silent
extension of the summation range. -/
theorem mem_canonicalPiCutoff_iff_pow_le {t : ℝ} (ht : 1 ≤ t) {m : ℕ} (hm : 1 ≤ m) :
    m ≤ canonicalPiCutoff t ↔ (2 : ℝ) ^ m ≤ t := by
  rw [canonicalPiCutoff_eq_natLogFloor ht]
  have hfloor_ne : ⌊t⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    omega
  have hfloor0 : (0 : ℝ) ≤ t := le_trans zero_le_one ht
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
  rw [Nat.le_log_iff_pow_le (by norm_num) hfloor_ne, ← hcast, Nat.le_floor_iff hfloor0]

/-- **Unconditional, direct corollary.** For `2 ≤ t ≤ x`, the cutoff Finset at `t` is a
subset of the cutoff Finset at `x` — this is exactly the fixed-outer-support fact
underlying the M.42 fixed-cutoff rewrite `offlineOrbitPrimeCountPart_eq_fixed_cutoff`. -/
theorem Icc_canonicalPiCutoff_subset {t x : ℝ} (ht : 1 ≤ t) (htx : t ≤ x) :
    Finset.Icc 1 (canonicalPiCutoff t) ⊆ Finset.Icc 1 (canonicalPiCutoff x) := by
  intro m hm
  rw [Finset.mem_Icc] at hm ⊢
  exact ⟨hm.1, le_trans hm.2 (canonicalPiCutoff_mono ht htx)⟩

theorem rpow_one_div_ge_two_of_mem_canonical_cutoff {x : ℝ} (hx : 2 ≤ x)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x)) :
    2 ≤ x ^ (1 / (m : ℝ) : ℝ) := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmle : m ≤ canonicalPiCutoff x := (Finset.mem_Icc.mp hm).2
  have hx0 : 0 ≤ x := le_trans zero_le_one (le_trans (by norm_num) hx)
  rw [canonicalPiCutoff_eq_natLogFloor (le_trans (by norm_num) hx)] at hmle
  have hfloor2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hpow_le_floor : 2 ^ m ≤ ⌊x⌋₊ :=
    Nat.pow_le_of_le_log (by omega : ⌊x⌋₊ ≠ 0) hmle
  have hpow_le_x : ((2 ^ m : ℕ) : ℝ) ≤ x := by
    exact le_trans (by exact_mod_cast hpow_le_floor) (Nat.floor_le hx0)
  have hroot : ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) ≤
      x ^ (1 / (m : ℝ) : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    simpa using hpow_le_x
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hcomp : ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) = 2 := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
    rw [mul_one_div, div_self (ne_of_gt hmpos), Real.rpow_one]
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) := hcomp.symm
    _ ≤ x ^ (1 / (m : ℝ) : ℝ) := hroot

theorem canonicalPiCutoff_rpow_le {x : ℝ} (hx : 2 ≤ x)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x)) :
    canonicalPiCutoff (x ^ (1 / (m : ℝ) : ℝ)) ≤ canonicalPiCutoff x := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 ≤ x := le_trans zero_le_one hx1
  have hy1 : 1 ≤ x ^ (1 / (m : ℝ) : ℝ) :=
    Real.one_le_rpow hx1 (by positivity)
  rw [canonicalPiCutoff_eq_natLogFloor hy1,
      canonicalPiCutoff_eq_natLogFloor hx1]
  have hy_le_x : x ^ (1 / (m : ℝ) : ℝ) ≤ x := by
    have hexp_le : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      exact_mod_cast hm1
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  exact Nat.log_mono (by norm_num) (by norm_num) (Nat.floor_mono hy_le_x)

theorem zerosWeightedCount_eq_PiWeighted_of_admissible_cutoff
    {x : ℝ} (hx : 2 ≤ x) {M : ℕ}
    (hM : canonicalPiCutoff x ≤ M) :
    zerosWeightedCount x = PiWeighted x M := by
  rw [zeros_weighted_count_eq_arithmetic_weighted_count hx]
  exact (PiWeighted_truncation_stable (le_trans (by norm_num) hx)
    (by rw [← canonicalPiCutoff_eq_natLogFloor (le_trans (by norm_num) hx)])
    hM).symm

noncomputable def zerosPrimeCountReal (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      zerosWeightedCount
        (x ^ (1 / (m : ℝ) : ℝ))

theorem zerosPrimeCountReal_eq_piReal
    {x : ℝ}
    (hx : 2 ≤ x) :
    zerosPrimeCountReal x = piReal x := by
  unfold zerosPrimeCountReal
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  rw [show (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      ((ArithmeticFunction.moebius m : ℝ) / m) *
        zerosWeightedCount (x ^ (1 / (m : ℝ) : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      ((ArithmeticFunction.moebius m : ℝ) / m) *
        PiWeighted (x ^ (1 / (m : ℝ) : ℝ)) (canonicalPiCutoff x) by
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [zerosWeightedCount_eq_PiWeighted_of_admissible_cutoff
      (rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm)
      (canonicalPiCutoff_rpow_le hx hm)]]
  exact pi_from_PiWeighted_moebius hx1
    (by rw [← canonicalPiCutoff_eq_natLogFloor hx1])
    (canonicalPiCutoff_one_le hx)

noncomputable def zerosPrimeCount (n : ℕ) : ℕ :=
  if 2 ≤ n then
    ⌊zerosPrimeCountReal (n : ℝ)⌋₊
  else
    0

theorem zeros_prime_count_eq_prime_count
    (n : ℕ) :
    zerosPrimeCount n = piCount n := by
  unfold zerosPrimeCount
  by_cases hn : 2 ≤ n
  · simp [hn]
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [zerosPrimeCountReal_eq_piReal hnreal]
    simp [piReal]
  · simp [hn]
    exact (piCount_le_one (by omega)).symm

noncomputable def zerosPrimePosition (n : ℕ) : ℕ :=
  posOfCount zerosPrimeCount n

noncomputable def zerosPrimeGap (n : ℕ) : ℕ :=
  zerosPrimePosition (n + 1) - zerosPrimePosition n

theorem zeros_prime_positions_eq_prime_positions
    (n : ℕ) :
    zerosPrimePosition n = p n := by
  unfold zerosPrimePosition
  exact reconstruction_positions_of_counting_eq zerosPrimeCount
    zeros_prime_count_eq_prime_count n

theorem zeros_prime_gaps_eq_prime_gaps
    (n : ℕ) :
    zerosPrimeGap n = gnat n := by
  unfold zerosPrimeGap zerosPrimePosition
  exact reconstruction_gaps_of_counting_eq zerosPrimeCount
    zeros_prime_count_eq_prime_count n

end RhGap
