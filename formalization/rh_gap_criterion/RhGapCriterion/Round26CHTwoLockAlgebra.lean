/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26B4GrammarVoiceRow

/-!
# Round 26-CH — exact algebra for the two-lock architecture

This file formalizes only the unconditional algebra that survived the E046–E068 audits.
It does NOT assert `W = 0`, `N = N0`, positivity of all zero-height gaps, or any equivalent
critical-line statement.

The two active research locks remain external to this file:

* HARDY-Z LIFT: derive line multiplicity / integer lift from an independent zeta-specific law;
* Q/C COUPLING: derive a prime-specific law for the positive change-place measure.

What is proved here is deliberately weaker and non-terminal:

1. the two-state prime carrier can be rewritten as a sign `+1 / -1`;
2. the adjacent order coordinate is exactly a quadratic-variation coordinate;
3. the grammar weight squared is the indicator of a state-change place;
4. adding an off-line reflected pair changes an integer occupancy by `+2` while preserving parity;
5. the abstract discrete argument lift has increment `c-1` and total-line gap equal to the
   counting gap, without assuming that this gap vanishes.

No theorem in this file can be used as a hidden RH premise.
-/

open Finset

namespace RhGap

noncomputable section

/-- The `+1 / -1` realization of the canonical prime state.
`stateWeight=0` (state `1 mod 6`) becomes `+1`; `stateWeight=1` (state `5 mod 6`)
becomes `-1`. -/
def grammarSignReal (n : ℕ) : ℝ :=
  1 - 2 * (stateWeight (p n % 6) : ℝ)

/-- The real-valued version of the signed grammar change on a column. -/
def grammarWeightReal (n k : ℕ) : ℝ :=
  (stateWeight (p (n + k + 1) % 6) : ℝ)
    - (stateWeight (p (n + k) % 6) : ℝ)

/-- The real grammar weight is exactly the cast of the existing integral weight. -/
theorem grammarWeightReal_eq_intCast (n k : ℕ) :
    grammarWeightReal n k = (grammarWeight n k : ℝ) := by
  unfold grammarWeightReal grammarWeight
  norm_num

/-- On every genuine prime state (`n ≥ 2`), the sign realization has square one. -/
theorem grammarSignReal_sq (n : ℕ) (hn : 2 ≤ n) :
    grammarSignReal n ^ 2 = 1 := by
  have hs := prime_mod6_state hn
  rcases hs with h1 | h5
  · simp [grammarSignReal, stateWeight, h1]
  · simp [grammarSignReal, stateWeight, h5]
    norm_num

/-- Difference of consecutive sign states equals `-2` times the canonical grammar weight. -/
theorem grammarSignReal_step_diff (n k : ℕ) :
    grammarSignReal (n + k + 1) - grammarSignReal (n + k)
      = -2 * grammarWeightReal n k := by
  unfold grammarSignReal grammarWeightReal
  ring

/-- **Quadratic-variation identity, pointwise.** -/
theorem grammarSign_product_eq_one_sub_two_weight_sq
    (n k : ℕ) (h : 2 ≤ n + k) :
    grammarSignReal (n + k) * grammarSignReal (n + k + 1)
      = 1 - 2 * grammarWeightReal n k ^ 2 := by
  have h0 := grammarSignReal_sq (n + k) h
  have h1 := grammarSignReal_sq (n + k + 1) (by omega)
  have hd := grammarSignReal_step_diff n k
  have hsq :
      (grammarSignReal (n + k + 1) - grammarSignReal (n + k)) ^ 2
        = (-2 * grammarWeightReal n k) ^ 2 := by
    rw [hd]
  nlinarith

/-- The squared real grammar weight is exactly `0` or `1`. -/
theorem grammarWeightReal_sq_eq_zero_or_one (n k : ℕ) :
    grammarWeightReal n k ^ 2 = 0 ∨ grammarWeightReal n k ^ 2 = 1 := by
  rw [grammarWeightReal_eq_intCast]
  rcases grammarWeight_mem_neg_one_zero_one n k with h | h | h
  · right
    rw [h]
    norm_num
  · left
    rw [h]
    norm_num
  · right
    rw [h]
    norm_num

/-- Generic finite common channel over a block. -/
def commonWeightedSum (K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k

/-- Generic finite adjacent-order channel over the same block. -/
def orderQWeightedSum (n K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K,
    a k * (grammarSignReal (n + k) * grammarSignReal (n + k + 1))

/-- Positive quadratic-variation channel: only change places contribute. -/
def changeSquareWeightedSum (n K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k * grammarWeightReal n k ^ 2

/-- **Finite `C-Q=2V` identity.** -/
theorem common_sub_orderQ_eq_two_changeSquare
    (n K : ℕ) (a : ℕ → ℝ) (hn : 2 ≤ n) :
    commonWeightedSum K a - orderQWeightedSum n K a
      = 2 * changeSquareWeightedSum n K a := by
  unfold commonWeightedSum orderQWeightedSum changeSquareWeightedSum
  rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < K := Finset.mem_range.mp hk
  have hbase : 2 ≤ n + k := by omega
  rw [grammarSign_product_eq_one_sub_two_weight_sq n k hbase]
  ring

/-! ## Vertical integer-lift algebra -/

/-- Total occupancy when `line` line-members and `offPairs` reflected pairs are present. -/
def totalOccupancy (line offPairs : ℕ) : ℕ := line + 2 * offPairs

/-- A reflected pair preserves occupancy parity exactly. -/
theorem totalOccupancy_mod_two (line offPairs : ℕ) :
    totalOccupancy line offPairs % 2 = line % 2 := by
  unfold totalOccupancy
  omega

/-- The full integer occupancy exceeds the line occupancy by exactly twice the number of
off-line reflected pairs. -/
theorem totalOccupancy_sub_line (line offPairs : ℕ) :
    totalOccupancy line offPairs - line = 2 * offPairs := by
  unfold totalOccupancy
  omega

/-- In particular, one reflected pair changes the integer lift by two while preserving parity. -/
theorem one_reflected_pair_adds_two (line : ℕ) :
    totalOccupancy line 1 = line + 2 := by
  simp [totalOccupancy]

/-- A one-pair injection is parity-invisible. -/
theorem one_reflected_pair_parity_invisible (line : ℕ) :
    totalOccupancy line 1 % 2 = line % 2 := by
  exact totalOccupancy_mod_two line 1

/-! ## Generic algebraic forms used by E061/E067/E068 -/

/-- Abstract integer version of the binary adjacent-product identity. -/
theorem binary_transition_product_eq_one_sub_two_sq
    {a b w : ℤ}
    (ha : a * a = 1) (hb : b * b = 1) (hw : b - a = 2 * w) :
    a * b = 1 - 2 * (w * w) := by
  have hsq : (b - a) * (b - a) = (2 * w) * (2 * w) := by
    rw [hw]
  nlinarith

/-- Generic finite `C-Q=2V` form independent of the prime carrier. -/
theorem finite_common_sub_adjacent_eq_two_variation
    {α : Type*} [DecidableEq α]
    (s : Finset α) (q w weight : α → ℝ)
    (h : ∀ i ∈ s, q i = 1 - 2 * (w i) ^ 2) :
    (∑ i ∈ s, weight i) - (∑ i ∈ s, q i * weight i)
      = 2 * (∑ i ∈ s, (w i) ^ 2 * weight i) := by
  calc
    (∑ i ∈ s, weight i) - (∑ i ∈ s, q i * weight i)
        = ∑ i ∈ s, (weight i - q i * weight i) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ i ∈ s, (2 * ((w i) ^ 2 * weight i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [h i hi]
          ring
    _ = 2 * (∑ i ∈ s, (w i) ^ 2 * weight i) := by
          rw [Finset.mul_sum]

/-- Integer step form of `cTotal=cLine+2*offlinePairs`. -/
theorem total_line_lift_step_gap
    {cTotal cLine offlinePairs : ℤ}
    (h : cTotal = cLine + 2 * offlinePairs) :
    (cTotal - 1) - (cLine - 1) = 2 * offlinePairs := by
  omega

/-- Integer parity form of the reflected-pair invisibility. -/
theorem total_line_same_parity
    {cTotal cLine offlinePairs : ℤ}
    (h : cTotal = cLine + 2 * offlinePairs) :
    cTotal % 2 = cLine % 2 := by
  omega

/-- Finite cumulative lift-gap identity. -/
theorem finite_total_line_lift_gap
    {α : Type*} [DecidableEq α]
    (s : Finset α) (cTotal cLine offlinePairs : α → ℤ)
    (h : ∀ i ∈ s, cTotal i = cLine i + 2 * offlinePairs i) :
    (∑ i ∈ s, cTotal i) - (∑ i ∈ s, cLine i)
      = 2 * (∑ i ∈ s, offlinePairs i) := by
  calc
    (∑ i ∈ s, cTotal i) - (∑ i ∈ s, cLine i)
        = ∑ i ∈ s, (cTotal i - cLine i) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ i ∈ s, (2 * offlinePairs i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := h i hi
          omega
    _ = 2 * (∑ i ∈ s, offlinePairs i) := by
          rw [Finset.mul_sum]

/-! ## Discrete argument lift -/

/-- Abstract lift coordinate used at Gram points after specialization: `N - n - 1`. -/
def discreteArgumentLift (N n : ℤ) : ℤ := N - n - 1

/-- If the counting function gains `c` while the phase-cell index gains one, the lift gains
exactly `c-1`. -/
theorem discreteArgumentLift_step
    {N Nnext n c : ℤ} (hN : Nnext = N + c) :
    discreteArgumentLift Nnext (n + 1) - discreteArgumentLift N n = c - 1 := by
  unfold discreteArgumentLift
  rw [hN]
  ring

/-- At the same phase index, total-line lift difference equals total-line counting difference. -/
theorem discreteArgumentLift_total_sub_line
    (N N0 n : ℤ) :
    discreteArgumentLift N n - discreteArgumentLift N0 n = N - N0 := by
  unfold discreteArgumentLift
  ring

/-- Safe rewrite of a supplied counting gap `N-N0=2W`; no hypothesis `W=0` is introduced. -/
theorem discreteArgumentLift_gap_eq_two_w
    {N N0 n W : ℤ} (hW : N - N0 = 2 * W) :
    discreteArgumentLift N n - discreteArgumentLift N0 n = 2 * W := by
  rw [discreteArgumentLift_total_sub_line]
  exact hW

/-- A positive integer defect `W≥1` separates the two lifts by at least two. -/
theorem two_w_ge_two_of_one_le
    {W : ℤ} (hW : 1 ≤ W) :
    2 ≤ 2 * W := by
  omega

end

end RhGap
