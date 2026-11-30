/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CVTkernelGramRepresentation

/-!
# Round 25-G2C (M.49) — normalized window energy, grammar partition, energy control

Mission M.49. `docs/Strategie_Fondatrice_Recherche_RH.md` (M.49) and
`docs/RH_TERMINAL_CLOSURE_GRAPH.md` are the mathematical authority for the scope of this
file. This file does not reopen or modify any theorem of M.45–M.48: it adds new,
separately-checked content on top of them.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **§3–5.** `rawRWindowEnergy r U := VTkernel aT (exp U) N - VTkernel aT (exp U / r) N`
   at the shared self-consistent horizon `N = canonicalTHorizon U` (both windows
   dominated: `canonicalTHorizon_dominates`, `canonicalTHorizon_dominates_div`). Its exact
   nonnegative Gram representation `rawRWindowEnergy_eq_sum_weighted_R_sq` /
   `rawRWindowEnergy_nonneg`, via a genuinely proved nonnegative `gramWindowWeight`
   (`gramWindowWeight_nonneg`, identified as the monotone-in-`X` part of `gramWeight`,
   `gramWeight_eq_min_sub`/`gramWeight_monotone` — not asserted from a difference of
   positives) and a window-sum bound `gramWindowWeight_sum_le_exp`.

2. **§6.** `normalizedRWindowEnergy r U := exp(-2U) * rawRWindowEnergy r U`,
   nonnegative (`normalizedRWindowEnergy_nonneg`), with the exact exponent dictionary
   theorem `normalizedRWindowEnergy_bound_of_power_bound`: a pointwise power bound
   `|R (j+1)| ≤ M exp(βU)` on the nonzero-weight indices forces
   `normalizedRWindowEnergy r U ≤ M² exp((2β − 1) U)` — the exponent is exactly `2β − 1`.

3. **§7.** `normalizedCorrectedSampleEnergy` / `normalizedRChebyshevCorrectionEnergy`, and
   the two-sided AM-GM comparisons `normalizedCorrectedSampleEnergy_le` /
   `normalizedRWindowEnergy_le_corrected`, with no cross-term cancellation assumed.

4. **§8.** `normalizedRChebyshevCorrectionEnergy_le` (explicit bound
   `exp(-U) (2+U)²`) and `normalizedRChebyshevCorrectionEnergy_subexponential`, reusing
   the already-proved `polynomial_mul_nonpos_rate_subexponential` (`Basic.lean`) — no new
   subexponentiality machinery.

5. **§9.** `normalizedGrammarClassEnergy` / `zeroReconstructedNormalizedGrammarClassEnergy`
   and the exact partition theorems
   `normalizedRWindowEnergy_eq_sum_grammar_pair_classes` /
   `zero_reconstructed_normalized_R_window_energy_grammar_partition_eq`, direct instances
   of `energy_kernel_class_partition` (Tour 19) / `zero_reconstructed_energy_partition_eq`
   (Round 24) at the two windows composing the difference. No new classifier.

## What this file explicitly does NOT prove

No terminal normalized `T` energy identified with a P5-projector functional, no
coercivity bound, no `P5_orbit_projection_eq_normalized_sample_innerProduct`. §10 of the
mission (read-only audit of the P5-projector functional-representation signature) is
recorded only in the documentation, not as a Lean theorem: no abstract theorem whose
hypothesis already contains its conclusion is introduced anywhere in this file.
`TERMINAL_NORMALIZED_T_ENERGY_IDENTIFIED`,
`P5_PROJECTOR_REPRESENTED_IN_TERMINAL_ENERGY_SPACE`, `COERCIVITY_PROVED`, and
`ROUND25_CLOSED` remain `false`.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. The raw (unnormalized) window energy at the shared self-consistent horizon -/

/-- **Raw `R`-window energy** (§3 target): the exact difference of the stabilized
`VTkernel aT` energy at window `exp U` and at window `exp U / r`, both evaluated at the
SAME self-consistent horizon `canonicalTHorizon U`. -/
noncomputable def rawRWindowEnergy (r U : ℝ) : ℝ :=
  VTkernel aT (Real.exp U) (canonicalTHorizon U)
    - VTkernel aT (Real.exp U / r) (canonicalTHorizon U)

/-- **The same horizon dominates the divided window too (§3 target).** Since
`r ≥ 1`, `exp U / r ≤ exp U ≤ p (canonicalTHorizon U + 1)`. -/
theorem canonicalTHorizon_dominates_div {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    Real.exp U / r ≤ (p (canonicalTHorizon U + 1) : ℝ) := by
  calc Real.exp U / r ≤ Real.exp U := div_le_self (Real.exp_pos U).le hr
    _ ≤ (p (canonicalTHorizon U + 1) : ℝ) := canonicalTHorizon_dominates U

/-! ## 2. Exact, genuinely nonnegative window Gram weights -/

/-- **Window Gram weight** (§4 target): the exact difference of `gramWeight` at the two
windows `exp U` and `exp U / r`. -/
noncomputable def gramWindowWeight (r U : ℝ) (j : ℕ) : ℝ :=
  gramWeight (Real.exp U) j - gramWeight (Real.exp U / r) j

/-- **General real identity**: for `a ≤ b`, `min b t - min a t` is exactly the length of
`[a,b] ∩ (-∞,t]`, i.e. `min (b-a) (max 0 (t-a))`. This is the generic fact making
`gramWeight` visibly the clipped interval length, and its monotonicity in `t` immediate. -/
theorem min_sub_min_eq_min_sub_max_zero_sub (a b t : ℝ) (hab : a ≤ b) :
    min b t - min a t = min (b - a) (max 0 (t - a)) := by
  rcases le_total t a with h1 | h1
  · have hbt : min b t = t := min_eq_right (le_trans h1 hab)
    have hat : min a t = t := min_eq_right h1
    have hmax : max 0 (t - a) = 0 := max_eq_left (by linarith)
    have hmin0 : min (b - a) (0 : ℝ) = 0 := min_eq_right (by linarith)
    rw [hbt, hat, hmax, hmin0]; ring
  · rcases le_total t b with h2 | h2
    · have hat : min a t = a := min_eq_left h1
      have hbt : min b t = t := min_eq_right h2
      have hmax : max 0 (t - a) = t - a := max_eq_right (by linarith)
      have hmin : min (b - a) (t - a) = t - a := min_eq_right (by linarith)
      rw [hat, hbt, hmax, hmin]
    · have hat : min a t = a := min_eq_left h1
      have hbt : min b t = b := min_eq_left h2
      have hmax : max 0 (t - a) = t - a := max_eq_right (by linarith)
      have hmin : min (b - a) (t - a) = b - a := min_eq_left (by linarith)
      rw [hat, hbt, hmax, hmin]

/-- **`gramWeight` as a clipped interval length.** -/
theorem gramWeight_eq_min_sub (X : ℝ) (j : ℕ) :
    gramWeight X j
      = min ((p (j + 2) : ℝ) - (p (j + 1) : ℝ)) (max 0 (X - (p (j + 1) : ℝ))) := by
  unfold gramWeight
  have hab : (p (j + 1) : ℝ) ≤ (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 2)
  exact min_sub_min_eq_min_sub_max_zero_sub (p (j + 1) : ℝ) (p (j + 2) : ℝ) X hab

/-- **`gramWeight X j` is monotone nondecreasing in `X`** (genuinely proved from the
clipped-interval-length representation, not assumed). -/
theorem gramWeight_monotone (j : ℕ) : Monotone (fun X => gramWeight X j) := by
  intro X1 X2 hX
  change gramWeight X1 j ≤ gramWeight X2 j
  rw [gramWeight_eq_min_sub, gramWeight_eq_min_sub]
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith))

/-- **Nonnegativity of `gramWindowWeight` (§4 target).** Genuinely derived from the
monotonicity of `gramWeight` in the window variable, itself derived from the exact
clipped-interval-length identity — not declared from an unproved difference of
positives. -/
theorem gramWindowWeight_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) (j : ℕ) :
    0 ≤ gramWindowWeight r U j := by
  unfold gramWindowWeight
  have hLH : Real.exp U / r ≤ Real.exp U := div_le_self (Real.exp_pos U).le hr
  have := gramWeight_monotone j hLH
  linarith

/-- If `gramWeight X j > 0`, the prime height `p (j+1)` is strictly below the window
`X`. -/
theorem gramWeight_pos_imp_lt (X : ℝ) (j : ℕ) (h : 0 < gramWeight X j) :
    (p (j + 1) : ℝ) < X := by
  by_contra hc
  push_neg at hc
  unfold gramWeight at h
  have h2 : (p (j + 1) : ℝ) ≤ (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 2)
  have h3 : X ≤ (p (j + 2) : ℝ) := le_trans hc h2
  rw [min_eq_right hc, min_eq_right h3] at h
  linarith

/-- **Nonzero window weight forces the prime height below the outer window `exp U`**
(no domination assumption on `r`-side needed for this direction). -/
theorem gramWindowWeight_ne_zero_imp_lt {r : ℝ} (hr : 1 ≤ r) (U : ℝ) (j : ℕ)
    (h : gramWindowWeight r U j ≠ 0) :
    (p (j + 1) : ℝ) < Real.exp U := by
  have hLH : Real.exp U / r ≤ Real.exp U := div_le_self (Real.exp_pos U).le hr
  have hmono := gramWeight_monotone j hLH
  have hL_nonneg := gramWeight_nonneg (Real.exp U / r) j
  have hH_ne : gramWeight (Real.exp U) j ≠ 0 := by
    intro hH0
    apply h
    unfold gramWindowWeight
    have hL0 : gramWeight (Real.exp U / r) j = 0 := le_antisymm (hH0 ▸ hmono) hL_nonneg
    rw [hH0, hL0]; ring
  have hH_pos : 0 < gramWeight (Real.exp U) j :=
    lt_of_le_of_ne (gramWeight_nonneg _ _) (Ne.symm hH_ne)
  exact gramWeight_pos_imp_lt (Real.exp U) j hH_pos

/-- **Window-sum bound (§4 target).** The window weights sum to at most `exp U` over the
self-consistent horizon. -/
theorem gramWindowWeight_sum_le_exp {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j ≤ Real.exp U := by
  set N := canonicalTHorizon U with hN
  have hsumH : ∑ j ∈ Finset.range N, gramWeight (Real.exp U) j
      = min (p (N + 1) : ℝ) (Real.exp U) - min (p (0 + 1) : ℝ) (Real.exp U) := by
    have h := gramWeight_sum_Ico (Real.exp U) 0 N (Nat.zero_le N)
    rwa [← Finset.range_eq_Ico] at h
  have hsumL : ∑ j ∈ Finset.range N, gramWeight (Real.exp U / r) j
      = min (p (N + 1) : ℝ) (Real.exp U / r) - min (p (0 + 1) : ℝ) (Real.exp U / r) := by
    have h := gramWeight_sum_Ico (Real.exp U / r) 0 N (Nat.zero_le N)
    rwa [← Finset.range_eq_Ico] at h
  have hsum : ∑ j ∈ Finset.range N, gramWindowWeight r U j
      = (∑ j ∈ Finset.range N, gramWeight (Real.exp U) j)
        - (∑ j ∈ Finset.range N, gramWeight (Real.exp U / r) j) := by
    unfold gramWindowWeight
    rw [Finset.sum_sub_distrib]
  rw [hsum, hsumH, hsumL]
  have hH : min (p (N + 1) : ℝ) (Real.exp U) = Real.exp U :=
    min_eq_right (hN ▸ canonicalTHorizon_dominates U)
  have hL : min (p (N + 1) : ℝ) (Real.exp U / r) = Real.exp U / r :=
    min_eq_right (hN ▸ canonicalTHorizon_dominates_div hr U)
  rw [hH, hL]
  have hLnonneg : 0 ≤ Real.exp U / r := by positivity
  have hle : Real.exp U / r ≤ Real.exp U := div_le_self (Real.exp_pos U).le hr
  have hbracket_nonneg :
      0 ≤ min (p (0 + 1) : ℝ) (Real.exp U) - min (p (0 + 1) : ℝ) (Real.exp U / r) := by
    have := min_le_min (le_refl (p (0 + 1) : ℝ)) hle
    linarith
  linarith

/-! ## 3. Gram representation and nonnegativity of the raw window energy -/

/-- **Exact Gram representation of `rawRWindowEnergy` (§5 target).** -/
theorem rawRWindowEnergy_eq_sum_weighted_R_sq {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    rawRWindowEnergy r U
      = ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (R (j + 1)) ^ 2 := by
  unfold rawRWindowEnergy gramWindowWeight
  rw [VTkernel_aT_eq_sum_weighted_R_sq (Real.exp U) (canonicalTHorizon U)
        (canonicalTHorizon_dominates U),
      VTkernel_aT_eq_sum_weighted_R_sq (Real.exp U / r) (canonicalTHorizon U)
        (canonicalTHorizon_dominates_div hr U),
      ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **Nonnegativity of `rawRWindowEnergy` (§5 target), from the weighted sum of squares,
not from a hypothesis.** -/
theorem rawRWindowEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    0 ≤ rawRWindowEnergy r U := by
  rw [rawRWindowEnergy_eq_sum_weighted_R_sq hr U]
  exact Finset.sum_nonneg
    (fun j _ => mul_nonneg (gramWindowWeight_nonneg hr U j) (sq_nonneg _))

/-! ## 4. The normalized candidate window energy -/

/-- **Normalized `R`-window energy (§6 target).** -/
noncomputable def normalizedRWindowEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U) * rawRWindowEnergy r U

theorem normalizedRWindowEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    0 ≤ normalizedRWindowEnergy r U :=
  mul_nonneg (Real.exp_pos _).le (rawRWindowEnergy_nonneg hr U)

/-- **Exponent dictionary theorem (§6 target).** A pointwise power bound on the
nonzero-weight indices forces the exact exponent `2β − 1` on `normalizedRWindowEnergy`. -/
theorem normalizedRWindowEnergy_bound_of_power_bound
    {r M β : ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M) (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ j < canonicalTHorizon U,
      gramWindowWeight r U j ≠ 0 → |R (j + 1)| ≤ M * Real.exp (β * U)) :
    normalizedRWindowEnergy r U ≤ M ^ 2 * Real.exp ((2 * β - 1) * U) := by
  unfold normalizedRWindowEnergy
  rw [rawRWindowEnergy_eq_sum_weighted_R_sq hr U]
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (R (j + 1)) ^ 2
        ≤ gramWindowWeight r U j * (M ^ 2 * Real.exp (2 * β * U)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases eq_or_ne (gramWindowWeight r U j) 0 with h0 | h0
    · simp [h0]
    · have hpos : 0 < gramWindowWeight r U j :=
        lt_of_le_of_ne (gramWindowWeight_nonneg hr U j) (Ne.symm h0)
      have hb := hbound j hj h0
      have hMexp_nonneg : 0 ≤ M * Real.exp (β * U) := mul_nonneg hM (Real.exp_pos _).le
      have hsq : (R (j + 1)) ^ 2 ≤ (M * Real.exp (β * U)) ^ 2 := by
        nlinarith [sq_abs (R (j + 1)), hb, abs_nonneg (R (j + 1))]
      have heq : (M * Real.exp (β * U)) ^ 2 = M ^ 2 * Real.exp (2 * β * U) := by
        rw [mul_pow, sq (Real.exp (β * U)), ← Real.exp_add]
        ring_nf
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hsq hpos.le
  have hsum := Finset.sum_le_sum hterm
  have hsum2 : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (M ^ 2 * Real.exp (2 * β * U))
      = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j)
        * (M ^ 2 * Real.exp (2 * β * U)) := by
    rw [Finset.sum_mul]
  have hfactor_nonneg : 0 ≤ M ^ 2 * Real.exp (2 * β * U) := by positivity
  have hweightsum := gramWindowWeight_sum_le_exp hr U
  have hfinal :
      (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j)
          * (M ^ 2 * Real.exp (2 * β * U))
        ≤ Real.exp U * (M ^ 2 * Real.exp (2 * β * U)) :=
    mul_le_mul_of_nonneg_right hweightsum hfactor_nonneg
  have hcomb : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (R (j + 1)) ^ 2
      ≤ Real.exp U * (M ^ 2 * Real.exp (2 * β * U)) := by
    calc ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (R (j + 1)) ^ 2
        ≤ ∑ j ∈ Finset.range (canonicalTHorizon U),
            gramWindowWeight r U j * (M ^ 2 * Real.exp (2 * β * U)) := hsum
      _ = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j)
            * (M ^ 2 * Real.exp (2 * β * U)) := hsum2
      _ ≤ Real.exp U * (M ^ 2 * Real.exp (2 * β * U)) := hfinal
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep : Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (R (j + 1)) ^ 2
        ≤ Real.exp (-2 * U) * (Real.exp U * (M ^ 2 * Real.exp (2 * β * U))) :=
    mul_le_mul_of_nonneg_left hcomb hexp_nonneg
  have heqexp : Real.exp (-2 * U) * (Real.exp U * (M ^ 2 * Real.exp (2 * β * U)))
      = M ^ 2 * Real.exp ((2 * β - 1) * U) := by
    have h1 : Real.exp (-2 * U) * Real.exp U * Real.exp (2 * β * U)
        = Real.exp ((2 * β - 1) * U) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (-2 * U) * (Real.exp U * (M ^ 2 * Real.exp (2 * β * U)))
        = M ^ 2 * (Real.exp (-2 * U) * Real.exp U * Real.exp (2 * β * U)) := by ring
      _ = M ^ 2 * Real.exp ((2 * β - 1) * U) := by rw [h1]
  rw [heqexp] at hstep
  exact hstep

/-! ## 5. Normalized corrected-sample energy and correction energy -/

/-- **Normalized energy of the corrected `T` signal sampled at primes (§7 target).** -/
noncomputable def normalizedCorrectedSampleEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U)
    * ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2

/-- **Normalized energy of the Chebyshev boundary correction sampled at primes (§7
target).** -/
noncomputable def normalizedRChebyshevCorrectionEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U)
    * ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2

/-- **AM-GM helper (no cross-term cancellation assumed).** -/
theorem sq_add_le_two_mul_add_two_mul (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- **§7 target: `normalizedCorrectedSampleEnergy ≤ 2·(window energy) + 2·(correction
energy)`, no cross-term cancellation assumed.** -/
theorem normalizedCorrectedSampleEnergy_le {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    normalizedCorrectedSampleEnergy r U
      ≤ 2 * normalizedRWindowEnergy r U + 2 * normalizedRChebyshevCorrectionEnergy r U := by
  unfold normalizedCorrectedSampleEnergy normalizedRWindowEnergy
    normalizedRChebyshevCorrectionEnergy
  rw [rawRWindowEnergy_eq_sum_weighted_R_sq hr U]
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2
        ≤ gramWindowWeight r U j
            * (2 * (R (j + 1)) ^ 2 + 2 * (RChebyshevCorrection (j + 1)) ^ 2) := by
    intro j _
    have hcorr : correctedTAtPrime (j + 1) = R (j + 1) + RChebyshevCorrection (j + 1) :=
      correctedTAtPrime_eq_R_add_RChebyshevCorrection (j + 1) (by omega)
    have hsq : (correctedTAtPrime (j + 1)) ^ 2
        ≤ 2 * (R (j + 1)) ^ 2 + 2 * (RChebyshevCorrection (j + 1)) ^ 2 := by
      rw [hcorr]; exact sq_add_le_two_mul_add_two_mul _ _
    exact mul_le_mul_of_nonneg_left hsq (gramWindowWeight_nonneg hr U j)
  have hsum := Finset.sum_le_sum hterm
  have hsum_eq : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j
        * (2 * (R (j + 1)) ^ 2 + 2 * (RChebyshevCorrection (j + 1)) ^ 2)
      = 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (R (j + 1)) ^ 2)
        + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum_eq] at hsum
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hsum hexp_nonneg
  calc Real.exp (-2 * U)
        * ∑ j ∈ Finset.range (canonicalTHorizon U),
            gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2
      ≤ Real.exp (-2 * U)
          * (2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (R (j + 1)) ^ 2)
            + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2)) := hstep
    _ = 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (R (j + 1)) ^ 2)
        + 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2) := by ring

/-- **§7 target (reverse direction): `normalizedRWindowEnergy ≤ 2·(corrected sample
energy) + 2·(correction energy)`, no cross-term cancellation assumed.** -/
theorem normalizedRWindowEnergy_le_corrected {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    normalizedRWindowEnergy r U
      ≤ 2 * normalizedCorrectedSampleEnergy r U + 2 * normalizedRChebyshevCorrectionEnergy r U := by
  unfold normalizedRWindowEnergy normalizedCorrectedSampleEnergy
    normalizedRChebyshevCorrectionEnergy
  rw [rawRWindowEnergy_eq_sum_weighted_R_sq hr U]
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (R (j + 1)) ^ 2
        ≤ gramWindowWeight r U j
            * (2 * (correctedTAtPrime (j + 1)) ^ 2
                + 2 * (RChebyshevCorrection (j + 1)) ^ 2) := by
    intro j _
    have hcorr : correctedTAtPrime (j + 1) = R (j + 1) + RChebyshevCorrection (j + 1) :=
      correctedTAtPrime_eq_R_add_RChebyshevCorrection (j + 1) (by omega)
    have hR : R (j + 1) = correctedTAtPrime (j + 1) + (-RChebyshevCorrection (j + 1)) := by
      linarith [hcorr]
    have hsq : (R (j + 1)) ^ 2
        ≤ 2 * (correctedTAtPrime (j + 1)) ^ 2 + 2 * (RChebyshevCorrection (j + 1)) ^ 2 := by
      rw [hR]
      have := sq_add_le_two_mul_add_two_mul (correctedTAtPrime (j + 1))
        (-RChebyshevCorrection (j + 1))
      nlinarith [this]
    exact mul_le_mul_of_nonneg_left hsq (gramWindowWeight_nonneg hr U j)
  have hsum := Finset.sum_le_sum hterm
  have hsum_eq : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j
        * (2 * (correctedTAtPrime (j + 1)) ^ 2 + 2 * (RChebyshevCorrection (j + 1)) ^ 2)
      = 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2)
        + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum_eq] at hsum
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hsum hexp_nonneg
  calc Real.exp (-2 * U)
        * ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (R (j + 1)) ^ 2
      ≤ Real.exp (-2 * U)
          * (2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2)
            + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2)) := hstep
    _ = 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (correctedTAtPrime (j + 1)) ^ 2)
        + 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2) := by ring

/-! ## 6. Real energetic control of the boundary correction -/

/-- **Unconditional core bound (no `U ≥ log 2` needed): `normalizedRChebyshevCorrectionEnergy
r U ≤ exp(-U) (2+U)²` for every real `U`.** -/
theorem normalizedRChebyshevCorrectionEnergy_le_core {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    normalizedRChebyshevCorrectionEnergy r U ≤ Real.exp (-U) * (2 + U) ^ 2 := by
  unfold normalizedRChebyshevCorrectionEnergy
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2
        ≤ gramWindowWeight r U j * (2 + U) ^ 2 := by
    intro j _
    rcases eq_or_ne (gramWindowWeight r U j) 0 with h0 | h0
    · simp [h0]
    · have hpos : 0 < gramWindowWeight r U j :=
        lt_of_le_of_ne (gramWindowWeight_nonneg hr U j) (Ne.symm h0)
      have hlt : (p (j + 1) : ℝ) < Real.exp U := gramWindowWeight_ne_zero_imp_lt hr U j h0
      have hp_pos : (0 : ℝ) < (p (j + 1) : ℝ) := by
        have := two_le_p_real (j + 1); linarith
      have hlog_lt : Real.log (p (j + 1)) < U := by
        have h := Real.log_lt_log hp_pos hlt
        rwa [Real.log_exp] at h
      have hbound_abs : |RChebyshevCorrection (j + 1)| ≤ |(2 : ℝ)| + Real.log (p (j + 1)) :=
        RChebyshevCorrection_abs_le_log (j + 1)
      have hbound : |RChebyshevCorrection (j + 1)| < 2 + U := by
        have h2 : |(2 : ℝ)| = 2 := by norm_num
        rw [h2] at hbound_abs; linarith
      have hx := abs_lt.mp hbound
      have hsq : (RChebyshevCorrection (j + 1)) ^ 2 ≤ (2 + U) ^ 2 := by
        nlinarith [hx.1, hx.2]
      exact mul_le_mul_of_nonneg_left hsq hpos.le
  have hsum := Finset.sum_le_sum hterm
  have hsum2 : ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (2 + U) ^ 2
      = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j) * (2 + U) ^ 2 := by
    rw [Finset.sum_mul]
  have hweightsum := gramWindowWeight_sum_le_exp hr U
  have hfinal : (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j) * (2 + U) ^ 2
      ≤ Real.exp U * (2 + U) ^ 2 :=
    mul_le_mul_of_nonneg_right hweightsum (sq_nonneg _)
  have hcomb : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2
      ≤ Real.exp U * (2 + U) ^ 2 := by
    calc ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (RChebyshevCorrection (j + 1)) ^ 2
        ≤ ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (2 + U) ^ 2 := hsum
      _ = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j) * (2 + U) ^ 2 := hsum2
      _ ≤ Real.exp U * (2 + U) ^ 2 := hfinal
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hcomb hexp_nonneg
  have heq : Real.exp (-2 * U) * (Real.exp U * (2 + U) ^ 2) = Real.exp (-U) * (2 + U) ^ 2 := by
    have h1 : Real.exp (-2 * U) * Real.exp U = Real.exp (-U) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp (-2 * U) * (Real.exp U * (2 + U) ^ 2)
        = (Real.exp (-2 * U) * Real.exp U) * (2 + U) ^ 2 := by ring
      _ = Real.exp (-U) * (2 + U) ^ 2 := by rw [h1]
  rw [heq] at hstep
  exact hstep

/-- **§8 target (explicit signature match).** -/
theorem normalizedRChebyshevCorrectionEnergy_le {r : ℝ} (hr : 1 ≤ r) (U : ℝ)
    (hU : Real.log 2 ≤ U) :
    normalizedRChebyshevCorrectionEnergy r U ≤ Real.exp (-U) * (2 + U) ^ 2 :=
  normalizedRChebyshevCorrectionEnergy_le_core hr U

/-- **§8 target: real subexponential energetic control of the boundary correction**,
reusing `polynomial_mul_nonpos_rate_subexponential` (`Basic.lean`) verbatim — no new
subexponentiality machinery. -/
theorem normalizedRChebyshevCorrectionEnergy_subexponential {r : ℝ} (hr : 1 ≤ r) :
    Subexponential (fun U => normalizedRChebyshevCorrectionEnergy r U) := by
  apply polynomial_mul_nonpos_rate_subexponential _ 4 (-1) 2 (by norm_num) (by norm_num)
  intro U hU
  have hcore := normalizedRChebyshevCorrectionEnergy_le_core hr U
  have hpoly : (2 + U) ^ 2 ≤ 4 * (1 + U) ^ 2 := by nlinarith [hU]
  have hstep : Real.exp (-U) * (2 + U) ^ 2 ≤ Real.exp (-U) * (4 * (1 + U) ^ 2) :=
    mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
  calc normalizedRChebyshevCorrectionEnergy r U
      ≤ Real.exp (-U) * (2 + U) ^ 2 := hcore
    _ ≤ Real.exp (-U) * (4 * (1 + U) ^ 2) := hstep
    _ = 4 * (1 + U) ^ 2 * Real.exp ((-1) * U) := by
        rw [neg_one_mul]; ring

/-! ## 7. Grammar partition of the normalized window energy -/

/-- **Grammar-pair class contribution to the normalized window energy (§9 target).** The
same window difference as `rawRWindowEnergy`, restricted to a single
`canonicalGrammarPairClass` fiber. -/
noncomputable def normalizedGrammarClassEnergy (r U : ℝ) (k : Transform6 × Transform6) : ℝ :=
  Real.exp (-2 * U)
    * ((∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => canonicalGrammarPairClass mn = k),
          energyTerm aT (Real.exp U) mn.1 mn.2)
        - (∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => canonicalGrammarPairClass mn = k),
          energyTerm aT (Real.exp U / r) mn.1 mn.2))

/-- **§9 target: exact grammar-pair partition of `normalizedRWindowEnergy`**, a direct
instance of `energy_kernel_class_partition` (Tour 19) at the two windows composing the
difference. No new classifier. -/
theorem normalizedRWindowEnergy_eq_sum_grammar_pair_classes {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    ∑ k : Transform6 × Transform6, normalizedGrammarClassEnergy r U k
      = normalizedRWindowEnergy r U := by
  unfold normalizedGrammarClassEnergy normalizedRWindowEnergy rawRWindowEnergy
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  congr 1
  · exact energy_kernel_class_partition aT (Real.exp U) (canonicalTHorizon U)
      canonicalGrammarPairClass
  · exact energy_kernel_class_partition aT (Real.exp U / r) (canonicalTHorizon U)
      canonicalGrammarPairClass

/-- **Zero-reconstructed grammar-pair class contribution (§9 target).** Built from
`zeroReconstructedGrammarPairClass`/`zeroReconstructedEnergyTerm` (Round 24), exactly as
`normalizedGrammarClassEnergy` is built from `canonicalGrammarPairClass`/`energyTerm`. -/
noncomputable def zeroReconstructedNormalizedGrammarClassEnergy
    (r U : ℝ) (k : Transform6 × Transform6) : ℝ :=
  Real.exp (-2 * U)
    * ((∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => zeroReconstructedGrammarPairClass mn = k),
          zeroReconstructedEnergyTerm (Real.exp U) mn.1 mn.2)
        - (∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => zeroReconstructedGrammarPairClass mn = k),
          zeroReconstructedEnergyTerm (Real.exp U / r) mn.1 mn.2))

/-- **The zero-reconstructed grammar-pair class energy is EXACTLY the canonical one
(§9 target)**, via `zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass` (the
filter predicates coincide pointwise) and `zero_reconstructed_energy_term_eq` (Round 24,
the summands coincide pointwise). -/
theorem zeroReconstructedNormalizedGrammarClassEnergy_eq_normalizedGrammarClassEnergy
    (r U : ℝ) (k : Transform6 × Transform6) :
    zeroReconstructedNormalizedGrammarClassEnergy r U k = normalizedGrammarClassEnergy r U k := by
  unfold zeroReconstructedNormalizedGrammarClassEnergy normalizedGrammarClassEnergy
  have hfilter : (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
        (fun mn => zeroReconstructedGrammarPairClass mn = k)
      = (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
        (fun mn => canonicalGrammarPairClass mn = k) := by
    apply Finset.filter_congr
    intro mn _
    rw [zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass]
  rw [hfilter]
  congr 2
  · exact Finset.sum_congr rfl (fun mn _ => zero_reconstructed_energy_term_eq _ mn.1 mn.2)
  · exact Finset.sum_congr rfl (fun mn _ => zero_reconstructed_energy_term_eq _ mn.1 mn.2)

/-- **`NORMALIZED_R_WINDOW_ENERGY_GRAMMAR_PARTITION_PROVED` terminal (§9 target).** The
normalized `R`-window energy partitions EXACTLY into the sum, over grammar pair classes,
of the zero-reconstructed class energy. -/
theorem zero_reconstructed_normalized_R_window_energy_grammar_partition_eq
    {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    ∑ k : Transform6 × Transform6, zeroReconstructedNormalizedGrammarClassEnergy r U k
      = normalizedRWindowEnergy r U := by
  rw [Finset.sum_congr rfl
    (fun k _ => zeroReconstructedNormalizedGrammarClassEnergy_eq_normalizedGrammarClassEnergy
      r U k)]
  exact normalizedRWindowEnergy_eq_sum_grammar_pair_classes hr U

end RhGap
