/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26B4ProjectedAnnularAccumulation
import RhGapCriterion.Round26B4AdjacentBlockKernelPrototype
import RhGapCriterion.Round26Round27RHClosure
import RhGapCriterion.Round26M58MarkedStateB4Comparison
import RhGapCriterion.Round26M58ScaleFourEquivalence
import RhGapCriterion.Round26M58GrammarSectorVacuity

/-!
# Round 26-B4 — terminal arithmetic closure (isolated prototype)

Strictly local, non-imported exploratory prototype for the mission
`FINITE PROJECTED ARITHMETIC CLOSURE`.

## What the previous prototype got wrong

`Round26B4ProjectedAnnularForcingPrototype.lean` defined its one-scale step directly as a
difference of `canonicalThetaZeroMode`, i.e. of the *already collapsed* closed-form zero mode
`amplitude * exp((ρ-1/2) U)`.  At that level every trace of primes, gaps, cells or kernels has
already disappeared into a single exponential; the "step" is *by construction* a pure geometric
term, so all four accumulation tests of the addendum collapse to the same tautological
dichotomy on `‖4^(ρ-1/2)‖`.  That is not a new estimate, it is a restatement of the lock.

This file works one level *below* that collapse: at the finite double-partition CELL
representative of the (linear, unsquared) scale-four Mellin functional, i.e. exactly the level
of `thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum` but *before* squaring.  Every step
below is linear in the annular defect until explicit absorption; no square, no absolute value,
no Cauchy-Schwarz is taken before the full CELL + Abel recomposition is complete.

No new gate, flag, round status, or normative document is created here.  This file is not
imported by any other module.
-/

noncomputable section

open Finset Filter Complex Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace RhGap

/-! ## §1A — the finite canonical representative, one level below the energy

`thetaScaleFourMellinEnergy` (already compiled) is the *quadratic* Mellin functional
`∫ D₄(t)²/t² dt`.  Its exact finite double-partition representative is
`thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum`, reused as-is.  The genuinely new object
here is the *linear* companion functional `∫ D₄(t)/t dt` — the literal degree-`(-1)` Mellin
transform of the annular defect, i.e. the finite Perron/Mellin representative *before* the
squaring that produces the energy.  It is defined on the exact same window
`[e^U, 2e^U]` and reuses `thetaScaleFourDefectReal` without redemonstration. -/

/-- **Linear (unsquared) scale-four Mellin signal.**  The finite canonical representative
demanded by mission §4: same defect, same window, no square. -/
noncomputable def thetaScaleFourMellinLinearSignal (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), thetaScaleFourDefectReal t / t

/-- Generic integrability brick for a bounded measurable function divided by `t` (not `t²`):
the linear analogue of `bounded_measurable_sq_div_sq_intervalIntegrable`. -/
theorem bounded_measurable_div_intervalIntegrable
    {f : ℝ → ℝ} {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : Measurable f) (hbound : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    IntervalIntegrable (fun t => f t / t) MeasureTheory.volume a b := by
  have hmeas : Measurable (fun t : ℝ => f t / t) := hf.div measurable_id
  have hae : AEStronglyMeasurable (fun t : ℝ => f t / t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := hmeas.aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (g := fun _ => M / a) ?_ hae ?_
  · exact intervalIntegrable_const
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have htIcc : t ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hta : a ≤ t := htIcc.1
    have htpos : 0 < t := lt_of_lt_of_le ha hta
    have hb1 : |f t| ≤ M := hbound t htIcc
    have hnorm : ‖f t / t‖ = |f t| / t := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
    have hMnonneg : 0 ≤ M := le_trans (abs_nonneg (f t)) hb1
    rw [hnorm, div_le_div_iff₀ htpos ha]
    calc |f t| * a ≤ M * a := mul_le_mul_of_nonneg_right hb1 ha.le
      _ ≤ M * t := mul_le_mul_of_nonneg_left hta hMnonneg

theorem thetaScaleFourDefectReal_div_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) :
    IntervalIntegrable (fun t => thetaScaleFourDefectReal t / t)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_div_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaScaleFourDefectReal_measurable
    (thetaScaleFourDefectReal_bound_on_window hU)

/-! ## §1B–§1C — CELL injection, before any square (mission §5, §15 reuse)

`affine_mellin_cell_linear_integral_exact` is the linear (unsquared) analogue of the
already-compiled `affine_mellin_cell_integral_exact`: the exact primitive of `(αt+C)/t` is
`αt + C log t`, no residue, no approximation. -/

theorem affine_mellin_cell_linear_integral_exact
    {a b α C : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, (α * t + C) / t)
      = α * (b - a) + C * (Real.log b - Real.log a) := by
  let F : ℝ → ℝ := (fun t => α * t) + fun t => C * Real.log t
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((α * t + C) / t) t := by
    intro t ht
    have htpos : 0 < t := by
      rcases Set.mem_uIcc.mp ht with h | h <;> linarith
    have h1 : HasDerivAt (fun t : ℝ => α * t) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => C * Real.log t) (C / t) t :=
      (Real.hasDerivAt_log (ne_of_gt htpos)).const_mul C
    have heq : (α * t + C) / t = α + C / t := by field_simp
    rw [heq]
    exact h1.add h2
  have hint : IntervalIntegrable (fun t => (α * t + C) / t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have htpos : 0 < t := by
        rcases Set.mem_uIcc.mp ht with h | h <;> linarith
      exact ne_of_gt htpos
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := F)
    (f' := fun t : ℝ => (α * t + C) / t) hderiv hint
  rw [hFTC]
  simp [F]
  ring

/-- **Linear cell moment.**  The genuine linear (pre-square) companion of
`scaleCellQuadraticForm`, obtained by the *same* affine primitive but before squaring. -/
noncomputable def scaleCellLinearMoment (a b C : ℝ) : ℝ :=
  (3 / 4) * (b - a) + C * (Real.log b - Real.log a)

theorem scaleCellLinearMoment_same (a C : ℝ) : scaleCellLinearMoment a a C = 0 := by
  unfold scaleCellLinearMoment; ring

/-- **CELL injection into the linear signal on one prime/scale-four subcell** (mission §5).
Reuses `thetaScaleFourDefectReal_on_prime_scale_cell` verbatim: the defect is affine on the
cell, so its `/t`-integral is exactly the linear cell moment — no square taken. -/
theorem scale_subcell_linear_signal_exact
    {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : 0 < b)
    (hma : (p m : ℝ) ≤ a) (hmb : b ≤ (p (m + 1) : ℝ))
    (hja : (p j : ℝ) ≤ a / 4) (hjb : b / 4 ≤ (p (j + 1) : ℝ)) :
    (∫ t in a..b, thetaScaleFourDefectReal t / t)
      = scaleCellLinearMoment a b (thetaScaleFourCellConstant m j) := by
  have hcongr :
      (∫ t in a..b, thetaScaleFourDefectReal t / t)
        =
      ∫ t in a..b, (((3 / 4) * t + thetaScaleFourCellConstant m j) / t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    have htma : (p m : ℝ) ≤ t := le_trans hma ht.1.le
    have htmb : t < (p (m + 1) : ℝ) := lt_of_lt_of_le ht.2 hmb
    have htja : (p j : ℝ) ≤ t / 4 := by
      exact le_trans hja ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.1.le)
    have htjb : t / 4 < (p (j + 1) : ℝ) := by
      exact lt_of_lt_of_le
        ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr ht.2) hjb
    have hcell := thetaScaleFourDefectReal_on_prime_scale_cell hm hj htma htmb htja htjb
    simp [hcell]
  rw [hcongr]
  exact affine_mellin_cell_linear_integral_exact ha hb

theorem scale_subcell_linear_signal_exact_indexed
    {U : ℝ} {i j : ℕ}
    (hU : Real.log 12 ≤ U)
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    (∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1), thetaScaleFourDefectReal t / t)
      =
    scaleCellLinearMoment
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  have hstep : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := hcell.le
  have hleftMem := scaleSubBreak_mem_window U i j
  have hrightMem := scaleSubBreak_mem_window U i (j + 1)
  have ha : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) hleftMem.1
  have hb : 0 < scaleSubBreak U i (j + 1) :=
    lt_of_lt_of_le (Real.exp_pos U) hrightMem.1
  have houter : windowBreak U i < windowBreak U (i + 1) := by
    have hbounds := scaleSubBreak_nontrivial_bounds hcell
    linarith
  have houterPrime := windowBreak_nontrivial_prime_bounds houter
  have hinnerPrime := scaleSubBreak_nontrivial_prime_bounds hcell
  exact scale_subcell_linear_signal_exact
    (m := i + 1) (j := j + 1)
    (hm := by omega) (hj := by omega)
    (hab := hstep) (ha := ha) (hb := hb)
    (hma := le_trans houterPrime.1 (scaleSubBreak_bounds U i j).1)
    (hmb := by
      exact le_trans (scaleSubBreak_bounds U i (j + 1)).2
        (by simpa [Nat.add_assoc] using houterPrime.2))
    (hja := by nlinarith [hinnerPrime.1])
    (hjb := by nlinarith [hinnerPrime.2])

theorem scale_subcell_linear_signal_exact_indexed_or_degenerate
    {U : ℝ} {i j : ℕ} (hU12 : Real.log 12 ≤ U) :
    (∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1), thetaScaleFourDefectReal t / t)
      =
    scaleCellLinearMoment
      (scaleSubBreak U i j)
      (scaleSubBreak U i (j + 1))
      (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  rcases eq_or_lt_of_le (scaleSubBreak_step_nonneg U i j) with heq | hlt
  · rw [heq, intervalIntegral.integral_same, scaleCellLinearMoment_same]
  · exact scale_subcell_linear_signal_exact_indexed hU12 hlt

/-! ## §1C — the double-partition recomposition of the linear signal (mission §4–§5)

Exactly the same nested-partition telescoping used for `thetaScaleFourMellinEnergy`
(`thetaScaleFourMellinEnergy_eq_double_partition_sum`), reproven here for the *linear*
integrand: additivity of the integral over a finite partition holds for any integrable
integrand, square or not. -/

theorem scaleSubBreak_div_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) (i j : ℕ) :
    IntervalIntegrable (fun t => thetaScaleFourDefectReal t / t)
      MeasureTheory.volume (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) := by
  exact (thetaScaleFourDefectReal_div_intervalIntegrable hU).mono_set (by
    intro t ht
    rw [Set.uIcc_of_le (scaleSubBreak_step_nonneg U i j)] at ht
    rw [Set.uIcc_of_le (by nlinarith [Real.exp_pos U] : Real.exp U ≤ 2 * Real.exp U)]
    exact ⟨le_trans (scaleSubBreak_mem_window U i j).1 ht.1,
      le_trans ht.2 (scaleSubBreak_mem_window U i (j + 1)).2⟩)

theorem thetaScaleFourMellinLinearSignal_eq_double_partition_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U =
      ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          ∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1),
            thetaScaleFourDefectReal t / t := by
  have hU4 : Real.log 4 ≤ U := by
    have hlog : Real.log 4 ≤ Real.log 12 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  set N : ℕ := canonicalTHorizon (U + Real.log 2) with hNdef
  set M : ℕ := canonicalTHorizon U with hMdef
  have hinner : ∀ i,
      ∑ j ∈ Finset.range M,
          ∫ t in scaleSubBreak U i j..scaleSubBreak U i (j + 1),
            thetaScaleFourDefectReal t / t
        = ∫ t in windowBreak U i..windowBreak U (i + 1),
            thetaScaleFourDefectReal t / t := by
    intro i
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t => thetaScaleFourDefectReal t / t)
      (a := scaleSubBreak U i) (n := M)
      (fun j _ => scaleSubBreak_div_intervalIntegrable hU4 i j)
    rw [scaleSubBreak_left_eq hU i, hMdef] at hsum
    rw [scaleSubBreak_right_eq U i] at hsum
    exact hsum
  have houter := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t => thetaScaleFourDefectReal t / t)
    (a := windowBreak U) (n := N)
    (fun i _ =>
      (thetaScaleFourDefectReal_div_intervalIntegrable hU4).mono_set (by
        intro t ht
        rw [Set.uIcc_of_le (windowBreak_step_nonneg U i)] at ht
        rw [Set.uIcc_of_le (by nlinarith [Real.exp_pos U] : Real.exp U ≤ 2 * Real.exp U)]
        exact ⟨le_trans (windowBreak_ge U i) ht.1,
          le_trans ht.2 (windowBreak_le_two U (i + 1))⟩))
  rw [windowBreak_zero_eq (by
    have hlog : Real.log 3 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
    linarith : Real.log 3 ≤ U)] at houter
  rw [hNdef, windowBreak_horizon_eq U] at houter
  unfold thetaScaleFourMellinLinearSignal
  rw [← houter, ← hNdef]
  exact Finset.sum_congr rfl (fun i _ => (hinner i).symm)

/-- **Indexed linear sum, CELL-injected, no square anywhere** (mission §4–§5 terminal form
of Step 1A–1C). -/
theorem thetaScaleFourMellinLinearSignal_eq_indexed_linear_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellLinearMoment
              (scaleSubBreak U i j)
              (scaleSubBreak U i (j + 1))
              (thetaScaleFourCellConstant (i + 1) (j + 1)) := by
  rw [thetaScaleFourMellinLinearSignal_eq_double_partition_sum hU]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact scale_subcell_linear_signal_exact_indexed_or_degenerate hU

/-- **Same recomposition with the annular constant written as the explicit centered
logarithmic prime mass** (mission §5, injecting `thetaScaleFourCellConstant_eq_neg_sum_log_primes`
verbatim, no re-expansion into the historical nine groups). -/
theorem thetaScaleFourMellinLinearSignal_eq_indexed_log_mass_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellLinearMoment
              (scaleSubBreak U i j)
              (scaleSubBreak U i (j + 1))
              (-∑ n ∈ Finset.Ico (j + 2) (i + 2), Real.log (p n)) := by
  rw [thetaScaleFourMellinLinearSignal_eq_indexed_linear_sum hU]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_or_eq_of_le (scaleSubBreak_step_nonneg U i j) with hlt | heq
  · have hji : j ≤ i := scaleSubBreak_nontrivial_inner_index_le_outer_index hlt
    rw [thetaScaleFourCellConstant_eq_neg_sum_log_primes
      (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ i + 1)]
  · rw [← heq, scaleCellLinearMoment_same, scaleCellLinearMoment_same]

/-! ## §1D–§1E — signed discrete Abel summation by parts (mission §7–§8)

Applied to the inner `j`-sum of the log-mass term, on the diagonal-dominated range
`M ≤ i + 1` where the exact kernel difference of §1F is valid at every step. -/

theorem inner_log_mass_sum_abel_by_parts
    {U : ℝ} {i M : ℕ} (hMi : M ≤ i + 1) :
    ∑ j ∈ Finset.range M,
        thetaScaleFourCellConstant (i + 1) (j + 1) *
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      =
    thetaScaleFourCellConstant (i + 1) M *
        (Real.log (scaleSubBreak U i M) - Real.log (scaleSubBreak U i 0))
      - ∑ j ∈ Finset.range (M - 1),
          Real.log (p (j + 2)) *
            (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0)) := by
  have hbyparts := Finset.sum_range_by_parts
    (fun j => thetaScaleFourCellConstant (i + 1) (j + 1))
    (fun j => Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j)) M
  simp only [smul_eq_mul] at hbyparts
  have hG : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      = Real.log (scaleSubBreak U i n) - Real.log (scaleSubBreak U i 0) :=
    fun n => Finset.sum_range_sub (fun j => Real.log (scaleSubBreak U i j)) n
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · simp [hM0]
  have hMsub1 : M - 1 + 1 = M := Nat.succ_pred_eq_of_pos hMpos
  simp only [hG] at hbyparts
  rw [hMsub1] at hbyparts
  have hdiff : ∀ j ∈ Finset.range (M - 1),
      thetaScaleFourCellConstant (i + 1) (j + 1 + 1) - thetaScaleFourCellConstant (i + 1) (j + 1)
        = Real.log (p (j + 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact thetaScaleFourCellConstant_succ_sub
      (m := i + 1) (k := j + 1) (by omega : 1 ≤ j + 1) (by omega : j + 1 + 1 ≤ i + 1)
  rw [Finset.sum_congr rfl (fun j hj => by
      rw [hdiff j hj] :
      (∀ j ∈ Finset.range (M - 1),
        (thetaScaleFourCellConstant (i + 1) (j + 1 + 1) - thetaScaleFourCellConstant (i + 1) (j + 1))
            * (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0))
          = Real.log (p (j + 2))
              * (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0))))]
    at hbyparts
  exact hbyparts

/-! ## §1H — uniformity in truncation (mission §11)

Every log-window weight in the Abel identity above is *uniformly* bounded by `log 2`,
independently of `U`, `i`, `j`: both endpoints of `scaleSubBreak` live in the fixed-ratio
window `[e^U, 2e^U]`. This is the exact, unconditional analogue of the mission's uniformity
requirement — no constant here explodes with the truncation. -/

theorem log_scaleSubBreak_diff_bound (U : ℝ) (i j k : ℕ) :
    |Real.log (scaleSubBreak U i j) - Real.log (scaleSubBreak U i k)| ≤ Real.log 2 := by
  have haj := scaleSubBreak_mem_window U i j
  have hak := scaleSubBreak_mem_window U i k
  have hUpos : 0 < Real.exp U := Real.exp_pos U
  have hlog2U : Real.log (2 * Real.exp U) = Real.log 2 + U := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hUpos), Real.log_exp]
  rw [abs_le]
  constructor
  · have h1 : Real.log (scaleSubBreak U i k) ≤ Real.log (2 * Real.exp U) :=
      Real.log_le_log (lt_of_lt_of_le hUpos hak.1) hak.2
    have h2 : Real.log (Real.exp U) ≤ Real.log (scaleSubBreak U i j) :=
      Real.log_le_log hUpos haj.1
    rw [Real.log_exp] at h2
    linarith [h1, h2, hlog2U]
  · have h1 : Real.log (scaleSubBreak U i j) ≤ Real.log (2 * Real.exp U) :=
      Real.log_le_log (lt_of_lt_of_le hUpos haj.1) haj.2
    have h2 : Real.log (Real.exp U) ≤ Real.log (scaleSubBreak U i k) :=
      Real.log_le_log hUpos hak.1
    rw [Real.log_exp] at h2
    linarith [h1, h2, hlog2U]

/-! ## §12 (mission) — the honest termwise bound, and why it is not the closure

Bounding the Abel identity termwise with the uniform §1H weight is legitimate (it does not
touch the signed recomposition of §1D–§1E — the cancellation inside the Abel identity itself
is already exact and unconditional).  What it destroys is the cancellation *across* the
`log p (j+2)` terms themselves: the resulting bound is only the trivial Chebyshev `θ`-scale
growth, not a uniform/polynomial/subexponential accumulation law.  This is reported precisely,
not asserted. -/

theorem inner_log_mass_sum_abs_le
    {U : ℝ} {i M : ℕ} (hMi : M ≤ i + 1) :
    |∑ j ∈ Finset.range M,
        thetaScaleFourCellConstant (i + 1) (j + 1) *
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))|
      ≤ Real.log 2 *
          (|thetaScaleFourCellConstant (i + 1) M|
            + ∑ j ∈ Finset.range (M - 1), Real.log (p (j + 2))) := by
  rw [inner_log_mass_sum_abel_by_parts hMi]
  have habs1 :
      |thetaScaleFourCellConstant (i + 1) M
          * (Real.log (scaleSubBreak U i M) - Real.log (scaleSubBreak U i 0))|
        ≤ |thetaScaleFourCellConstant (i + 1) M| * Real.log 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (log_scaleSubBreak_diff_bound U i M 0) (abs_nonneg _)
  have habs2 :
      |∑ j ∈ Finset.range (M - 1),
          Real.log (p (j + 2)) *
            (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0))|
        ≤ ∑ j ∈ Finset.range (M - 1), Real.log (p (j + 2)) * Real.log 2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hpnn : 0 ≤ Real.log (p (j + 2)) := by
      have h2 := two_le_p_real (j + 2)
      exact Real.log_nonneg (by linarith)
    rw [abs_mul, abs_of_nonneg hpnn]
    exact mul_le_mul_of_nonneg_left (log_scaleSubBreak_diff_bound U i (j + 1) 0) hpnn
  calc
    |thetaScaleFourCellConstant (i + 1) M
          * (Real.log (scaleSubBreak U i M) - Real.log (scaleSubBreak U i 0))
        - ∑ j ∈ Finset.range (M - 1),
            Real.log (p (j + 2)) *
              (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0))|
        ≤ |thetaScaleFourCellConstant (i + 1) M
              * (Real.log (scaleSubBreak U i M) - Real.log (scaleSubBreak U i 0))|
            + |∑ j ∈ Finset.range (M - 1),
                Real.log (p (j + 2)) *
                  (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0))| := by
          rw [sub_eq_add_neg]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_neg]
      _ ≤ |thetaScaleFourCellConstant (i + 1) M| * Real.log 2
            + ∑ j ∈ Finset.range (M - 1), Real.log (p (j + 2)) * Real.log 2 :=
          add_le_add habs1 habs2
      _ = Real.log 2 *
            (|thetaScaleFourCellConstant (i + 1) M|
              + ∑ j ∈ Finset.range (M - 1), Real.log (p (j + 2))) := by
          rw [← Finset.sum_mul]
          ring

/-! ## §2 — exact degenerate-tail elimination (mission §2)

`scaleSubBreak_nontrivial_inner_index_le_outer_index` already shows that a genuine
(strict) inner step can only occur for `j ≤ i`.  Consequently, for every `j ≥ i + 1` the
inner log-window increment is *exactly* zero (`scaleSubBreak_succ_eq_of_ge`), independently
of the outer horizon `M`.  This is the exact removal of the false rectangular tail demanded
by mission §2: the effective cutoff is `Mi := min M (i + 1)`, and no inequality is used. -/

/-- **Effective cutoff.**  The full inner sum over `range M` (with `M` the *actual*, outer-`i`
independent horizon `canonicalTHorizon U`) equals the same sum truncated at the exact
saturation index `min M (i + 1)`: every discarded term is identically zero, not merely
small. -/
theorem inner_log_mass_sum_eq_effective_cutoff
    (U : ℝ) (i M : ℕ) :
    ∑ j ∈ Finset.range M,
        thetaScaleFourCellConstant (i + 1) (j + 1) *
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      =
    ∑ j ∈ Finset.range (min M (i + 1)),
        thetaScaleFourCellConstant (i + 1) (j + 1) *
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j)) := by
  rcases lt_or_ge M (i + 1) with hlt | hle
  · rw [min_eq_left hlt.le]
  · have hMi : min M (i + 1) = i + 1 := min_eq_right hle
    rw [hMi]
    rw [show M = i + 1 + (M - (i + 1)) by omega]
    rw [Finset.sum_range_add]
    have hzero :
        ∑ j ∈ Finset.range (M - (i + 1)),
            thetaScaleFourCellConstant (i + 1) ((i + 1 + j) + 1) *
              (Real.log (scaleSubBreak U i ((i + 1 + j) + 1))
                - Real.log (scaleSubBreak U i (i + 1 + j)))
          = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hij : i + 1 ≤ i + 1 + j := by omega
      rw [scaleSubBreak_succ_eq_of_ge hij, sub_self, mul_zero]
    rw [hzero, add_zero]

/-! ## §3 — the signed Abel identity, generalized to every outer cell (mission §3)

`inner_log_mass_sum_abel_by_parts` was only stated for `M ≤ i + 1`.  Combined with the exact
cutoff of §2 (`min M (i + 1) ≤ i + 1` always), it now applies to the *actual* horizon
`M := canonicalTHorizon U`, for every outer index `i`, with no restriction and no new
inequality: the `M ≤ i + 1` obstruction is removed completely. -/

theorem inner_log_mass_sum_abel_by_parts_effective
    (U : ℝ) (i M : ℕ) :
    ∑ j ∈ Finset.range M,
        thetaScaleFourCellConstant (i + 1) (j + 1) *
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      =
    thetaScaleFourCellConstant (i + 1) (min M (i + 1)) *
        (Real.log (scaleSubBreak U i (min M (i + 1))) - Real.log (scaleSubBreak U i 0))
      - ∑ j ∈ Finset.range (min M (i + 1) - 1),
          Real.log (p (j + 2)) *
            (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0)) := by
  rw [inner_log_mass_sum_eq_effective_cutoff U i M]
  exact inner_log_mass_sum_abel_by_parts (min_le_right M (i + 1))

/-! ## §1 — the global triangular kernel exists canonically (continuation)

The coefficient of `Real.log (p (j + 2))` inside `inner_log_mass_sum_abel_by_parts_effective`,
summed over the outer index `i`, is a genuine finite arithmetic object that already exists
inside the compiled signed double sum: it does not need to be discovered, only extracted by
finite Fubini reindexing. This section defines it in two equivalent forms (a rectangular
indicator form, requiring no reindexing theorem to state, and a triangular `Finset.Ico` form)
and proves their equality, the domain equivalence, the generic triangular Fubini identity, its
arithmetic specialization, and the global signed kernel identity. -/

/-- **Triangular log weight.** The single-cell log-window increment inside the Abel identity,
isolated as its own two-index object. -/
noncomputable def triangularLogWeight (U : ℝ) (i j : ℕ) : ℝ :=
  Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i 0)

/-- **Rectangular (indicator) form of the global triangular kernel.** Sums `triangularLogWeight`
over every outer index `i` in `range N`, gated by the exact triangular condition `j < i`. This
form exists independently of any `Finset.Ico` reindexing theorem. -/
noncomputable def triangularLogKernelRect (U : ℝ) (N j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, if j < i then triangularLogWeight U i j else 0

/-- **Triangular (`Ico`) form of the global triangular kernel.** The simplified fibre form:
the same sum restricted directly to its true support `Ico (j+1) N`. -/
noncomputable def triangularLogKernel (U : ℝ) (N j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (j + 1) N, triangularLogWeight U i j

/-- The two forms of the kernel coincide: filtering `range N` by `j < i` is exactly `Ico (j+1)
N`. -/
theorem triangularLogKernelRect_eq_triangularLogKernel (U : ℝ) (N j : ℕ) :
    triangularLogKernelRect U N j = triangularLogKernel U N j := by
  unfold triangularLogKernelRect triangularLogKernel
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **Domain equivalence** for the effective inner range `range (min M (i+1) - 1)`: membership
is exactly the conjunction of the flat bound `j < M - 1` and the triangular bound `j < i`. -/
theorem mem_range_min_succ_sub_one_iff (j i M : ℕ) :
    j ∈ Finset.range (min M (i + 1) - 1) ↔ j ∈ Finset.range (M - 1) ∧ j < i := by
  simp only [Finset.mem_range]
  omega

/-- Generic helper: a `range`-sum gated by a `<` indicator equals the corresponding `Ico`-sum.
Used twice below (once transposed for the outer index, once directly for the arithmetic
specialization), stated once here to avoid duplication. -/
theorem sum_range_ite_lt_eq_sum_Ico {α : Type*} [AddCommMonoid α]
    (N j : ℕ) (g : ℕ → α) :
    ∑ i ∈ Finset.range N, (if j < i then g i else 0) = ∑ i ∈ Finset.Ico (j + 1) N, g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **Generic finite triangular Fubini identity.** The double sum over the exact truncated
triangular domain `range N ×ˢ range (min M (i+1) - 1)` equals the double sum over the
transposed rectangular-triangular domain `range (M-1) ×ˢ Ico (j+1) N`. Pure finite
combinatorics, no analysis, valid for any `AddCommMonoid`. -/
theorem sum_range_sum_range_min_pred_eq {α : Type*} [AddCommMonoid α]
    (N M : ℕ) (f : ℕ → ℕ → α) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (min M (i + 1) - 1), f i j
      = ∑ j ∈ Finset.range (M - 1), ∑ i ∈ Finset.Ico (j + 1) N, f i j := by
  have hstep1 : ∀ i, ∑ j ∈ Finset.range (min M (i + 1) - 1), f i j
      = ∑ j ∈ Finset.range (M - 1), if j < i then f i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [hstep1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => sum_range_ite_lt_eq_sum_Ico N j (fun i => f i j))

/-- **Arithmetic specialization of the triangular Fubini identity**, in rectangular-kernel
form: the exact signed double sum from `thetaScaleFourMellinLinearSignal_eq_indexed_log_mass_sum`
factors through `triangularLogKernelRect`. -/
theorem inner_double_sum_eq_triangular_kernelRect (U : ℝ) (N M : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (min M (i + 1) - 1),
        Real.log (p (j + 2)) * triangularLogWeight U i j
      = ∑ j ∈ Finset.range (M - 1),
          Real.log (p (j + 2)) * triangularLogKernelRect U N j := by
  have hgen := sum_range_sum_range_min_pred_eq N M
    (fun i j => Real.log (p (j + 2)) * triangularLogWeight U i j)
  rw [hgen]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold triangularLogKernelRect
  rw [Finset.mul_sum]
  rw [← sum_range_ite_lt_eq_sum_Ico N j (fun i => Real.log (p (j + 2)) * triangularLogWeight U i j)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hji : j < i
  · simp [hji]
  · simp [hji]

/-- **Arithmetic specialization of the triangular Fubini identity**, in the simplified
(`Ico`) kernel form: obtained from the rectangular form by
`triangularLogKernelRect_eq_triangularLogKernel`. No estimate, no absolute value — an exact
finite identity. -/
theorem inner_double_sum_eq_triangular_kernel (U : ℝ) (N M : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (min M (i + 1) - 1),
        Real.log (p (j + 2)) * triangularLogWeight U i j
      = ∑ j ∈ Finset.range (M - 1),
          Real.log (p (j + 2)) * triangularLogKernel U N j := by
  rw [inner_double_sum_eq_triangular_kernelRect]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [triangularLogKernelRect_eq_triangularLogKernel]

/-! ## §5 — the complete signed Abel chain with the kernel substituted (mission §5)

The `(3/4)*(b-a)` half of `scaleCellLinearMoment` telescopes trivially in `j`; the `C*(log b -
log a)` half is exactly the summand rewritten by `inner_log_mass_sum_abel_by_parts_effective`.
Composing the two and then summing over the outer index `i` exposes the global triangular
kernel via `inner_double_sum_eq_triangular_kernel`, with no square and no absolute value
anywhere in the identity. -/

/-- The `(3/4)(b-a)` part of the linear cell moment telescopes to a pure endpoint difference;
the `C*(log b - log a)` part is left untouched as the exact log-mass summand. -/
theorem scaleCellLinearMoment_sum_eq_endpoint_add_log_mass (U : ℝ) (i M : ℕ) :
    ∑ j ∈ Finset.range M,
        scaleCellLinearMoment (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1))
      = (3 / 4) * (scaleSubBreak U i M - scaleSubBreak U i 0)
        + ∑ j ∈ Finset.range M,
            thetaScaleFourCellConstant (i + 1) (j + 1) *
              (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j)) := by
  have hsplit : ∀ j,
      scaleCellLinearMoment (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
          (thetaScaleFourCellConstant (i + 1) (j + 1))
        = (3 / 4) * (scaleSubBreak U i (j + 1) - scaleSubBreak U i j)
          + thetaScaleFourCellConstant (i + 1) (j + 1) *
              (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j)) := by
    intro j; unfold scaleCellLinearMoment; ring
  simp only [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun j => scaleSubBreak U i j) M]

/-- **Global signed kernel identity** (mission §5, terminal deliverable of §§1–5). The complete
linear Mellin signal, decomposed into an exact affine endpoint term, an exact outer-Abel
endpoint term, and the global triangular kernel paired against the log-prime mass — no square,
no absolute value, every term explicit Lean syntax. -/
theorem thetaScaleFourMellinLinearSignal_eq_global_signed_kernel_identity
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          (3 / 4) * (scaleSubBreak U i (canonicalTHorizon U) - scaleSubBreak U i 0)
        + ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            thetaScaleFourCellConstant (i + 1) (min (canonicalTHorizon U) (i + 1)) *
              (Real.log (scaleSubBreak U i (min (canonicalTHorizon U) (i + 1)))
                - Real.log (scaleSubBreak U i 0))
        - ∑ j ∈ Finset.range (canonicalTHorizon U - 1),
            Real.log (p (j + 2)) * triangularLogKernel U (canonicalTHorizon (U + Real.log 2)) j := by
  set N : ℕ := canonicalTHorizon (U + Real.log 2) with hNdef
  set M : ℕ := canonicalTHorizon U with hMdef
  rw [thetaScaleFourMellinLinearSignal_eq_indexed_linear_sum hU]
  have hstep2 :
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          scaleCellLinearMoment (scaleSubBreak U i j) (scaleSubBreak U i (j + 1))
            (thetaScaleFourCellConstant (i + 1) (j + 1))
        = ∑ i ∈ Finset.range N, (3 / 4) * (scaleSubBreak U i M - scaleSubBreak U i 0)
          + ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
              thetaScaleFourCellConstant (i + 1) (j + 1) *
                (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl
      (fun i _ => scaleCellLinearMoment_sum_eq_endpoint_add_log_mass U i M)
  rw [hstep2]
  have hstep3 : ∀ i,
      ∑ j ∈ Finset.range M,
          thetaScaleFourCellConstant (i + 1) (j + 1) *
            (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
        = thetaScaleFourCellConstant (i + 1) (min M (i + 1)) *
              (Real.log (scaleSubBreak U i (min M (i + 1))) - Real.log (scaleSubBreak U i 0))
          - ∑ j ∈ Finset.range (min M (i + 1) - 1),
              Real.log (p (j + 2)) * triangularLogWeight U i j :=
    fun i => inner_log_mass_sum_abel_by_parts_effective U i M
  simp only [hstep3]
  rw [Finset.sum_sub_distrib, inner_double_sum_eq_triangular_kernel]
  ring

/-! ## §7 — the exact first difference of the kernel (mission §7)

`triangularLogKernel U N j = ∑ i ∈ Ico (j+1) N, G i j` with `G := triangularLogWeight U`.
Splitting off the bottom index `j+1` from `K j` and comparing against `K (j+1)` (whose support
starts one later) produces the exact forward difference: the *entering* term `G (j+1) j` leaves
with a sign flip, and every persistent index contributes its own inner difference. -/

theorem triangularLogKernel_succ_sub (U : ℝ) {N j : ℕ} (hN : j + 2 ≤ N) :
    triangularLogKernel U N (j + 1) - triangularLogKernel U N j
      = - triangularLogWeight U (j + 1) j
        + ∑ i ∈ Finset.Ico (j + 2) N,
            (triangularLogWeight U i (j + 1) - triangularLogWeight U i j) := by
  unfold triangularLogKernel
  have hbot : ∑ i ∈ Finset.Ico (j + 1) N, triangularLogWeight U i j
      = triangularLogWeight U (j + 1) j
        + ∑ i ∈ Finset.Ico (j + 2) N, triangularLogWeight U i j :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  rw [hbot, Finset.sum_sub_distrib]
  ring

/-- **Arithmetic simplification of the persistent-index weight difference.** Both endpoints of
`triangularLogWeight` share the same reference `scaleSubBreak U i 0`, so it cancels exactly:
the inner difference is a single adjacent `scaleSubBreak` log-window increment. -/
theorem triangularLogWeight_succ_sub (U : ℝ) (i j : ℕ) :
    triangularLogWeight U i (j + 1) - triangularLogWeight U i j
      = Real.log (scaleSubBreak U i (j + 2)) - Real.log (scaleSubBreak U i (j + 1)) := by
  unfold triangularLogWeight; ring

/-- **First difference, fully arithmetically simplified** (terminal form of mission §7): the
entering term plus a sum of adjacent `scaleSubBreak` log-window increments, no reference to
`scaleSubBreak U i 0` remaining inside the sum. -/
theorem triangularLogKernel_succ_sub_simplified (U : ℝ) {N j : ℕ} (hN : j + 2 ≤ N) :
    triangularLogKernel U N (j + 1) - triangularLogKernel U N j
      = - triangularLogWeight U (j + 1) j
        + ∑ i ∈ Finset.Ico (j + 2) N,
            (Real.log (scaleSubBreak U i (j + 2)) - Real.log (scaleSubBreak U i (j + 1))) := by
  rw [triangularLogKernel_succ_sub U hN]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => triangularLogWeight_succ_sub U i j)

/-! ## §8 — the exact second difference of the kernel (mission §8)

Applying `triangularLogKernel_succ_sub` at `j` and at `j+1` and subtracting exposes the second
forward difference: two entering terms (`G(j+1,j)` and `G(j+2,j)`) with sign `+1`, one term
`G(j+2,j+1)` with sign `-2` (it enters the `j+1`-difference and is also the newly-split bottom
element of the `j`-difference's tail sum), and a genuine second-difference sum over the
persistent indices `i ≥ j+3`. -/

theorem triangularLogKernel_second_diff (U : ℝ) {N j : ℕ} (hN : j + 3 ≤ N) :
    triangularLogKernel U N (j + 2) - 2 * triangularLogKernel U N (j + 1)
        + triangularLogKernel U N j
      = triangularLogWeight U (j + 1) j + triangularLogWeight U (j + 2) j
          - 2 * triangularLogWeight U (j + 2) (j + 1)
        + ∑ i ∈ Finset.Ico (j + 3) N,
            (triangularLogWeight U i (j + 2) - 2 * triangularLogWeight U i (j + 1)
              + triangularLogWeight U i j) := by
  have hd1 := triangularLogKernel_succ_sub U (N := N) (j := j) (by omega)
  have hd2 := triangularLogKernel_succ_sub U (N := N) (j := j + 1) (by omega)
  have hsplit : ∑ i ∈ Finset.Ico (j + 2) N,
        (triangularLogWeight U i (j + 1) - triangularLogWeight U i j)
      = (triangularLogWeight U (j + 2) (j + 1) - triangularLogWeight U (j + 2) j)
        + ∑ i ∈ Finset.Ico (j + 3) N,
            (triangularLogWeight U i (j + 1) - triangularLogWeight U i j) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega)
      (fun i => triangularLogWeight U i (j + 1) - triangularLogWeight U i j)
  have hcomb : (∑ i ∈ Finset.Ico (j + 3) N,
        (triangularLogWeight U i (j + 2) - triangularLogWeight U i (j + 1)))
      - ∑ i ∈ Finset.Ico (j + 3) N,
          (triangularLogWeight U i (j + 1) - triangularLogWeight U i j)
      = ∑ i ∈ Finset.Ico (j + 3) N,
          (triangularLogWeight U i (j + 2) - 2 * triangularLogWeight U i (j + 1)
            + triangularLogWeight U i j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hd2' : triangularLogKernel U N (j + 2) - triangularLogKernel U N (j + 1)
      = - triangularLogWeight U (j + 2) (j + 1)
        + ∑ i ∈ Finset.Ico (j + 3) N,
            (triangularLogWeight U i (j + 2) - triangularLogWeight U i (j + 1)) := hd2
  have hgoal :
      (triangularLogKernel U N (j + 2) - triangularLogKernel U N (j + 1))
        - (triangularLogKernel U N (j + 1) - triangularLogKernel U N j)
      = triangularLogWeight U (j + 1) j + triangularLogWeight U (j + 2) j
          - 2 * triangularLogWeight U (j + 2) (j + 1)
        + ∑ i ∈ Finset.Ico (j + 3) N,
            (triangularLogWeight U i (j + 2) - 2 * triangularLogWeight U i (j + 1)
              + triangularLogWeight U i j) := by
    rw [hd2', hd1, hsplit, ← hcomb]
    ring
  linarith [hgoal]

/-! ## §9 — the second Abel transform (mission §9)

The outer log-prime mass `∑ j, log(p(j+2)) * K j` is itself summed by parts, exactly as in
`inner_log_mass_sum_abel_by_parts`, but now with the roles reversed: the *kernel* `K` plays the
role of the by-parts coefficient function and the cumulative *prime-log mass* plays the role of
the partial-sum function `G`. -/

/-- **Cumulative prime-log mass.** The exact partial sum of `log (p (r+2))`, i.e. the discrete
antiderivative whose forward difference is a single log-prime term. -/
noncomputable def logPrimePrefix (J : ℕ) : ℝ :=
  ∑ r ∈ Finset.range J, Real.log (p (r + 2))

theorem logPrimePrefix_succ_sub (J : ℕ) :
    logPrimePrefix (J + 1) - logPrimePrefix J = Real.log (p (J + 2)) := by
  unfold logPrimePrefix
  rw [Finset.sum_range_succ]
  ring

/-- **Second Abel identity.** Finite summation by parts of the log-prime-weighted kernel sum,
with the kernel `K` as the by-parts coefficient and `logPrimePrefix` as the exact partial-sum
function of `log (p (·+2))`. No estimate, no absolute value. -/
theorem triangularLogKernel_second_abel (U : ℝ) (N n : ℕ) :
    ∑ j ∈ Finset.range n, Real.log (p (j + 2)) * triangularLogKernel U N j
      = logPrimePrefix n * triangularLogKernel U N (n - 1)
        - ∑ i ∈ Finset.range (n - 1),
            logPrimePrefix (i + 1) *
              (triangularLogKernel U N (i + 1) - triangularLogKernel U N i) := by
  have hbyparts := Finset.sum_range_by_parts
    (fun j => triangularLogKernel U N j) (fun j => Real.log (p (j + 2))) n
  simp only [smul_eq_mul] at hbyparts
  have hGeq : ∀ m, ∑ i ∈ Finset.range m, Real.log (p (i + 2)) = logPrimePrefix m := fun _ => rfl
  simp only [hGeq] at hbyparts
  calc ∑ j ∈ Finset.range n, Real.log (p (j + 2)) * triangularLogKernel U N j
      = ∑ j ∈ Finset.range n, triangularLogKernel U N j * Real.log (p (j + 2)) :=
        Finset.sum_congr rfl (fun j _ => by ring)
    _ = triangularLogKernel U N (n - 1) * logPrimePrefix n
          - ∑ i ∈ Finset.range (n - 1),
              (triangularLogKernel U N (i + 1) - triangularLogKernel U N i)
                * logPrimePrefix (i + 1) := hbyparts
    _ = logPrimePrefix n * triangularLogKernel U N (n - 1)
          - ∑ i ∈ Finset.range (n - 1),
              logPrimePrefix (i + 1)
                * (triangularLogKernel U N (i + 1) - triangularLogKernel U N i) := by
        rw [mul_comm (triangularLogKernel U N (n - 1))]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Doubly Abel-transformed global signed identity** (terminal deliverable of mission §9,
composing §5 and §9): the outer log-prime-weighted kernel sum inside the global signed kernel
identity is itself replaced by its exact second-Abel-transformed form. Every remaining term is
an explicit finite Lean expression; no square, no absolute value, no estimate anywhere. -/
theorem thetaScaleFourMellinLinearSignal_eq_double_abel_identity
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          (3 / 4) * (scaleSubBreak U i (canonicalTHorizon U) - scaleSubBreak U i 0)
        + ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            thetaScaleFourCellConstant (i + 1) (min (canonicalTHorizon U) (i + 1)) *
              (Real.log (scaleSubBreak U i (min (canonicalTHorizon U) (i + 1)))
                - Real.log (scaleSubBreak U i 0))
        - (logPrimePrefix (canonicalTHorizon U - 1) *
              triangularLogKernel U (canonicalTHorizon (U + Real.log 2))
                (canonicalTHorizon U - 1 - 1)
            - ∑ i ∈ Finset.range (canonicalTHorizon U - 1 - 1),
                logPrimePrefix (i + 1) *
                  (triangularLogKernel U (canonicalTHorizon (U + Real.log 2)) (i + 1)
                    - triangularLogKernel U (canonicalTHorizon (U + Real.log 2)) i)) := by
  rw [thetaScaleFourMellinLinearSignal_eq_global_signed_kernel_identity hU,
    triangularLogKernel_second_abel U (canonicalTHorizon (U + Real.log 2)) (canonicalTHorizon U - 1)]

/-! ## §10 — the eight mandatory mechanism tests on the compiled kernel (mission §10)

Every test below concerns the same canonical object `triangularLogKernel`/`triangularLogWeight`
constructed and analyzed in §§1–9. Each is either compiled to an exact theorem (`HOLDS`) or
compiled to an exact theorem exposing precisely why it does not close the bound (`FAILED`, with
the honest quantitative diagnostic still an exact statement), or, where the object genuinely
underdetermines a sign or magnitude with no further hypothesis, left explicitly `OPEN` with the
exact undetermined quantity displayed (no vacuous claim). -/

/-- **M1 — exact telescoping.** `K` telescopes in `j`, as does any real sequence: this is a
generic fact about finite differences (`Finset.sum_range_sub`), not a kernel-specific
phenomenon. Recorded exactly, not asserted. -/
theorem M1_triangularLogKernel_telescopes (U : ℝ) (N n : ℕ) :
    ∑ j ∈ Finset.range n, (triangularLogKernel U N (j + 1) - triangularLogKernel U N j)
      = triangularLogKernel U N n - triangularLogKernel U N 0 :=
  Finset.sum_range_sub (fun j => triangularLogKernel U N j) n

/-- Per-term uniform bound on `triangularLogWeight`, reusing `log_scaleSubBreak_diff_bound`
verbatim: the weight is exactly the log-window increment against the fixed reference
`scaleSubBreak U i 0`, both inside the ratio-`2` window. -/
theorem triangularLogWeight_abs_le (U : ℝ) (i j : ℕ) :
    |triangularLogWeight U i j| ≤ Real.log 2 := by
  unfold triangularLogWeight
  exact log_scaleSubBreak_diff_bound U i (j + 1) 0

/-- **M2 — uniform total variation, tested and FAILED exactly.** The termwise bound aggregates
to a kernel bound growing with the truncation cardinality `N - (j+1)`: not uniform in `N`. The
exact multiplicity, not the per-term constant, is the obstruction (cf. §12 of the original
prototype, now localized to the kernel itself). -/
theorem M2_triangularLogKernel_abs_le (U : ℝ) (N j : ℕ) :
    |triangularLogKernel U N j| ≤ (N - (j + 1) : ℕ) * Real.log 2 := by
  unfold triangularLogKernel
  calc |∑ i ∈ Finset.Ico (j + 1) N, triangularLogWeight U i j|
      ≤ ∑ i ∈ Finset.Ico (j + 1) N, |triangularLogWeight U i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico (j + 1) N, Real.log 2 :=
        Finset.sum_le_sum (fun i _ => triangularLogWeight_abs_le U i j)
    _ = (N - (j + 1) : ℕ) * Real.log 2 := by
        simp [Finset.sum_const, Nat.card_Ico]

/-- **M3 — weak polynomial (linear) variation, tested and HOLDS as a direct corollary of M2.**
`K` is bounded by a *degree-1 polynomial* in the horizon `N`, uniformly in `j`: strictly weaker
than uniform boundedness, but an honest non-vacuous polynomial control. -/
theorem M3_triangularLogKernel_linear_in_N (U : ℝ) (N j : ℕ) :
    |triangularLogKernel U N j| ≤ (N : ℝ) * Real.log 2 := by
  refine le_trans (M2_triangularLogKernel_abs_le U N j) ?_
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have : ((N - (j + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
    have := Nat.sub_le N (j + 1)
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right this hlog2

/-- **M4 — signed multi-scale Chasles decomposition, tested and HOLDS exactly.** The kernel at
horizon `N` splits additively across any intermediate horizon `N'`: an exact, unconditional
consequence of `Ico (j+1) N = Ico (j+1) N' ∪ Ico N' N` for `j+1 ≤ N' ≤ N`. -/
theorem M4_triangularLogKernel_chasles (U : ℝ) {N N' j : ℕ}
    (h1 : j + 1 ≤ N') (h2 : N' ≤ N) :
    triangularLogKernel U N j
      = triangularLogKernel U N' j + ∑ i ∈ Finset.Ico N' N, triangularLogWeight U i j := by
  unfold triangularLogKernel
  rw [← Finset.sum_Ico_consecutive (fun i => triangularLogWeight U i j) h1 h2]

/-- **M5 — endpoint absorption beyond the horizon, tested and HOLDS exactly.** Once the outer
horizon `N` no longer exceeds `j + 1`, the fibre `Ico (j+1) N` is empty and the kernel vanishes
identically — not merely small. -/
theorem M5_triangularLogKernel_eq_zero_of_ge (U : ℝ) {N j : ℕ} (h : N ≤ j + 1) :
    triangularLogKernel U N j = 0 := by
  unfold triangularLogKernel
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- **S1 — local semiconvexity of the second difference, tested and left OPEN exactly.** The
exact second difference is fully computed in `triangularLogKernel_second_diff`; its *sign* is
not determined by any fact proved so far (it depends on the sign of the persistent-index second
difference of `triangularLogWeight`, which is itself an unconstrained function of
`scaleSubBreak`). This is recorded as the precise open quantity, not asserted either way. -/
theorem S1_second_diff_sign_undetermined_statement (U : ℝ) (i j : ℕ) :
    triangularLogWeight U i (j + 2) - 2 * triangularLogWeight U i (j + 1) + triangularLogWeight U i j
      = Real.log (scaleSubBreak U i (j + 3)) - 2 * Real.log (scaleSubBreak U i (j + 2))
          + Real.log (scaleSubBreak U i (j + 1)) := by
  unfold triangularLogWeight; ring

/-- **S2 — localization and exact gluing, tested and HOLDS exactly.** The kernel's dependence
on the outer index is exactly and only through the finite set `Ico (j+1) N`: no term outside
this window contributes, and every term inside contributes exactly once (immediate from the
definition, recorded as its own statement for the mechanism-test ledger). -/
theorem S2_triangularLogKernel_support (U : ℝ) (N j : ℕ) :
    triangularLogKernel U N j = ∑ i ∈ Finset.Ico (j + 1) N, triangularLogWeight U i j := rfl

/-- **S3 — stability of the termwise constant, tested and HOLDS exactly.** The bound constant
`log 2` in `triangularLogWeight_abs_le` is literally independent of `U`, `i`, and `j`: the M2
obstruction is combinatorial (growing multiplicity), never a degrading constant. -/
theorem S3_triangularLogWeight_constant_uniform :
    ∀ U i j, |triangularLogWeight U i j| ≤ Real.log 2 := triangularLogWeight_abs_le

/-! ## §11 — post-second-Abel global recomposition (mission §5-§6, continuation)

The object demanded by the follow-up mission is no longer `triangularLogKernel` in isolation:
it is the complete signed expression obtained by substituting the EXACT first difference of the
kernel (`triangularLogKernel_succ_sub_simplified`, §7) into the second-Abel remainder sum
(`triangularLogKernel_second_abel`, §9). This section performs exactly that substitution, then
Fubini-reindexes the resulting double sum to expose the genuine coupling between the outer
log-prime-prefix weight and the persistent-index `scaleSubBreak` differences — before any
absolute value, before any square. -/

/-- **DIAGONAL/BULK split of the second-Abel remainder** (mission §5, first exact obligation).
Substituting `triangularLogKernel_succ_sub_simplified` into
`∑ i, logPrimePrefix (i+1) * (K(i+1) - K(i))` separates the single entering term at each `i`
(DIAGONAL) from the genuine multi-index persistent-difference remainder (BULK). No estimate, no
absolute value. -/
theorem second_abel_remainder_diagonal_bulk_split
    (U : ℝ) {N n : ℕ} (hn : n + 1 ≤ N) :
    ∑ i ∈ Finset.range n,
        logPrimePrefix (i + 1) *
          (triangularLogKernel U N (i + 1) - triangularLogKernel U N i)
      = - ∑ i ∈ Finset.range n, logPrimePrefix (i + 1) * triangularLogWeight U (i + 1) i
        + ∑ i ∈ Finset.range n,
            logPrimePrefix (i + 1) *
              ∑ k ∈ Finset.Ico (i + 2) N,
                (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))) := by
  have hstep : ∀ i ∈ Finset.range n,
      logPrimePrefix (i + 1) *
          (triangularLogKernel U N (i + 1) - triangularLogKernel U N i)
        = - (logPrimePrefix (i + 1) * triangularLogWeight U (i + 1) i)
          + logPrimePrefix (i + 1) *
              ∑ k ∈ Finset.Ico (i + 2) N,
                (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [triangularLogKernel_succ_sub_simplified U (by omega : i + 2 ≤ N)]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_neg_distrib]

/-- **Generic finite Fubini swap for a shifted-`Ico` double sum.** The domain
`{(i,k) : i < n, i+2 ≤ k < N}` reindexed by `k` first: pure finite combinatorics, valid for any
`AddCommMonoid`, no analysis. -/
theorem sum_range_sum_Ico_add_two_eq {α : Type*} [AddCommMonoid α]
    (n N : ℕ) (g : ℕ → ℕ → α) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico (i + 2) N, g i k
      = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (min n (k - 1)), g i k := by
  have hstep1 : ∀ i, ∑ k ∈ Finset.Ico (i + 2) N, g i k
      = ∑ k ∈ Finset.range N, if i + 1 < k then g i k else 0 :=
    fun i => (sum_range_ite_lt_eq_sum_Ico N (i + 1) (g i)).symm
  simp only [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **Column-reindexed BULK term** (mission §6, "kernel global réellement couplé"). The bulk
double sum, viewed by outer column index `k`: for each `k`, the inner sum runs over the exact
effective truncation `min n (k-1)` — no inequality, an exact finite Fubini reindex. -/
theorem bulk_term_eq_column_sum (U : ℝ) (n N : ℕ) :
    ∑ i ∈ Finset.range n,
        logPrimePrefix (i + 1) *
          ∑ k ∈ Finset.Ico (i + 2) N,
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
      = ∑ k ∈ Finset.range N,
          ∑ i ∈ Finset.range (min n (k - 1)),
            logPrimePrefix (i + 1) *
              (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))) := by
  have hlhs : ∀ i, logPrimePrefix (i + 1) *
        ∑ k ∈ Finset.Ico (i + 2) N,
          (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
      = ∑ k ∈ Finset.Ico (i + 2) N,
          logPrimePrefix (i + 1) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))) :=
    fun i => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl (fun i _ => hlhs i)]
  exact sum_range_sum_Ico_add_two_eq n N
    (fun i k => logPrimePrefix (i + 1) *
      (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))))

/-- **Third Abel identity, per column** (mission §6/§13: "un second Abel sur `log p`... utiliser
`log p` comme incrément exact de la masse theta"). Exactly the same by-parts mechanism as
`inner_log_mass_sum_abel_by_parts` and `triangularLogKernel_second_abel`, applied a third time:
the coefficient `logPrimePrefix` now plays the by-parts role, and its own forward difference is
again a single `log p` (`logPrimePrefix_succ_sub`). No estimate, no absolute value: a further
exact finite identity, not a new hypothesis. -/
theorem column_inner_sum_third_abel (U : ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.range m,
        logPrimePrefix (i + 1) *
          (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
      =
    logPrimePrefix m *
        (Real.log (scaleSubBreak U k (m + 1)) - Real.log (scaleSubBreak U k 1))
      - ∑ i ∈ Finset.range (m - 1),
          Real.log (p (i + 3)) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1)) := by
  have hbyparts := Finset.sum_range_by_parts
    (fun i => logPrimePrefix (i + 1))
    (fun i => Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))) m
  simp only [smul_eq_mul] at hbyparts
  have hG : ∀ r : ℕ,
      ∑ i ∈ Finset.range r,
        (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
      = Real.log (scaleSubBreak U k (r + 1)) - Real.log (scaleSubBreak U k 1) := by
    intro r
    have hsub := Finset.sum_range_sub (fun i => Real.log (scaleSubBreak U k (i + 1))) r
    simpa using hsub
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  have hmsub1 : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos hmpos
  simp only [hG] at hbyparts
  rw [hmsub1] at hbyparts
  have hdiff : ∀ i ∈ Finset.range (m - 1),
      (logPrimePrefix (i + 1 + 1) - logPrimePrefix (i + 1))
          * (Real.log (scaleSubBreak U k (i + 1 + 1)) - Real.log (scaleSubBreak U k 1))
        = Real.log (p (i + 3)) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1)) := by
    intro i _
    have hpd : logPrimePrefix (i + 1 + 1) - logPrimePrefix (i + 1) = Real.log (p (i + 3)) := by
      have := logPrimePrefix_succ_sub (i + 1)
      simpa using this
    rw [hpd]
  rw [Finset.sum_congr rfl hdiff] at hbyparts
  exact hbyparts

/-- **Fully third-Abel-transformed column sum** (composing `bulk_term_eq_column_sum` and
`column_inner_sum_third_abel`): the BULK term of the diagonal/bulk split, expressed with every
inner `i`-sum already Abel-transformed a third time. This is the exact object mission §6 calls
"le kernel global réellement couplé": no square, no absolute value, every remaining quantity an
explicit finite Lean expression. -/
theorem bulk_term_eq_third_abel_column_sum (U : ℝ) (n N : ℕ) :
    ∑ i ∈ Finset.range n,
        logPrimePrefix (i + 1) *
          ∑ k ∈ Finset.Ico (i + 2) N,
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
      = ∑ k ∈ Finset.range N,
          (logPrimePrefix (min n (k - 1)) *
              (Real.log (scaleSubBreak U k (min n (k - 1) + 1)) - Real.log (scaleSubBreak U k 1))
            - ∑ i ∈ Finset.range (min n (k - 1) - 1),
                Real.log (p (i + 3)) *
                  (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1))) := by
  rw [bulk_term_eq_column_sum]
  exact Finset.sum_congr rfl (fun k _ => column_inner_sum_third_abel U k (min n (k - 1)))

/-- **Brique B — complete post-third-Abel global signed recomposition** (`RH_MASTER_SOLUTION.md`
§5, Brique B). Composes `thetaScaleFourMellinLinearSignal_eq_double_abel_identity`,
`second_abel_remainder_diagonal_bulk_split`, and `bulk_term_eq_third_abel_column_sum` into a
single exact identity: AFFINE_ENDPOINT + CELL_LOG_MASS − BOUNDARY_DIAGONAL − DIAGONAL_SUM +
COLUMN_BOUNDARY_SUM − COLUMN_REMAINDER_SUM. No estimate, no absolute value, no square anywhere;
every remaining quantity is an explicit finite Lean expression. This is a pure algebraic
recomposition of already-proved identities, not a new arithmetic estimate: it does not by itself
establish any local synthetic property, second-difference sign, or energy-dissipation bound on
the recomposed object (those remain open, tracked separately as V1–V8). -/
theorem thetaScaleFourMellinLinearSignal_eq_completeGlobalSignedObject
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinLinearSignal U
      = (∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            (3 / 4) * (scaleSubBreak U i (canonicalTHorizon U) - scaleSubBreak U i 0)
          + ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              thetaScaleFourCellConstant (i + 1) (min (canonicalTHorizon U) (i + 1)) *
                (Real.log (scaleSubBreak U i (min (canonicalTHorizon U) (i + 1)))
                  - Real.log (scaleSubBreak U i 0)))
        - logPrimePrefix (canonicalTHorizon U - 1) *
            triangularLogKernel U (canonicalTHorizon (U + Real.log 2))
              (canonicalTHorizon U - 1 - 1)
        - ∑ i ∈ Finset.range (canonicalTHorizon U - 1 - 1),
            logPrimePrefix (i + 1) * triangularLogWeight U (i + 1) i
        + ∑ k ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            (logPrimePrefix (min (canonicalTHorizon U - 1 - 1) (k - 1)) *
                (Real.log (scaleSubBreak U k (min (canonicalTHorizon U - 1 - 1) (k - 1) + 1))
                  - Real.log (scaleSubBreak U k 1))
              - ∑ i ∈ Finset.range (min (canonicalTHorizon U - 1 - 1) (k - 1) - 1),
                  Real.log (p (i + 3)) *
                    (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1))) := by
  have hn0N0 : (canonicalTHorizon U - 1 - 1) + 1 ≤ canonicalTHorizon (U + Real.log 2) := by
    have hmono : canonicalTHorizon U ≤ canonicalTHorizon (U + Real.log 2) := by
      unfold canonicalTHorizon
      exact Nat.ceil_le_ceil (Real.exp_le_exp.mpr
        (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]))
    have hUge : (12 : ℕ) ≤ canonicalTHorizon U := by
      unfold canonicalTHorizon
      have h12 : (12 : ℝ) ≤ Real.exp U := by
        have := Real.exp_log (show (0:ℝ) < 12 by norm_num)
        rw [← this]
        exact Real.exp_le_exp.mpr hU
      have := Nat.ceil_le_ceil h12
      simpa using this
    omega
  rw [thetaScaleFourMellinLinearSignal_eq_double_abel_identity hU,
    second_abel_remainder_diagonal_bulk_split U hn0N0,
    bulk_term_eq_third_abel_column_sum]
  ring

/-! ## §12 — the exact resistant object: structural self-similarity, tested and identified

Every per-column term produced by `column_inner_sum_third_abel` has EXACTLY the shape of
`inner_log_mass_sum_abel_by_parts`'s own conclusion: a coefficient (`logPrimePrefix` in place of
`thetaScaleFourCellConstant`) times a log-window difference, minus a further sum of
`log p (·)` weighted log-window differences. The third Abel transform does not reduce the
object to a strictly simpler shape; it reproduces an isomorphic instance of the very sum family
this file started from. This is recorded as an exact, checkable growth fact rather than an
assertion: `logPrimePrefix` itself is unconditionally unbounded (indeed grows at least
linearly), so no purely combinatorial (square-free, absolute-value-free) recomposition of this
family can produce a uniform bound without a genuine new arithmetic growth estimate. -/

/-- **`logPrimePrefix` is unconditionally unbounded (linear lower bound).** Every term
`log (p (r+2))` is at least `log 2` (`two_le_p_real`), so the prefix sum grows without bound.
This is the exact reason M2's failure (§10) recurs one level deeper: the very coefficient
(`logPrimePrefix`) that the third Abel transform introduces as the new "cell constant" is
itself already unbounded, before any further recomposition is attempted. -/
theorem logPrimePrefix_ge_linear (J : ℕ) : (J : ℝ) * Real.log 2 ≤ logPrimePrefix J := by
  unfold logPrimePrefix
  have hterm : ∀ r ∈ Finset.range J, Real.log 2 ≤ Real.log (p (r + 2)) :=
    fun r _ => Real.log_le_log (by norm_num) (two_le_p_real (r + 2))
  calc (J : ℝ) * Real.log 2 = ∑ _r ∈ Finset.range J, Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ ∑ r ∈ Finset.range J, Real.log (p (r + 2)) := Finset.sum_le_sum hterm

/-- **G2 (global first difference), tested and computed exactly.** The per-column third-Abel
term's dependence on the truncation `m` has an exact forward difference: a SINGLE boundary term,
`logPrimePrefix (m+1) * (SSB(m+2) - SSB(m+1))` — the `log p (m+2)`-weighted correction that a
naive by-parts intuition might expect turns out to cancel exactly against the
`logPrimePrefix (m) → logPrimePrefix (m+1)` update, leaving no separate additive term. This
mirrors `thetaScaleFourCellConstant_succ_sub` one level up: the persistent-index structure is
preserved, not merely analogous, and the exact cancellation is itself informative (it is the
reason the per-column object cannot be told apart, by its own first difference, from the
original one-level kernel). -/
theorem column_inner_sum_third_abel_succ_sub (U : ℝ) (k m : ℕ) (hm : 1 ≤ m) :
    (logPrimePrefix (m + 1) *
        (Real.log (scaleSubBreak U k (m + 2)) - Real.log (scaleSubBreak U k 1))
      - ∑ i ∈ Finset.range m,
          Real.log (p (i + 3)) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1)))
      -
    (logPrimePrefix m *
        (Real.log (scaleSubBreak U k (m + 1)) - Real.log (scaleSubBreak U k 1))
      - ∑ i ∈ Finset.range (m - 1),
          Real.log (p (i + 3)) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k 1)))
      =
    logPrimePrefix (m + 1) *
          (Real.log (scaleSubBreak U k (m + 2)) - Real.log (scaleSubBreak U k (m + 1))) := by
  obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  subst hr
  simp only [Nat.add_sub_cancel]
  have h1 := column_inner_sum_third_abel U k (r + 1 + 1)
  have h2 := column_inner_sum_third_abel U k (r + 1)
  simp only [Nat.add_sub_cancel] at h1 h2
  have hm2 : r + 1 + 1 = r + 2 := by ring
  rw [hm2] at h1
  have hLHSdiff :
      (∑ i ∈ Finset.range (r + 2),
          logPrimePrefix (i + 1) *
            (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1))))
        - ∑ i ∈ Finset.range (r + 1),
            logPrimePrefix (i + 1) *
              (Real.log (scaleSubBreak U k (i + 2)) - Real.log (scaleSubBreak U k (i + 1)))
        = logPrimePrefix (r + 1 + 1) *
            (Real.log (scaleSubBreak U k (r + 1 + 2)) - Real.log (scaleSubBreak U k (r + 1 + 1))) := by
    rw [show r + 2 = r + 1 + 1 from by ring, Finset.sum_range_succ]
    ring
  rw [hm2] at hLHSdiff
  rw [h1, h2] at hLHSdiff
  have htail : ∑ x ∈ Finset.range (r + 1),
      Real.log (p (x + 3)) *
        (Real.log (scaleSubBreak U k (x + 2)) - Real.log (scaleSubBreak U k 1))
      = (∑ x ∈ Finset.range r,
            Real.log (p (x + 3)) *
              (Real.log (scaleSubBreak U k (x + 2)) - Real.log (scaleSubBreak U k 1)))
        + Real.log (p (r + 3)) *
            (Real.log (scaleSubBreak U k (r + 2)) - Real.log (scaleSubBreak U k 1)) :=
    Finset.sum_range_succ _ r
  rw [htail] at hLHSdiff ⊢
  have hpd : logPrimePrefix (r + 1 + 1) - logPrimePrefix (r + 1) = Real.log (p (r + 1 + 2)) :=
    logPrimePrefix_succ_sub (r + 1)
  have hlog : logPrimePrefix (r + 1 + 1) = logPrimePrefix (r + 1) + Real.log (p (r + 1 + 2)) := by
    linarith
  rw [hlog] at hLHSdiff ⊢
  have hp3 : r + 1 + 2 = r + 3 := by ring
  rw [hp3] at hLHSdiff ⊢
  linear_combination hLHSdiff

/-! ## §13 — B1: inverse sufficiency certificate for the quadratic energy

`RH_MASTER_SOLUTION.md` §5, B1. The certificate must be finite, arithmetic, signed, formulated
on primes/cells, independent of zeros and `ρ`, and sufficient to control
`thetaScaleFourMellinEnergy`. It must not be defined at the level of
`projectedAnnularStep`/`canonicalThetaZeroMode`/`ProjectedAnnularScaleFourAccumulation`/`ρ.re`
(the rejected candidate, see the header of `Round26B4ProjectedAnnularForcingPrototype.lean`).

The exact finite quadratic representative `thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum`
and the exact finite linear representative `thetaScaleFourMellinLinearSignal_eq_indexed_log_mass_sum`
share the *same* per-cell parameter: `thetaScaleFourCellConstant (i+1) (j+1) = -∑ log p_n`, a
finite signed sum of prime logarithms, with no `ρ`, no zero, no projected accumulation. Because
`scaleCellQuadraticForm a b C` is an *exact* closed algebraic form in `C` (not an estimate), a
pointwise family bound on this single arithmetic constant is already sufficient, by exact
substitution, to bound the whole quadratic energy: no separate independent control of the energy
is required. This is the invalid-jump warned against in the master doc only if a single linear
*moment* (an already-summed quantity) is used; here the certificate is stated at the level of the
per-cell *constant* itself, which is exactly the parameter both functionals are algebraic
functions of. -/

/-- **Pure algebraic monotonicity of the per-cell quadratic form in `|C|`.** No estimate: exact
comparison of two closed forms, using only `a ≤ b`, `0 < a`, and `|C| ≤ B`. -/
theorem scaleCellQuadraticForm_le_of_abs_le
    {a b C B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hCB : |C| ≤ B) :
    scaleCellQuadraticForm a b C ≤ scaleCellQuadraticForm a b B := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hL : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
  have hP : 0 ≤ 1 / a - 1 / b := by
    have h := one_div_le_one_div_of_le ha hab
    linarith
  have hCB' := abs_le.mp hCB
  have hBC : 0 ≤ B - C := by linarith [hCB'.2]
  have hBC' : 0 ≤ B + C := by linarith [hCB'.1]
  have hsq : C ^ 2 ≤ B ^ 2 := by nlinarith [mul_nonneg hBC hBC']
  unfold scaleCellQuadraticForm
  nlinarith [mul_nonneg hL hBC, mul_nonneg hP (sub_nonneg.mpr hsq)]

/-- **B1 sufficiency certificate (finite, arithmetic, signed, zero-free).** If the finite
per-cell prime-mass constants `thetaScaleFourCellConstant (i+1) (j+1)` obey *any* pointwise
family bound `B i j` (no growth hypothesis on `B` imposed here — this is the wiring theorem, not
a proof that such `B` is subexponential), then `thetaScaleFourMellinEnergy U` is bounded by the
explicit finite double sum of `scaleCellQuadraticForm` at that bound. This reduces the entire B3–
B9 obligation to a purely arithmetic question about `thetaScaleFourCellConstant`
(equivalently, about signed sums of `log p_n` over the dyadic sub-ranges `Ico (j+2) (i+2)`),
with no reference to `ρ`, zeros, or `ProjectedAnnularScaleFourAccumulation`. -/
theorem thetaScaleFourMellinEnergy_le_of_cellConstant_bound
    {U : ℝ} (hU : Real.log 12 ≤ U)
    {B : ℕ → ℕ → ℝ}
    (hBbound : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∀ j ∈ Finset.range (canonicalTHorizon U),
          |thetaScaleFourCellConstant (i + 1) (j + 1)| ≤ B i j) :
    thetaScaleFourMellinEnergy U
      ≤ ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellQuadraticForm
              (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) (B i j) := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU]
  refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
  have hab : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := scaleSubBreak_step_nonneg U i j
  have ha : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1
  exact scaleCellQuadraticForm_le_of_abs_le ha hab (hBbound i hi j hj)

/-- **B1, prime-mass form.** Restates the certificate directly in terms of the signed prime-log
sum `∑_{n ∈ Ico (j+2) (i+2)} log p_n`, avoiding even the name `thetaScaleFourCellConstant`, via
`thetaScaleFourCellConstant_eq_neg_sum_log_primes`. This is the literal "finite signed arithmetic
control on primes/cells" demanded by `RH_MASTER_SOLUTION.md` §5, B1: a family of linear bounds on
signed prime-log block sums, with an *exact* (not asymptotic) sufficiency theorem transporting it
to the quadratic energy. -/
theorem thetaScaleFourMellinEnergy_le_of_primeLogBlockSum_bound
    {U : ℝ} (hU : Real.log 12 ≤ U)
    {B : ℕ → ℕ → ℝ}
    (hBbound : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∀ j ∈ Finset.range (canonicalTHorizon U),
          |∑ n ∈ Finset.Ico (j + 2) (i + 2), Real.log (p n)| ≤ B i j) :
    thetaScaleFourMellinEnergy U
      ≤ ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellQuadraticForm
              (scaleSubBreak U i j) (scaleSubBreak U i (j + 1)) (B i j) := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU]
  refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
  have ha : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1
  rcases lt_or_eq_of_le (scaleSubBreak_step_nonneg U i j) with hlt | heq
  · have hji : j ≤ i := scaleSubBreak_nontrivial_inner_index_le_outer_index hlt
    have hix : j + 1 + 1 = j + 2 := by omega
    have hiy : i + 1 + 1 = i + 2 := by omega
    have hCeq : thetaScaleFourCellConstant (i + 1) (j + 1)
        = -∑ n ∈ Finset.Ico (j + 2) (i + 2), Real.log (p n) := by
      rw [thetaScaleFourCellConstant_eq_neg_sum_log_primes (by omega : 1 ≤ j + 1)
        (by omega : j + 1 ≤ i + 1), hix, hiy]
    have hCB : |thetaScaleFourCellConstant (i + 1) (j + 1)| ≤ B i j := by
      rw [hCeq, abs_neg]
      exact hBbound i hi j hj
    exact scaleCellQuadraticForm_le_of_abs_le ha hlt.le hCB
  · rw [heq, scaleCellQuadraticForm_degenerate, scaleCellQuadraticForm_degenerate]

/-! ## §14 — H2.1: exact horizon arithmetic for `canonicalTHorizon` under `U ↦ U + log k`

`RH_MASTER_SOLUTION.md` §5 B9 / operational campaign H2.1. Pure integer-ceiling arithmetic
(no prime-density input, no asymptotic estimate): for `k : ℕ`, `k ≥ 1`, and `n = canonicalTHorizon U
= ⌈exp U⌉₊`, exactly `k*n - (k-1) ≤ canonicalTHorizon (U + log k) ≤ k*n`. Instantiated at `k=2`
and `k=4` this gives the exact (non-asymptotic) two-sided bounds on `M2`, `M4` in terms of `M0`
required before any support/count argument (H2.2–H2.4) can be stated. -/

theorem canonicalTHorizon_nat_mul_upper (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    canonicalTHorizon (U + Real.log k) ≤ k * canonicalTHorizon U := by
  unfold canonicalTHorizon
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  rw [Real.exp_add, Real.exp_log hk0]
  have hle : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
  have hkx : Real.exp U * (k:ℝ) ≤ ((k * ⌈Real.exp U⌉₊ : ℕ) : ℝ) := by
    push_cast
    nlinarith [hle, hk0]
  exact Nat.ceil_le.mpr hkx

theorem canonicalTHorizon_nat_mul_lower (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    k * canonicalTHorizon U - (k - 1) ≤ canonicalTHorizon (U + Real.log k) := by
  unfold canonicalTHorizon
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  rw [Real.exp_add, Real.exp_log hk0]
  have hx : 0 < Real.exp U := Real.exp_pos U
  have hlt : (⌈Real.exp U⌉₊ : ℝ) < Real.exp U + 1 := Nat.ceil_lt_add_one hx.le
  have hnpos : 1 ≤ ⌈Real.exp U⌉₊ := Nat.one_le_ceil_iff.mpr hx
  by_contra hcon
  push_neg at hcon
  have hcon' : (⌈Real.exp U * (k:ℝ)⌉₊ : ℕ) + 1 ≤ k * ⌈Real.exp U⌉₊ - (k - 1) := by omega
  have hkn : k - 1 ≤ k * ⌈Real.exp U⌉₊ :=
    le_trans (Nat.sub_le k 1) (Nat.le_mul_of_pos_right k (by omega))
  have hcast : ((⌈Real.exp U * (k:ℝ)⌉₊ : ℕ) : ℝ) + 1
      ≤ ((k * ⌈Real.exp U⌉₊ - (k - 1) : ℕ) : ℝ) := by exact_mod_cast hcon'
  have hsub : ((k * ⌈Real.exp U⌉₊ - (k - 1) : ℕ) : ℝ)
      = (k:ℝ) * (⌈Real.exp U⌉₊ : ℝ) - ((k:ℝ) - 1) := by
    have hk1 : 1 ≤ k := hk
    push_cast [Nat.cast_sub hkn, Nat.cast_sub hk1]
    ring
  rw [hsub] at hcast
  have hge : Real.exp U * (k:ℝ) ≤ (⌈Real.exp U * (k:ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  nlinarith [hlt, hge]

/-- Exact two-sided horizon bound for the `U ↦ U + log 2` step. -/
theorem canonicalTHorizon_double_bounds (U : ℝ) :
    2 * canonicalTHorizon U - 1 ≤ canonicalTHorizon (U + Real.log 2) ∧
    canonicalTHorizon (U + Real.log 2) ≤ 2 * canonicalTHorizon U := by
  have h1 := canonicalTHorizon_nat_mul_lower U 2 (by norm_num)
  have h2 := canonicalTHorizon_nat_mul_upper U 2 (by norm_num)
  simp only [Nat.cast_ofNat] at h1
  exact ⟨by simpa using h1, h2⟩

/-- Exact two-sided horizon bound for the `U ↦ U + log 4` step. -/
theorem canonicalTHorizon_quadruple_bounds (U : ℝ) :
    4 * canonicalTHorizon U - 3 ≤ canonicalTHorizon (U + Real.log 4) ∧
    canonicalTHorizon (U + Real.log 4) ≤ 4 * canonicalTHorizon U := by
  have h1 := canonicalTHorizon_nat_mul_lower U 4 (by norm_num)
  have h2 := canonicalTHorizon_nat_mul_upper U 4 (by norm_num)
  simp only [Nat.cast_ofNat] at h1
  exact ⟨by simpa using h1, h2⟩

/-! ## §15 — H1: endpoint collapse of the closed-form pairwise kernel

Campaign H1 (`H1_ENDPOINT_COLLAPSE_SUFFICIENT`). `dynamicPairKernelClosedForm_nonneg` and
`dynamicPairKernel_scale4_support` are already compiled upstream
(`RhGapCriterion/Round26Round27RHClosure.lean`). This section supplies the remaining exact H1.1
upper bound and the H1.2 exhaustive three-way clamp classification, without touching Round 27
material. -/

/-- H1.1 (first half): the closed-form kernel never exceeds the reciprocal of the outer window
breakpoint — the clamp term contributes a nonnegative subtraction regardless of case. -/
theorem dynamicPairKernelClosedForm_le_inv_windowBreak (U : ℝ) (m n : ℕ) :
    dynamicPairKernelClosedForm U m n ≤ 1 / windowBreak U (max m n) := by
  dsimp only [dynamicPairKernelClosedForm]
  have hWpos : 0 < windowBreak U (max m n) :=
    lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U (max m n))
  have hMaxPos : 0 < max (windowBreak U (max m n))
      (min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)) :=
    lt_of_lt_of_le hWpos (le_max_left _ _)
  have hInvNonneg : (0:ℝ) ≤ 1 / max (windowBreak U (max m n))
      (min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)) :=
    le_of_lt (one_div_pos.mpr hMaxPos)
  linarith

/-- H1.1 (second half): uniform bound `K_U(m,n) ≤ e^{-U}` — the master-doc's stated trivial
horizon rate for the isolated kernel, obtained exactly (not asymptotically) from
`windowBreak_ge`. -/
theorem dynamicPairKernelClosedForm_le_exp_neg (U : ℝ) (m n : ℕ) :
    dynamicPairKernelClosedForm U m n ≤ Real.exp (-U) := by
  have h1 := dynamicPairKernelClosedForm_le_inv_windowBreak U m n
  have hWge : Real.exp U ≤ windowBreak U (max m n) := windowBreak_ge U (max m n)
  have hexppos : 0 < Real.exp U := Real.exp_pos U
  have h2 : 1 / windowBreak U (max m n) ≤ 1 / Real.exp U :=
    one_div_le_one_div_of_le hexppos hWge
  have h3 : dynamicPairKernelClosedForm U m n ≤ 1 / Real.exp U := le_trans h1 h2
  rw [Real.exp_neg, ← one_div]
  exact h3

/-- H1.2 region A: the kernel vanishes exactly when the clamp already dominates the outer
window. Equivalent, via `dynamicPairKernel_eq_zero_of_not_scale4_support`, to the degenerate
scale-four support case. -/
theorem dynamicPairKernelClosedForm_eq_zero_of_clamp_le
    (U : ℝ) (m n : ℕ)
    (h : min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
      ≤ windowBreak U (max m n)) :
    dynamicPairKernelClosedForm U m n = 0 := by
  dsimp only [dynamicPairKernelClosedForm]
  rw [max_eq_left h]
  ring

/-- H1.2 region B ("prime endpoint active"): when the prime clamp `4p_{r+1}` is the active
minimum and strictly exceeds the outer window, the kernel is exactly the potential difference
against that prime endpoint. -/
theorem dynamicPairKernelClosedForm_eq_prime_endpoint
    (U : ℝ) (m n : ℕ)
    (h1 : windowBreak U (max m n)
      < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ))
    (h2 : 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U) :
    dynamicPairKernelClosedForm U m n
      = 1 / windowBreak U (max m n)
        - 1 / (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) := by
  dsimp only [dynamicPairKernelClosedForm]
  rw [min_eq_left h2, max_eq_right h1.le]

/-- H1.2 region C ("window endpoint active"): when the window clamp `2e^U` is the active
minimum and strictly exceeds the outer window, the kernel is exactly the potential difference
against that window endpoint. -/
theorem dynamicPairKernelClosedForm_eq_window_endpoint
    (U : ℝ) (m n : ℕ)
    (h1 : windowBreak U (max m n) < 2 * Real.exp U)
    (h2 : 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) :
    dynamicPairKernelClosedForm U m n
      = 1 / windowBreak U (max m n) - 1 / (2 * Real.exp U) := by
  dsimp only [dynamicPairKernelClosedForm]
  rw [min_eq_right h2.le, max_eq_right h1.le]

/-- H1.2 exhaustiveness: every index pair falls into exactly one of the three clamp regions
(vanishing, prime-endpoint-active, window-endpoint-active) — a complete case classification of
the closed-form kernel, with no residual case and no case left as a bare inequality. -/
theorem dynamicPairKernelClosedForm_trichotomy (U : ℝ) (m n : ℕ) :
    (min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
        ≤ windowBreak U (max m n) ∧ dynamicPairKernelClosedForm U m n = 0)
    ∨ (windowBreak U (max m n)
          < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
        ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U
        ∧ dynamicPairKernelClosedForm U m n
            = 1 / windowBreak U (max m n)
              - 1 / (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)))
    ∨ (windowBreak U (max m n) < 2 * Real.exp U
        ∧ 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
        ∧ dynamicPairKernelClosedForm U m n
            = 1 / windowBreak U (max m n) - 1 / (2 * Real.exp U)) := by
  by_cases hclamp : min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
      ≤ windowBreak U (max m n)
  · exact Or.inl ⟨hclamp, dynamicPairKernelClosedForm_eq_zero_of_clamp_le U m n hclamp⟩
  · rw [not_le] at hclamp
    have hW : windowBreak U (max m n)
        < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) :=
      lt_of_lt_of_le hclamp (min_le_left _ _)
    have hW' : windowBreak U (max m n) < 2 * Real.exp U :=
      lt_of_lt_of_le hclamp (min_le_right _ _)
    by_cases h2 : 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U
    · exact Or.inr (Or.inl ⟨hW, h2,
        dynamicPairKernelClosedForm_eq_prime_endpoint U m n hW h2⟩)
    · rw [not_le] at h2
      exact Or.inr (Or.inr ⟨hW', h2,
        dynamicPairKernelClosedForm_eq_window_endpoint U m n hW' h2⟩)

/-- H1.4: exact positivity characterization of the closed-form kernel (both directions; the
forward direction restates the already-compiled `inverse_clamped_difference_pos_lt_clamp`). -/
theorem dynamicPairKernelClosedForm_pos_iff_lt_clamp (U : ℝ) (m n : ℕ) :
    0 < dynamicPairKernelClosedForm U m n
      ↔ windowBreak U (max m n)
          < min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U) := by
  dsimp only [dynamicPairKernelClosedForm]
  set a := windowBreak U (max m n)
  set d := min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
  have ha : 0 < a := lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U (max m n))
  constructor
  · intro hpos
    exact inverse_clamped_difference_pos_lt_clamp ha hpos
  · intro hlt
    rw [max_eq_right hlt.le]
    have h1 : 1 / d < 1 / a := by
      apply one_div_lt_one_div_of_lt ha hlt
    linarith

/-- H1.5: exact endpoint collapse when the outer window has already reached the right window
cap `2e^U`. -/
theorem dynamicPairKernelClosedForm_eq_zero_of_windowBreak_eq_two_exp
    (U : ℝ) (m n : ℕ) (heq : windowBreak U (max m n) = 2 * Real.exp U) :
    dynamicPairKernelClosedForm U m n = 0 := by
  apply dynamicPairKernelClosedForm_eq_zero_of_clamp_le
  rw [heq]
  exact min_le_right _ _

/-- H1.6: exact endpoint collapse at the lower prime index `r = 0`, using `p 1 = 3` (`p_one`)
and `U ≥ log 12`. -/
theorem dynamicPairKernelClosedForm_eq_zero_of_r_zero
    {U : ℝ} (hU : Real.log 12 ≤ U) {m n : ℕ}
    (hr : min (canonicalTHorizon U) (min m n) = 0) :
    dynamicPairKernelClosedForm U m n = 0 := by
  apply dynamicPairKernelClosedForm_eq_zero_of_clamp_le
  rw [hr, p_one]
  have hexp12 : (12:ℝ) ≤ Real.exp U := by
    have := Real.exp_le_exp.mpr hU
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 12)] at this
  have ha : (12:ℝ) ≤ windowBreak U (max m n) :=
    le_trans hexp12 (windowBreak_ge U (max m n))
  calc min (4 * ((3:ℕ):ℝ)) (2 * Real.exp U) ≤ (4 * ((3:ℕ):ℝ)) := min_le_left _ _
    _ = 12 := by norm_num
    _ ≤ windowBreak U (max m n) := ha

/-- Helper: the prime-branch region condition forces `a < min b c`. -/
theorem lt_min_of_prime_region {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) : a < min b c := by
  rwa [min_eq_left h2]

/-- Helper: the right-cap-branch region condition forces `a < min b c`. -/
theorem lt_min_of_rightcap_region {a b c : ℝ} (h1 : a < c) (h2 : c < b) : a < min b c := by
  rwa [min_eq_right h2.le]

/-- §5: the two active branches of the closed-form pairwise sum, retaining the exact signed
innovation product `innovationJ m * innovationJ n` — no absolute value, no grammar-class split
yet. -/
noncomputable def dynamicPairwiseInnovationPrimeBranch (U : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      (if windowBreak U (max m n)
            < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
          ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U
        then innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n
        else 0)

noncomputable def dynamicPairwiseInnovationRightCapBranch (U : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
    ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      (if windowBreak U (max m n) < 2 * Real.exp U
          ∧ 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
        then innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n
        else 0)

/-- The real H1 endpoint-collapse theorem: the zero clamp region disappears by exact rewriting
(not by an inequality), leaving exactly the two active branches. -/
theorem dynamicPairwiseInnovationClosedForm_eq_two_branch (U : ℝ) :
    dynamicPairwiseInnovationClosedForm U
      = dynamicPairwiseInnovationPrimeBranch U + dynamicPairwiseInnovationRightCapBranch U := by
  unfold dynamicPairwiseInnovationClosedForm dynamicPairwiseInnovationPrimeBranch
    dynamicPairwiseInnovationRightCapBranch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases dynamicPairKernelClosedForm_trichotomy U m n with ⟨hZ, hval⟩ | ⟨hP1, hP2, hval⟩
    | ⟨hC1, hC2, hval⟩
  · have hnotP : ¬ (windowBreak U (max m n)
        < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
      ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U) := by
      rintro ⟨h1, h2⟩
      exact absurd (lt_min_of_prime_region h1 h2) (not_lt.mpr hZ)
    have hnotC : ¬ (windowBreak U (max m n) < 2 * Real.exp U
      ∧ 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) := by
      rintro ⟨h1, h2⟩
      exact absurd (lt_min_of_rightcap_region h1 h2) (not_lt.mpr hZ)
    simp [hval, hnotP, hnotC]
  · have hnotC : ¬ (windowBreak U (max m n) < 2 * Real.exp U
      ∧ 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) := by
      rintro ⟨_, h2⟩
      linarith
    simp [hP1, hP2, hnotC, hval]
  · have hnotP : ¬ (windowBreak U (max m n)
        < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
      ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U) := by
      rintro ⟨_, h2⟩
      linarith
    simp [hC1, hC2, hnotP, hval]

/-! ## §16 — H2.2: persistent/entering index partition across horizon shifts

`canonicalTHorizon_monotone` is already compiled in
`RhGapCriterion/Round26B4AdjacentBlockKernelPrototype.lean` and is consumed directly (not
reproved). This section adds the exact set-level consequence needed by B9: under the scale-four
(and scale-two) horizon shift `U ↦ U + log k`, the index set only grows — there are no exiting
indices, only a persistent core and an entering block. -/

theorem canonicalTHorizon_le_shift (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    canonicalTHorizon U ≤ canonicalTHorizon (U + Real.log k) := by
  apply canonicalTHorizon_monotone
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  linarith

theorem canonicalTHorizon_persistent_subset (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Finset.range (canonicalTHorizon U) ⊆ Finset.range (canonicalTHorizon (U + Real.log k)) :=
  Finset.range_subset_range.mpr (canonicalTHorizon_le_shift U k hk)

/-- Exact PERSISTENT ∪ ENTERING decomposition of the shifted horizon's index range. -/
theorem canonicalTHorizon_range_eq_persistent_union_entering (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Finset.range (canonicalTHorizon (U + Real.log k))
      = Finset.range (canonicalTHorizon U)
        ∪ Finset.Ico (canonicalTHorizon U) (canonicalTHorizon (U + Real.log k)) := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (canonicalTHorizon_le_shift U k hk)]

theorem canonicalTHorizon_persistent_entering_disjoint (U : ℝ) (k : ℕ) :
    Disjoint (Finset.range (canonicalTHorizon U))
      (Finset.Ico (canonicalTHorizon U) (canonicalTHorizon (U + Real.log k))) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_range] at hx
  rw [Finset.mem_Ico] at hx'
  omega

/-- H2.2 exiting-indices audit: under the (monotone) horizon shift, EXITING_INDICES is provably
empty — an entire class of complication the campaign worried about is ruled out exactly, not
assumed. -/
theorem canonicalTHorizon_no_exiting_indices (U : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Finset.range (canonicalTHorizon U) \ Finset.range (canonicalTHorizon (U + Real.log k)) = ∅ :=
  Finset.sdiff_eq_empty_iff_subset.mpr (canonicalTHorizon_persistent_subset U k hk)

/-! ## §17 — H2.3/H2.4: surviving-support horizon-to-U translation, honestly audited

Determines exactly what the currently compiled prime-arithmetic facts (`p_ge_add_two`,
`p_succ_le_two_mul`/Bertrand via `windowBreak_prime_le_of_lt_two`) can and cannot deliver for
the scale-four support count. No estimate here invents a prime-density fact: the only inputs
are the already-compiled lower bound `p_ge_add_two` and the already-compiled
`windowBreak_prime_le_of_lt_two`. -/

/-- H2.3 (positive half): on any surviving pair of either H1 branch, both outer prime
coordinates are honestly bounded by `2e^U` — reusing `windowBreak_prime_le_of_lt_two`
(already compiled upstream), not reproving it. This is the exact, unconditional
horizon-to-`U` translation available for the surviving support. -/
theorem p_succ_lt_two_exp_of_surviving
    {U : ℝ} {m n : ℕ} (hW : windowBreak U (max m n) < 2 * Real.exp U) :
    (p (m + 1) : ℝ) < 2 * Real.exp U ∧ (p (n + 1) : ℝ) < 2 * Real.exp U := by
  have hq : (p (max m n + 1) : ℝ) ≤ windowBreak U (max m n) :=
    windowBreak_prime_le_of_lt_two hW
  have hqlt : (p (max m n + 1) : ℝ) < 2 * Real.exp U := lt_of_le_of_lt hq hW
  have hm : (p (m + 1) : ℝ) ≤ (p (max m n + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : m + 1 ≤ max m n + 1)
  have hn : (p (n + 1) : ℝ) ≤ (p (max m n + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ max m n + 1)
  exact ⟨lt_of_le_of_lt hm hqlt, lt_of_le_of_lt hn hqlt⟩

/-- H2.3 (trivial-cardinality half): the only unconditional bound available from
`p_ge_add_two` (`n + 2 ≤ p n`, a *lower* bound on prime growth) turns a multiplicative
window `p(n+1) < B` into a crude *linear-in-`B`* cardinality bound on the candidate index
set — no cancellation, no density gain. Recorded as the honest trivial rate, not a
fabricated one. -/
theorem card_range_prime_succ_lt_le (M : ℕ) (B : ℝ) :
    ((Finset.range M).filter (fun n => (p (n + 1) : ℝ) < B)).card ≤ ⌈B⌉₊ := by
  have hsub : (Finset.range M).filter (fun n => (p (n + 1) : ℝ) < B)
      ⊆ Finset.range ⌈B⌉₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_range]
    have hlb : (n : ℝ) + 3 ≤ (p (n + 1) : ℝ) := by exact_mod_cast p_ge_add_two (n + 1)
    have hnB : (n : ℝ) < B := by linarith [hn.2]
    have hceil : (n : ℝ) < (⌈B⌉₊ : ℝ) := lt_of_lt_of_le hnB (Nat.le_ceil B)
    exact_mod_cast hceil
  calc ((Finset.range M).filter (fun n => (p (n + 1) : ℝ) < B)).card
      ≤ (Finset.range ⌈B⌉₊).card := Finset.card_le_card hsub
    _ = ⌈B⌉₊ := Finset.card_range _

/-- H2.4: composing the two half-results, the scale-four-supported column count for a
fixed outer index `m` on the surviving prime branch is at most `⌈8e^U⌉₊` — i.e. exactly
the *trivial* rate `O(e^U)` and nothing sharper, since no upper bound on `p(n)` growth
beyond one-step doubling (`p_succ_le_two_mul`, Bertrand) is compiled in this repository.
`H2_SUPPORT_COUNT` and `H2_SCALE_GROWTH_CONTROL` therefore stand at
`PARTIALLY_PROVED_WITH_EXACT_RESIDUAL`: the exact obstruction is that a genuine gain would
require an unconditional two-sided (Chebyshev-type) prime-density estimate with its
exponent explicitly computed in `U`, which is not fabricated here. -/
theorem H2_trivial_rate_no_gain (U : ℝ) (M2 : ℕ) (m : ℕ) :
    ((Finset.range M2).filter
        (fun n => windowBreak U (max m n)
            < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
          ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U)).card
      ≤ ⌈8 * Real.exp U⌉₊ := by
  have hsub : ((Finset.range M2).filter
      (fun n => windowBreak U (max m n)
          < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
        ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U))
      ⊆ (Finset.range M2).filter (fun n => (p (n + 1) : ℝ) < 8 * Real.exp U) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨hn1, hn2⟩ := hn.2
    have hW : windowBreak U (max m n) < 2 * Real.exp U := lt_of_lt_of_le hn1 hn2
    have := (p_succ_lt_two_exp_of_surviving hW).2
    linarith
  calc ((Finset.range M2).filter
      (fun n => windowBreak U (max m n)
          < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
        ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U)).card
      ≤ ((Finset.range M2).filter (fun n => (p (n + 1) : ℝ) < 8 * Real.exp U)).card :=
        Finset.card_le_card hsub
    _ ≤ ⌈8 * Real.exp U⌉₊ := card_range_prime_succ_lt_le M2 (8 * Real.exp U)

/-! ## §18 — H3.1: the quadruple-scale shift moves the clamp range disjointly

Campaign H3 (`H3_INTERSCALE_PERSISTENT_CORE_CANCELLATION`), first structural fact. The naive
strategy "compare `dynamicPairKernelClosedForm` at `U` and at `U + log 4` for the same fixed
index pair" is not meaningful pointwise: `windowBreak`'s clamp target moves to a completely
disjoint (and strictly larger) range under the full scale-four shift, for every fixed index.
Any real interscale telescoping must therefore go through the persistent-index-*set* argument
(H2.2, §16), not a per-index kernel difference. This rules out one entire naive mechanism
exactly, rather than leaving it as an unexamined possibility. -/

theorem windowBreak_strictly_below_windowBreak_quadruple_shift (U : ℝ) (i : ℕ) :
    windowBreak U i < windowBreak (U + Real.log 4) i := by
  have h1 : windowBreak U i ≤ 2 * Real.exp U := windowBreak_le_two U i
  have h2 : 4 * Real.exp U ≤ windowBreak (U + Real.log 4) i := by
    have hge := windowBreak_ge (U + Real.log 4) i
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)] at hge
    linarith
  have h3 : (2:ℝ) * Real.exp U < 4 * Real.exp U := by nlinarith [Real.exp_pos U]
  linarith

/-! ## §19 — P0: explicit `Rgap` bridge (external-prompt `RH_MASTER_SOLUTION.md` §2, §11)

An external mission brief names the cumulative gap-residual object `Rgap(m) = Σ_{n<m} (g_n -
log p_n)` and asks for an explicit named theorem `zero_reconstructed_Rgap_eq_Rgap`
transporting it through `M(Z)=M`. That object already exists in this repository under the
name `R` (`RhGap.R`, `Basic.lean`), and its zero-reconstructed mirror already exists as the
partial sum of `zeroReconstructedSignedContribution` (`ZeroReconstructedMetaPattern.lean`),
proved termwise equal to `aT` by `zero_reconstructed_signed_contribution_eq_aT`. This section
makes that bridge an explicit, separately named theorem, without reproving or restating the
zero-reconstruction machinery, and without any of the further composition (H3/H4/H5, local
synthetic property, local-to-global stability, B4 closure) that the same brief requests —
those remain open exactly as recorded in `RH_MASTER_SOLUTION.md` §15. -/

/-- **Zero-reconstructed `Rgap`.** The finite partial sum over the zero-reconstructed
signed contributions, mirroring `R`'s definition termwise. -/
noncomputable def zeroReconstructedRgap (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, zeroReconstructedSignedContribution n

/-- **`zero_reconstructed_Rgap_eq_Rgap`.** The zero-reconstructed cumulative gap-residual
object is exactly `R`, termwise, via `zero_reconstructed_signed_contribution_eq_aT` composed
with `R`'s definition (`Basic.lean`, `R m = ∑ n ∈ range m, ((g n : ℝ) - Real.log (p n))`,
definitionally `∑ n ∈ range m, aT n`). -/
theorem zero_reconstructed_Rgap_eq_Rgap (m : ℕ) :
    zeroReconstructedRgap m = R m := by
  unfold zeroReconstructedRgap R
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [zero_reconstructed_signed_contribution_eq_aT]
  rfl

/-! ## §20 — H3.7-style bridge: `innovationJ` as an exact `Rgap` (`R`) increment

`innovationJ n := aT n - (phiOf (n+1) - phiOf n)` (`Round26B4InnovationEnergy.lean`) and
`R (n+1) - R n = aT n` (`R_succ_sub_R_eq_aT`, `Round26B4AdjacentBlockKernelPrototype.lean`)
compose directly: every `innovationJ` term appearing inside `dynamicPairwiseInnovationPrimeBranch`
/ `dynamicPairwiseInnovationRightCapBranch` is exactly an `R`-increment minus the grammatical
coboundary increment, not an independent quantity. No new decomposition is introduced. -/

theorem innovationJ_eq_Rgap_sub_coboundary (n : ℕ) :
    innovationJ n = (R (n + 1) - R n) - (phiOf (n + 1) - phiOf n) := by
  unfold innovationJ
  rw [← R_succ_sub_R_eq_aT]

/-! ## §21 — H3.2–H3.6: exact PERSISTENT/ENTERING four-block Chasles decomposition

`RH_MASTER_SOLUTION.md` §8 (H3) requires comparing the scale-four pairwise sum at `U + log 4`
against the persistent core reindexed from `U`, not a same-index pointwise comparison
(already ruled out by `windowBreak_strictly_below_windowBreak_quadruple_shift`, §18). This
section builds the exact four-block signed Chasles identity

```
PairForm(U+log4) = PP + PE + EP + EE
```

on the PRIME branch, where `PP` is the block restricted to the persistent index set on both
coordinates (`TransportedPersistentCore`), `PE`/`EP` are the mixed persistent/entering
cross-terms, and `EE` is the pure entering block — reusing
`canonicalTHorizon_range_eq_persistent_union_entering` and
`canonicalTHorizon_persistent_entering_disjoint` (§16) exactly, with no approximation, no
absolute value, and no dropped cross-term. -/

/-- Generic two-level Finset-union splitting of a double sum into four blocks. Pure
combinatorics, no arithmetic content; reused for both the prime and right-cap branches. -/
theorem sum_union_sum_union_eq_four_blocks
    {A B : Finset ℕ} (hAB : Disjoint A B) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ A ∪ B, ∑ n ∈ A ∪ B, f m n)
      = (∑ m ∈ A, ∑ n ∈ A, f m n) + (∑ m ∈ A, ∑ n ∈ B, f m n)
        + (∑ m ∈ B, ∑ n ∈ A, f m n) + (∑ m ∈ B, ∑ n ∈ B, f m n) := by
  have hinner : ∀ m, (∑ n ∈ A ∪ B, f m n) = (∑ n ∈ A, f m n) + (∑ n ∈ B, f m n) := fun m =>
    Finset.sum_union hAB
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_union hAB, Finset.sum_union hAB]
  ring

/-- The persistent index set at base scale `U + log 2` (the outer/inner range already used
by `dynamicPairwiseInnovationPrimeBranch U`). -/
noncomputable def scaleFourPersistentIndexSet (U : ℝ) : Finset ℕ :=
  Finset.range (canonicalTHorizon (U + Real.log 2))

/-- The entering index set introduced by the scale-four shift `U ↦ U + log 4`, on top of the
base scale `U + log 2`. -/
noncomputable def scaleFourEnteringIndexSet (U : ℝ) : Finset ℕ :=
  Finset.Ico (canonicalTHorizon (U + Real.log 2))
    (canonicalTHorizon (U + Real.log 2 + Real.log 4))

theorem scaleFourPersistentEnteringIndexSet_disjoint (U : ℝ) :
    Disjoint (scaleFourPersistentIndexSet U) (scaleFourEnteringIndexSet U) :=
  canonicalTHorizon_persistent_entering_disjoint (U + Real.log 2) 4

theorem scaleFourPersistentUnionEnteringIndexSet_eq (U : ℝ) :
    scaleFourPersistentIndexSet U ∪ scaleFourEnteringIndexSet U
      = Finset.range (canonicalTHorizon (U + Real.log 2 + Real.log 4)) :=
  (canonicalTHorizon_range_eq_persistent_union_entering (U + Real.log 2) 4 (by norm_num)).symm

/-- The PRIME-branch pairwise integrand at scale `U`, as a bare function of `(m, n)` — the
exact body of `dynamicPairwiseInnovationPrimeBranch`, extracted so the generic four-block
splitting lemma applies to it directly. -/
noncomputable def dynamicPairwiseInnovationPrimeIntegrand (U : ℝ) (m n : ℕ) : ℝ :=
  if windowBreak U (max m n) < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
      ∧ 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ) ≤ 2 * Real.exp U
    then innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n
    else 0

theorem dynamicPairwiseInnovationPrimeBranch_eq_sum_integrand (U : ℝ) :
    dynamicPairwiseInnovationPrimeBranch U
      = ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            dynamicPairwiseInnovationPrimeIntegrand U m n := by
  unfold dynamicPairwiseInnovationPrimeBranch dynamicPairwiseInnovationPrimeIntegrand
  rfl

/-- **The persistent-core block (`TransportedPersistentCore`), at the shifted scale
`U + log 4`, restricted to both coordinates in the base persistent index set.** -/
noncomputable def scaleFourTransportedPersistentCore (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourPersistentIndexSet U, ∑ n ∈ scaleFourPersistentIndexSet U,
    dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m n

/-- **Mixed persistent × entering cross-term (`MixedEnteringTerms`, first half).** -/
noncomputable def scaleFourMixedPersistentEnteringBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourPersistentIndexSet U, ∑ n ∈ scaleFourEnteringIndexSet U,
    dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m n

/-- **Mixed entering × persistent cross-term (`MixedEnteringTerms`, second half).** -/
noncomputable def scaleFourMixedEnteringPersistentBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourEnteringIndexSet U, ∑ n ∈ scaleFourPersistentIndexSet U,
    dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m n

/-- **Pure entering × entering block (`EnteringEnteringTerm`).** -/
noncomputable def scaleFourEnteringEnteringBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourEnteringIndexSet U, ∑ n ∈ scaleFourEnteringIndexSet U,
    dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m n

/-- **H3.2–H3.6, exact PRIME-branch index-range four-block decomposition.** Correction of the
earlier docstring: this is a *prefix-range* decomposition of the integrand evaluated at
`U + log 4`, split by whether each numeric index lies in the base persistent range or in the
newly-entering `Ico` block. It is genuinely new (not a restatement of `H3.1`, which only ruled
out same-index kernel comparison), and every cross-term is retained with no absolute value.
It does **not** yet prove `TransportedPersistentCore(U) = PairForm(U)` (no physical
cell/fibre transport between scales), nor any `Rgap` block identity — those remain open.
`H3_PREFIX_RANGE_DECOMPOSITION_PROVED = true`; `H3_PHYSICAL_INTERSCALE_TRANSPORT_PROVED =
false`; `H3_RGAP_INTERSCALE_IDENTITY_PROVED = false`. -/
theorem dynamicPairwiseInnovationPrimeBranch_shift_eq_four_blocks (U : ℝ) :
    dynamicPairwiseInnovationPrimeBranch (U + Real.log 4)
      = scaleFourTransportedPersistentCore U
        + scaleFourMixedPersistentEnteringBlock U
        + scaleFourMixedEnteringPersistentBlock U
        + scaleFourEnteringEnteringBlock U := by
  have heq := dynamicPairwiseInnovationPrimeBranch_eq_sum_integrand (U + Real.log 4)
  have hcomm : U + Real.log 4 + Real.log 2 = U + Real.log 2 + Real.log 4 := by ring
  rw [hcomm] at heq
  rw [heq, ← scaleFourPersistentUnionEnteringIndexSet_eq U,
    sum_union_sum_union_eq_four_blocks (scaleFourPersistentEnteringIndexSet_disjoint U)]
  rfl

/-! ## §22 — H4.1: exact diagonal / off-diagonal split of the persistent core

`RH_MASTER_SOLUTION.md` §8 (H4.1) requires separating diagonal, off-diagonal and endpoint
contributions before any absorption or coercivity attempt. This is the exact (not
approximate) diagonal/off-diagonal split of `scaleFourTransportedPersistentCore`, the block
isolated by §21. No term is dropped and no absolute value is taken. -/

/-- Generic exact diagonal/off-diagonal split of a square double sum over a finite index
set. Pure combinatorics (`Finset.insert_erase` + `Finset.sum_insert`), reusable for any of
the four §21 blocks. -/
theorem sum_diag_add_sum_offdiag (A : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ A, ∑ n ∈ A, f m n)
      = (∑ m ∈ A, f m m) + (∑ m ∈ A, ∑ n ∈ A.erase m, f m n) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  calc ∑ n ∈ A, f m n
      = ∑ n ∈ insert m (A.erase m), f m n := by rw [Finset.insert_erase hm]
    _ = f m m + ∑ n ∈ A.erase m, f m n := Finset.sum_insert (by simp)

/-- **H4.1, PRIME-branch persistent-core diagonal/off-diagonal split.** The diagonal
contribution isolates the exact-square terms `innovationJ m ^ 2 * dynamicPairKernelClosedForm
_ m m` (the natural coercivity candidate); the off-diagonal sum retains every signed cross
term `innovationJ m * innovationJ n`, `m ≠ n`, with no term collapsed and no bound applied
yet. This is the exact object H4.2–H4.5 must act on; it is not itself a coercivity or
absorption result. -/
theorem scaleFourTransportedPersistentCore_diag_offdiag_split (U : ℝ) :
    scaleFourTransportedPersistentCore U
      = (∑ m ∈ scaleFourPersistentIndexSet U,
          dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m m)
        + (∑ m ∈ scaleFourPersistentIndexSet U,
            ∑ n ∈ (scaleFourPersistentIndexSet U).erase m,
              dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4) m n) := by
  unfold scaleFourTransportedPersistentCore
  exact sum_diag_add_sum_offdiag (scaleFourPersistentIndexSet U)
    (dynamicPairwiseInnovationPrimeIntegrand (U + Real.log 4))

/-! ## §23 — RIGHT_CAP mirror and eight-block recomposition of the full H1 closed form

`dynamicPairwiseInnovationClosedForm_eq_two_branch` (H1) already proves the closed form is
exactly `PRIME + RIGHT_CAP`. §21 only decomposed `PRIME`; H3 cannot be built on `PRIME` alone.
This section mirrors §21's construction on `RIGHT_CAP` (identical index ranges, different
membership condition) and recomposes both into the full eight-block decomposition of
`dynamicPairwiseInnovationClosedForm (U + log 4)`. -/

/-- The RIGHT_CAP-branch pairwise integrand at scale `U`, mirroring
`dynamicPairwiseInnovationPrimeIntegrand` — the exact body of
`dynamicPairwiseInnovationRightCapBranch`. -/
noncomputable def dynamicPairwiseInnovationRightCapIntegrand (U : ℝ) (m n : ℕ) : ℝ :=
  if windowBreak U (max m n) < 2 * Real.exp U
      ∧ 2 * Real.exp U < 4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)
    then innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n
    else 0

theorem dynamicPairwiseInnovationRightCapBranch_eq_sum_integrand (U : ℝ) :
    dynamicPairwiseInnovationRightCapBranch U
      = ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ n ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
            dynamicPairwiseInnovationRightCapIntegrand U m n := by
  unfold dynamicPairwiseInnovationRightCapBranch dynamicPairwiseInnovationRightCapIntegrand
  rfl

noncomputable def scaleFourRightCapTransportedPersistentCore (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourPersistentIndexSet U, ∑ n ∈ scaleFourPersistentIndexSet U,
    dynamicPairwiseInnovationRightCapIntegrand (U + Real.log 4) m n

noncomputable def scaleFourRightCapMixedPersistentEnteringBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourPersistentIndexSet U, ∑ n ∈ scaleFourEnteringIndexSet U,
    dynamicPairwiseInnovationRightCapIntegrand (U + Real.log 4) m n

noncomputable def scaleFourRightCapMixedEnteringPersistentBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourEnteringIndexSet U, ∑ n ∈ scaleFourPersistentIndexSet U,
    dynamicPairwiseInnovationRightCapIntegrand (U + Real.log 4) m n

noncomputable def scaleFourRightCapEnteringEnteringBlock (U : ℝ) : ℝ :=
  ∑ m ∈ scaleFourEnteringIndexSet U, ∑ n ∈ scaleFourEnteringIndexSet U,
    dynamicPairwiseInnovationRightCapIntegrand (U + Real.log 4) m n

/-- **RIGHT_CAP-branch four-block decomposition**, exact mirror of
`dynamicPairwiseInnovationPrimeBranch_shift_eq_four_blocks`. Same caveat applies: prefix-range
decomposition only, not yet a physical interscale transport. -/
theorem dynamicPairwiseInnovationRightCapBranch_shift_eq_four_blocks (U : ℝ) :
    dynamicPairwiseInnovationRightCapBranch (U + Real.log 4)
      = scaleFourRightCapTransportedPersistentCore U
        + scaleFourRightCapMixedPersistentEnteringBlock U
        + scaleFourRightCapMixedEnteringPersistentBlock U
        + scaleFourRightCapEnteringEnteringBlock U := by
  have heq := dynamicPairwiseInnovationRightCapBranch_eq_sum_integrand (U + Real.log 4)
  have hcomm : U + Real.log 4 + Real.log 2 = U + Real.log 2 + Real.log 4 := by ring
  rw [hcomm] at heq
  rw [heq, ← scaleFourPersistentUnionEnteringIndexSet_eq U,
    sum_union_sum_union_eq_four_blocks (scaleFourPersistentEnteringIndexSet_disjoint U)]
  rfl

/-- **Eight-block recomposition of the full H1 closed form under the scale-four shift.**
Composes H1 (`dynamicPairwiseInnovationClosedForm_eq_two_branch`) with both branches' §21/§23
four-block decompositions. No term from either branch is dropped or approximated. -/
theorem dynamicPairwiseInnovationClosedForm_shift_eq_eight_blocks (U : ℝ) :
    dynamicPairwiseInnovationClosedForm (U + Real.log 4)
      = scaleFourTransportedPersistentCore U
        + scaleFourMixedPersistentEnteringBlock U
        + scaleFourMixedEnteringPersistentBlock U
        + scaleFourEnteringEnteringBlock U
        + scaleFourRightCapTransportedPersistentCore U
        + scaleFourRightCapMixedPersistentEnteringBlock U
        + scaleFourRightCapMixedEnteringPersistentBlock U
        + scaleFourRightCapEnteringEnteringBlock U := by
  rw [dynamicPairwiseInnovationClosedForm_eq_two_branch,
    dynamicPairwiseInnovationPrimeBranch_shift_eq_four_blocks,
    dynamicPairwiseInnovationRightCapBranch_shift_eq_four_blocks]
  ring

/-! ## §24 — H4.3: `innovationJ` block sums as exact `Rgap` (`R`) telescopes

`innovationJ_eq_Rgap_sub_coboundary` (§20) is a pointwise identity. This section extends it to
every contiguous block, the form actually needed to rewrite the local squares of §22/§23:
`innovationJ n = g (n+1) - g n` where `g n := R n - phiOf n`, so any contiguous sum telescopes
exactly to an `R`-block difference minus a `phiOf`-boundary difference. -/

theorem sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, innovationJ n = (R b - R a) - (phiOf b - phiOf a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, innovationJ_eq_Rgap_sub_coboundary]
    ring

/-! ## §25 — H4.2 attempt: rank-one weighted square factorization

A genuinely new attempt at coercivity, not the diagonal/off-diagonal split alone. The generic
combinatorial identity is real and reusable infrastructure: if a kernel factors as `w * χ m *
χ n` (a single rank-one weight), the induced quadratic form in `x` is exactly `w` times a
perfect square. This is proved unconditionally below, with **no** claim yet that
`dynamicPairKernelClosedForm` itself has this form — that connection is examined immediately
after, and is the exact point where this attempt currently stops. -/

/-- Pure combinatorics: a rank-one-weighted pairwise sum is exactly `w` times a perfect
square. No positivity or kernel-specific content. -/
theorem weighted_rank_one_pair_sum_eq_square (A : Finset ℕ) (x χ : ℕ → ℝ) (w : ℝ) :
    ∑ m ∈ A, ∑ n ∈ A, x m * x n * (w * χ m * χ n) = w * (∑ m ∈ A, χ m * x m) ^ 2 := by
  have hkey : (∑ m ∈ A, χ m * x m) * (∑ n ∈ A, χ n * x n)
      = ∑ m ∈ A, ∑ n ∈ A, (χ m * x m) * (χ n * x n) := Finset.sum_mul_sum A A _ _
  have hsq : (∑ m ∈ A, χ m * x m) ^ 2
      = (∑ m ∈ A, χ m * x m) * (∑ n ∈ A, χ n * x n) := by rw [sq]
  rw [hsq, hkey, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

/-! ### Honest obstruction record

`dynamicPairKernelClosedForm U m n` unfolds to
`1 / windowBreak U (max m n) - 1 / max (windowBreak U (max m n)) (min (4*(p (r+1):ℝ))
(2*exp U))` with `r = min (canonicalTHorizon U) (min m n)` (`Round26Round27RHClosure.lean`).
This depends on `m, n` **only** through `max m n` and `min m n`, jointly, inside a `max`/`min`
of two different real quantities — not as a sum or product of a function of `m` alone times a
function of `n` alone. The classical rank-one/PSD device that *does* apply to a pure
`min(m,n)`-type kernel (Brownian-motion covariance: `min(m,n) = ∑_k 1[k<m]*1[k<n]`, manifestly
rank-one per `k`) does not transfer here because the kernel is not a function of `min m n`
alone — it also depends on `max m n` through `windowBreak U (max m n)` in a way that is not
separable from the `min`-dependent term by any elementary algebraic manipulation attempted so
far. Three concrete attempts and why each stalls:

`ATTEMPT_1` — treat `windowBreak U (max m n)` as roughly constant and factor the `min`-term
alone: fails because `windowBreak` is *not* constant on the surviving support (H1's own clamp
trichotomy proves the kernel takes three structurally different closed forms depending on
where `4*(p(r+1))` sits relative to `windowBreak U q` and `2*exp U`), so "roughly constant"
is not an identity, only a heuristic — no exact theorem results.

`ATTEMPT_2` — split by the H1 trichotomy (`dynamicPairKernelClosedForm_trichotomy`) and look
for a rank-one form on each of the three branches separately: the PRIME/RIGHT_CAP branches
already isolate two of the three regions (§5), and on the RIGHT_CAP branch the closed form
reduces to `dynamicPairKernelClosedForm_eq_window_endpoint`-type expressions that are genuinely
functions of `max m n` alone on that branch, not `min m n` — a different (dual) rank-one
candidate, not yet formalized as a theorem, since the required per-branch algebraic identity
(`1/windowBreak U (max m n) - 1/(2*exp U) = ∑_k 1[k < max m n] * (increment of `1/windowBreak`
at `k`)`) has not been derived here from `windowBreak`'s already-compiled step structure.

`ATTEMPT_3` — apply `weighted_rank_one_pair_sum_eq_square` directly with `χ := fun k => 1` and
`w := dynamicPairKernelClosedForm U m n`: rejected on inspection, since `w` in the lemma must
be a single scalar independent of `m, n`, whereas the target `w` is itself the two-variable
kernel — this instantiation is vacuous (it just restates the original sum, proving nothing).

`WHY_EXISTING_THEOREMS_DO_NOT_CLOSE_IT` = no compiled theorem in this repository expresses
`windowBreak U (·)` as a sum of nonnegative increments over a *finite* fixed index set
independent of `U` (its shape is real-exponential in `U`, not a step function of `m` or `n`
alone), which is the missing ingredient `ATTEMPT_2`'s dual-rank-one route would need. This is
recorded as `FIRST_GENUINELY_UNPROVED_LEMMA`, not asserted false — a real `windowBreak`
step-decomposition theorem may exist and close this, but is not compiled here. -/

/-! ## §26 — correction of §25: `max`/`min` is an intersection-of-fibres structure

§25's diagnosis is corrected: `dynamicPairKernelClosedForm` need not be a *single* rank-one
kernel `w * χ m * χ n` for a Gram/local-square representation to exist — it only needs to be a
**sum or integral** of rank-one terms, and the `max`/`min` coupling is exactly the classical
signature of an intersection-of-level-sets kernel (as in the `min(s,t)` covariance kernel).
This section proves the underlying algebraic fact making that precise: the pair's active
window `(windowBreak U (max m n), min (4·p(min m n)), 2·exp U))` is *exactly* the intersection
of the two single-index windows for `m` and `n` individually. `weighted_rank_one_pair_sum_eq_
square` (§25) is not withdrawn; it becomes usable once the kernel is written as a sum over
these individual-index fibres rather than applied vacuously to the raw two-variable kernel
(§25's `ATTEMPT_3` failure). -/

theorem windowBreak_monotone (U : ℝ) : Monotone (windowBreak U) :=
  monotone_nat_of_le_succ (windowBreak_step_nonneg U)

/-- **`windowBreak U (·)` turns `max` into `max`.** -/
theorem windowBreak_max_eq (U : ℝ) (m n : ℕ) :
    windowBreak U (max m n) = max (windowBreak U m) (windowBreak U n) :=
  (windowBreak_monotone U).map_max

theorem primeClampEndpoint_min_eq (U : ℝ) (m n : ℕ) :
    primeClampEndpoint U (min m n) = min (primeClampEndpoint U m) (primeClampEndpoint U n) := by
  unfold primeClampEndpoint
  have hM : min (canonicalTHorizon U) (min m n)
      = min (min (canonicalTHorizon U) m) (min (canonicalTHorizon U) n) := by omega
  rw [hM]
  rcases le_total (min (canonicalTHorizon U) m) (min (canonicalTHorizon U) n) with h | h
  · have hp : p (min (canonicalTHorizon U) m + 1) ≤ p (min (canonicalTHorizon U) n + 1) :=
      p_strictMono.monotone (by omega)
    have hpR : (4 * (p (min (canonicalTHorizon U) m + 1) : ℝ))
        ≤ 4 * (p (min (canonicalTHorizon U) n + 1) : ℝ) := by
      have hcast : (p (min (canonicalTHorizon U) m + 1) : ℝ)
          ≤ (p (min (canonicalTHorizon U) n + 1) : ℝ) := by exact_mod_cast hp
      linarith
    rw [min_eq_left h, min_eq_left hpR]
  · have hp : p (min (canonicalTHorizon U) n + 1) ≤ p (min (canonicalTHorizon U) m + 1) :=
      p_strictMono.monotone (by omega)
    have hpR : (4 * (p (min (canonicalTHorizon U) n + 1) : ℝ))
        ≤ 4 * (p (min (canonicalTHorizon U) m + 1) : ℝ) := by
      have hcast : (p (min (canonicalTHorizon U) n + 1) : ℝ)
          ≤ (p (min (canonicalTHorizon U) m + 1) : ℝ) := by exact_mod_cast hp
      linarith
    rw [min_eq_right h, min_eq_right hpR]

/-- Generic real-`min` self-distributivity, needed to push the constant `2*exp U` clamp
through `primeClampEndpoint_min_eq`. -/
theorem min_min_min_eq_real (a b c : ℝ) : min a (min b c) = min (min a b) (min a c) := by
  simp only [min_def]
  split_ifs <;> linarith

/-- **The pair's right clamp endpoint is the min of the two individual right endpoints.** -/
theorem dynamicRightEndpoint_pair_eq (U : ℝ) (m n : ℕ) :
    min (primeClampEndpoint U (min m n)) (2 * Real.exp U)
      = min (dynamicFibreRight U m) (dynamicFibreRight U n) := by
  unfold dynamicFibreRight
  rw [primeClampEndpoint_min_eq,
    min_comm (min (primeClampEndpoint U m) (primeClampEndpoint U n)) (2 * Real.exp U),
    min_min_min_eq_real (2 * Real.exp U) (primeClampEndpoint U m) (primeClampEndpoint U n),
    min_comm (2 * Real.exp U) (primeClampEndpoint U m),
    min_comm (2 * Real.exp U) (primeClampEndpoint U n)]

/-- Whether the real point `t` lies strictly inside index `m`'s individual active fibre.
`abbrev` (not `def`): keeps this reducible so `Decidable` instance search for the `if` in
`dynamicFibreIndicator` sees straight through to the two `Decidable`, real `<` comparisons. -/
abbrev dynamicFibreActive (U : ℝ) (m : ℕ) (t : ℝ) : Prop :=
  dynamicFibreLeft U m < t ∧ t < dynamicFibreRight U m

/-- **H4.2 core identity: the pair's active window is exactly the intersection of the two
individual fibres.** This is the precise sense in which `dynamicPairKernelClosedForm` is an
intersection-of-fibres (Gram-type) kernel, not a single rank-one kernel. -/
theorem pair_active_iff_both_fibres_active (U t : ℝ) (m n : ℕ) :
    (windowBreak U (max m n) < t
        ∧ t < min (primeClampEndpoint U (min m n)) (2 * Real.exp U))
      ↔ dynamicFibreActive U m t ∧ dynamicFibreActive U n t := by
  unfold dynamicFibreActive dynamicFibreLeft
  rw [windowBreak_max_eq, dynamicRightEndpoint_pair_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨max_lt h1a h2a, lt_min h1b h2b⟩

/-- Real-valued indicator of `dynamicFibreActive`. -/
noncomputable def dynamicFibreIndicator (U : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  if dynamicFibreActive U m t then 1 else 0

/-- **The pair-active indicator factors exactly as a product of individual fibre
indicators.** Direct corollary of `pair_active_iff_both_fibres_active`: this is the discrete
statement that makes the `max`/`min` kernel a genuine intersection (Gram) structure. -/
theorem pairActiveIndicator_eq_mul_fibreIndicators (U t : ℝ) (m n : ℕ) :
    (if windowBreak U (max m n) < t
        ∧ t < min (primeClampEndpoint U (min m n)) (2 * Real.exp U)
      then (1 : ℝ) else 0)
      = dynamicFibreIndicator U m t * dynamicFibreIndicator U n t := by
  unfold dynamicFibreIndicator
  by_cases h : windowBreak U (max m n) < t
      ∧ t < min (primeClampEndpoint U (min m n)) (2 * Real.exp U)
  · have h' := (pair_active_iff_both_fibres_active U t m n).mp h
    rw [if_pos h, if_pos h'.1, if_pos h'.2]
    ring
  · rw [if_neg h]
    have h' : ¬ (dynamicFibreActive U m t ∧ dynamicFibreActive U n t) := fun hc =>
      h ((pair_active_iff_both_fibres_active U t m n).mpr hc)
    rw [not_and_or] at h'
    rcases h' with h' | h'
    · rw [if_neg h']; ring
    · by_cases hm : dynamicFibreActive U m t
      · rw [if_pos hm, if_neg h']; ring
      · rw [if_neg hm]; ring

/-- Bare `1/t²` interval-integrability on a positive interval, the `K = 1` instance of
`intervalIntegrable_const_div_sq`. -/
theorem intervalIntegrable_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (1:ℝ) / t ^ 2) MeasureTheory.volume a b := by
  simpa using intervalIntegrable_const_div_sq ha hab (1 : ℝ)

/-- **Kernel-as-integral: `dynamicPairKernelClosedForm` is exactly the integral, over the
canonical scale-four window `[e^U, 2e^U]`, of the product of the two individual fibre
indicators against the Mellin weight `1/t²`.** This is the integral-kernel form of the
Gram/intersection-of-fibres structure already established pointwise by
`pairActiveIndicator_eq_mul_fibreIndicators`: the closed-form arithmetic kernel is literally the
mass of the intersection of the two active fibres, measured by `dt/t²`. -/
theorem dynamicPairKernelClosedForm_eq_integral (U : ℝ) (m n : ℕ) :
    dynamicPairKernelClosedForm U m n
      = ∫ t in Real.exp U..(2 * Real.exp U),
          dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2) := by
  set L : ℝ := windowBreak U (max m n) with hLdef
  set R : ℝ := min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
    with hRdef
  set g : ℝ → ℝ := fun t => if L < t ∧ t < R then (1:ℝ) / t ^ 2 else 0 with hgdef
  have hEqFun : (fun t : ℝ =>
      dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) = g := by
    funext t
    have h := pairActiveIndicator_eq_mul_fibreIndicators U t m n
    unfold primeClampEndpoint at h
    by_cases hcond : L < t ∧ t < R
    · rw [hgdef]; simp only [if_pos hcond]
      rw [← h, if_pos hcond]; ring
    · rw [hgdef]; simp only [if_neg hcond]
      rw [← h, if_neg hcond]; ring
  rw [hEqFun]
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U (max m n))
  have hLge : Real.exp U ≤ L := windowBreak_ge U (max m n)
  have hRle : R ≤ 2 * Real.exp U := min_le_right _ _
  by_cases hcase : R ≤ L
  · -- Region A: the active window is empty, kernel and integral both vanish.
    have hker : dynamicPairKernelClosedForm U m n = 0 :=
      dynamicPairKernelClosedForm_eq_zero_of_clamp_le U m n hcase
    rw [hker]
    have hzero : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc (Real.exp U) (2 * Real.exp U)) := by
      intro t _
      rw [hgdef]
      apply if_neg
      rintro ⟨h1, h2⟩
      linarith
    rw [intervalIntegral.integral_congr hzero]
    simp
  · -- Region B/C combined: the active window is `(L, R]`, kernel = potential difference.
    push_neg at hcase
    have hker : dynamicPairKernelClosedForm U m n = 1 / L - 1 / R := by
      dsimp only [dynamicPairKernelClosedForm]
      rw [hLdef, hRdef, max_eq_right hcase.le]
    rw [hker]
    have hRpos : 0 < R := lt_trans hLpos hcase
    have hzeroL : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc (Real.exp U) L) := by
      intro t ht
      have htL : t ≤ L := (Set.uIcc_of_le hLge).symm ▸ ht |>.2
      rw [hgdef]
      apply if_neg
      rintro ⟨h1, _⟩
      linarith
    have hzeroR : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc R (2 * Real.exp U)) := by
      intro t ht
      have htR : R ≤ t := (Set.uIcc_of_le hRle).symm ▸ ht |>.1
      rw [hgdef]
      apply if_neg
      rintro ⟨_, h2⟩
      linarith
    have hEqMid : Set.EqOn (fun t : ℝ => (1:ℝ) / t ^ 2) g (Set.uIoo L R) := by
      intro t ht
      rw [Set.uIoo_of_le hcase.le] at ht
      rw [hgdef]
      exact (if_pos ⟨ht.1, ht.2⟩).symm
    have hIntL : IntervalIntegrable g MeasureTheory.volume (Real.exp U) L :=
      (intervalIntegrable_congr (hzeroL.mono Set.uIoc_subset_uIcc)).mpr intervalIntegrable_const
    have hIntMid : IntervalIntegrable g MeasureTheory.volume L R :=
      (intervalIntegrable_congr_uIoo hEqMid).mp (intervalIntegrable_inv_sq hLpos hcase.le)
    have hIntR : IntervalIntegrable g MeasureTheory.volume R (2 * Real.exp U) :=
      (intervalIntegrable_congr (hzeroR.mono Set.uIoc_subset_uIcc)).mpr intervalIntegrable_const
    have hSplit1 : (∫ t in Real.exp U..L, g t) + ∫ t in L..(2 * Real.exp U), g t
        = ∫ t in Real.exp U..(2 * Real.exp U), g t :=
      intervalIntegral.integral_add_adjacent_intervals hIntL (hIntMid.trans hIntR)
    have hSplit2 : (∫ t in L..R, g t) + ∫ t in R..(2 * Real.exp U), g t
        = ∫ t in L..(2 * Real.exp U), g t :=
      intervalIntegral.integral_add_adjacent_intervals hIntMid hIntR
    have hZeroL : ∫ t in Real.exp U..L, g t = 0 := by
      rw [intervalIntegral.integral_congr hzeroL]; simp
    have hZeroR : ∫ t in R..(2 * Real.exp U), g t = 0 := by
      rw [intervalIntegral.integral_congr hzeroR]; simp
    have hMid : ∫ t in L..R, g t = 1 / L - 1 / R := by
      rw [← intervalIntegral.integral_congr_uIoo hEqMid]
      simpa using integral_inv_sq_eq hLpos hcase.le
    rw [← hSplit1, ← hSplit2, hZeroL, hZeroR, hMid]
    ring

/-! ## G4 — the active fibre is a contiguous block of indices

`dynamicFibreLeft` and `dynamicFibreRight` are both monotone nondecreasing in the index, so for
a fixed `t` the active condition `dynamicFibreLeft U m < t < dynamicFibreRight U m` cuts out
exactly a `Finset.Ico`, not an arbitrary subset. `activeLowerIndex`/`activeUpperIndex` are the
two thresholds, defined via `Nat.sInf` (no decidability instance needed, unlike `Nat.find`). -/

theorem primeClampEndpoint_monotone (U : ℝ) : Monotone (primeClampEndpoint U) := by
  intro a b hab
  unfold primeClampEndpoint
  have h1 : min (canonicalTHorizon U) a ≤ min (canonicalTHorizon U) b :=
    min_le_min (le_refl _) hab
  have h2 : p (min (canonicalTHorizon U) a + 1) ≤ p (min (canonicalTHorizon U) b + 1) :=
    p_strictMono.monotone (by omega)
  have h2' : (p (min (canonicalTHorizon U) a + 1) : ℝ) ≤ (p (min (canonicalTHorizon U) b + 1) : ℝ) := by
    exact_mod_cast h2
  linarith

theorem dynamicFibreLeft_monotone (U : ℝ) : Monotone (dynamicFibreLeft U) := by
  unfold dynamicFibreLeft
  exact windowBreak_monotone U

theorem dynamicFibreRight_monotone (U : ℝ) : Monotone (dynamicFibreRight U) := by
  unfold dynamicFibreRight
  exact (primeClampEndpoint_monotone U).min monotone_const

/-- The first index at which the left endpoint has reached (or passed) `t`; `Nat.sInf` of the
empty set is `0` by Mathlib convention, which is the correct degenerate value exactly when no
individual fibre is still open at `t` (see the `t < 2 * Real.exp U` domain restriction below). -/
noncomputable def activeUpperIndex (U t : ℝ) : ℕ :=
  sInf {m : ℕ | ¬ (dynamicFibreLeft U m < t)}

/-- The first index at which the right endpoint has strictly passed `t`. -/
noncomputable def activeLowerIndex (U t : ℝ) : ℕ :=
  sInf {m : ℕ | t < dynamicFibreRight U m}

/-- Both defining sets are nonempty on the canonical window `t < 2 * exp U`: the M.49 horizon
`canonicalTHorizon (U + log 2)` already saturates the left endpoint at `2 * exp U`
(`windowBreak_horizon_eq`), and `canonicalTHorizon U` already saturates the right endpoint's
prime clamp past `2 * exp U` (via `canonicalTHorizon_dominates`). -/
theorem activeIndexSets_nonempty (U t : ℝ) (ht : t < 2 * Real.exp U) :
    {m : ℕ | ¬ (dynamicFibreLeft U m < t)}.Nonempty
      ∧ {m : ℕ | t < dynamicFibreRight U m}.Nonempty := by
  constructor
  · refine ⟨canonicalTHorizon (U + Real.log 2), ?_⟩
    show ¬ dynamicFibreLeft U (canonicalTHorizon (U + Real.log 2)) < t
    unfold dynamicFibreLeft
    rw [windowBreak_horizon_eq]
    linarith
  · refine ⟨canonicalTHorizon U, ?_⟩
    show t < dynamicFibreRight U (canonicalTHorizon U)
    unfold dynamicFibreRight primeClampEndpoint
    have hdom := canonicalTHorizon_dominates U
    have hmin : min (canonicalTHorizon U) (canonicalTHorizon U) = canonicalTHorizon U := min_self _
    rw [hmin]
    have h4dom : 2 * Real.exp U ≤ 4 * (p (canonicalTHorizon U + 1) : ℝ) := by linarith
    rw [min_eq_right h4dom]
    linarith

/-- **G4 headline result: the active fibre is exactly a contiguous `Finset.Ico`.** -/
theorem dynamicFibreActive_iff_mem_Ico (U t : ℝ) (ht : t < 2 * Real.exp U) (m : ℕ) :
    dynamicFibreActive U m t
      ↔ m ∈ Finset.Ico (activeLowerIndex U t) (activeUpperIndex U t) := by
  obtain ⟨hSLne, hSRne⟩ := activeIndexSets_nonempty U t ht
  rw [Finset.mem_Ico]
  unfold dynamicFibreActive
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨Nat.sInf_le hR, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hmemL : activeUpperIndex U t ∈ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} :=
      Nat.sInf_mem hSLne
    have hmono : dynamicFibreLeft U (activeUpperIndex U t) ≤ dynamicFibreLeft U m :=
      dynamicFibreLeft_monotone U hcon
    exact hmemL (lt_of_le_of_lt hmono hL)
  · rintro ⟨hlo, hhi⟩
    have hnL : m ∉ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := Nat.notMem_of_lt_sInf hhi
    have hL : dynamicFibreLeft U m < t := not_not.mp hnL
    have hmemR : activeLowerIndex U t ∈ {m : ℕ | t < dynamicFibreRight U m} :=
      Nat.sInf_mem hSRne
    have hmono : dynamicFibreRight U (activeLowerIndex U t) ≤ dynamicFibreRight U m :=
      dynamicFibreRight_monotone U hlo
    exact ⟨hL, lt_of_lt_of_le hmemR hmono⟩

/-- **G4 finiteness bound**: the active upper index never exceeds the M.49 horizon
`canonicalTHorizon (U + log 2)`, so the active block is always contained in the finite range
already used to index the pairwise sum. -/
theorem activeUpperIndex_le_horizon (U t : ℝ) (ht : t < 2 * Real.exp U) :
    activeUpperIndex U t ≤ canonicalTHorizon (U + Real.log 2) := by
  apply Nat.sInf_le
  show ¬ dynamicFibreLeft U (canonicalTHorizon (U + Real.log 2)) < t
  unfold dynamicFibreLeft
  rw [windowBreak_horizon_eq]
  linarith

/-- Companion finiteness bound for the lower threshold: it never exceeds `canonicalTHorizon U`
(hence never exceeds the M.49 horizon either, via `canonicalTHorizon_le_shift`). Same witness
as the second half of `activeIndexSets_nonempty`. -/
theorem activeLowerIndex_le_horizon (U t : ℝ) (ht : t < 2 * Real.exp U) :
    activeLowerIndex U t ≤ canonicalTHorizon U := by
  apply Nat.sInf_le
  show t < dynamicFibreRight U (canonicalTHorizon U)
  unfold dynamicFibreRight primeClampEndpoint
  have hdom := canonicalTHorizon_dominates U
  have hmin : min (canonicalTHorizon U) (canonicalTHorizon U) = canonicalTHorizon U := min_self _
  rw [hmin]
  have h4dom : 2 * Real.exp U ≤ 4 * (p (canonicalTHorizon U + 1) : ℝ) := by linarith
  rw [min_eq_right h4dom]
  linarith

/-! ## G9 — the active-block endpoints are monotone step functions of `t`

Prerequisite for testing the finite block-weight representation demanded by master-doc §6.2:
if `activeLowerIndex U ·` and `activeUpperIndex U ·` are monotone in `t`, the pair
`(activeLowerIndex U t, activeUpperIndex U t)` only changes at finitely many breakpoints as `t`
ranges over `[e^U, 2e^U]`, which is what makes a genuine finite-multiplicity weight
decomposition possible (as opposed to an arbitrary measurable partition). Restricted to
`t < 2 * Real.exp U`: the single point `t = 2 * Real.exp U` is a genuine, isolated boundary
irregularity (`dynamicFibreRight U (canonicalTHorizon U) = 2 * Real.exp U` exactly, so the
defining witness set becomes empty exactly there) — a measure-zero fact, not swept under the
rug, consistent with every other boundary-point argument in this file. -/

theorem activeUpperIndex_monotoneOn (U : ℝ) {t1 t2 : ℝ}
    (ht12 : t1 ≤ t2) (ht2 : t2 < 2 * Real.exp U) :
    activeUpperIndex U t1 ≤ activeUpperIndex U t2 := by
  have ht1 : t1 < 2 * Real.exp U := lt_of_le_of_lt ht12 ht2
  have hne2 := (activeIndexSets_nonempty U t2 ht2).1
  apply Nat.sInf_le
  show ¬ dynamicFibreLeft U (sInf {m : ℕ | ¬ (dynamicFibreLeft U m < t2)}) < t1
  have hmem : sInf {m : ℕ | ¬ (dynamicFibreLeft U m < t2)}
      ∈ {m : ℕ | ¬ (dynamicFibreLeft U m < t2)} := Nat.sInf_mem hne2
  intro hcon
  exact hmem (lt_of_lt_of_le hcon ht12)

theorem activeLowerIndex_monotoneOn (U : ℝ) {t1 t2 : ℝ}
    (ht12 : t1 ≤ t2) (ht2 : t2 < 2 * Real.exp U) :
    activeLowerIndex U t1 ≤ activeLowerIndex U t2 := by
  have hne2 := (activeIndexSets_nonempty U t2 ht2).2
  apply Nat.sInf_le
  show t1 < dynamicFibreRight U (sInf {m : ℕ | t2 < dynamicFibreRight U m})
  have hmem : sInf {m : ℕ | t2 < dynamicFibreRight U m}
      ∈ {m : ℕ | t2 < dynamicFibreRight U m} := Nat.sInf_mem hne2
  exact lt_of_le_of_lt ht12 hmem

/-- **G9 breakpoint characterization (upper endpoint).** `activeUpperIndex` jumps from `i` to
`i + 1` exactly at `t = dynamicFibreLeft U i`: the index takes the value `i + 1` exactly on the
half-open interval `(dynamicFibreLeft U i, dynamicFibreLeft U (i+1)]`. This is the exact fact
that makes a finite block-weight decomposition meaningful (as opposed to an arbitrary
measurable partition): each index value corresponds to one genuine, explicitly-bounded
subinterval, not an abstract measurable set. -/
theorem activeUpperIndex_eq_succ_iff (U t : ℝ) (ht : t < 2 * Real.exp U) (i : ℕ) :
    activeUpperIndex U t = i + 1
      ↔ dynamicFibreLeft U i < t ∧ t ≤ dynamicFibreLeft U (i + 1) := by
  have hne := (activeIndexSets_nonempty U t ht).1
  constructor
  · intro heq
    unfold activeUpperIndex at heq
    have hmem : (i + 1) ∈ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := by
      rw [← heq]; exact Nat.sInf_mem hne
    have hi_lt : i < sInf {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := by omega
    have hnmem : i ∉ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := Nat.notMem_of_lt_sInf hi_lt
    exact ⟨not_not.mp hnmem, not_lt.mp hmem⟩
  · rintro ⟨hlt, hle⟩
    have hmemS : (i + 1) ∈ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := not_lt.mpr hle
    have hub : activeUpperIndex U t ≤ i + 1 := Nat.sInf_le hmemS
    have hnotmem : ∀ j ≤ i, j ∉ {m : ℕ | ¬ (dynamicFibreLeft U m < t)} := by
      intro j hj hcon
      have hLj : dynamicFibreLeft U j ≤ dynamicFibreLeft U i := dynamicFibreLeft_monotone U hj
      exact hcon (lt_of_le_of_lt hLj hlt)
    have hlb : i + 1 ≤ activeUpperIndex U t := by
      by_contra hcon
      push_neg at hcon
      exact hnotmem (activeUpperIndex U t) (by omega) (Nat.sInf_mem hne)
    omega

/-- **G9 breakpoint characterization (lower endpoint), symmetric to
`activeUpperIndex_eq_succ_iff`.** `activeLowerIndex` jumps from `i` to `i + 1` exactly at
`t = dynamicFibreRight U i`: the index takes the value `i + 1` exactly on the half-open
interval `[dynamicFibreRight U i, dynamicFibreRight U (i+1))`. -/
theorem activeLowerIndex_eq_succ_iff (U t : ℝ) (ht : t < 2 * Real.exp U) (i : ℕ) :
    activeLowerIndex U t = i + 1
      ↔ dynamicFibreRight U i ≤ t ∧ t < dynamicFibreRight U (i + 1) := by
  have hne := (activeIndexSets_nonempty U t ht).2
  constructor
  · intro heq
    unfold activeLowerIndex at heq
    have hmem : (i + 1) ∈ {m : ℕ | t < dynamicFibreRight U m} := by
      rw [← heq]; exact Nat.sInf_mem hne
    have hi_lt : i < sInf {m : ℕ | t < dynamicFibreRight U m} := by omega
    have hnmem : i ∉ {m : ℕ | t < dynamicFibreRight U m} := Nat.notMem_of_lt_sInf hi_lt
    exact ⟨not_lt.mp hnmem, hmem⟩
  · rintro ⟨hle, hlt⟩
    have hmemS : (i + 1) ∈ {m : ℕ | t < dynamicFibreRight U m} := hlt
    have hub : activeLowerIndex U t ≤ i + 1 := Nat.sInf_le hmemS
    have hnotmem : ∀ j ≤ i, j ∉ {m : ℕ | t < dynamicFibreRight U m} := by
      intro j hj hcon
      have hRj : dynamicFibreRight U j ≤ dynamicFibreRight U i := dynamicFibreRight_monotone U hj
      exact absurd (lt_of_lt_of_le hcon hRj) (not_lt.mpr hle)
    have hlb : i + 1 ≤ activeLowerIndex U t := by
      by_contra hcon
      push_neg at hcon
      exact hnotmem (activeLowerIndex U t) (by omega) (Nat.sInf_mem hne)
    omega

/-! ## G5 — the pairwise Gram square is exactly the integral of the squared fibre sum

`dynamicPairwiseInnovationClosedForm` (imported unmodified from `Round26Round27RHClosure.lean`,
not redefined here) is the finite double sum `Σ_m Σ_n x_m x_n K_U(m,n)`. Composing
`dynamicPairKernelClosedForm_eq_integral` with `Finset.sum_mul_sum` turns it into the integral
of a single perfect square, which is the exact statement demanded by §3.1 of the master
document: no rank-one or positivity conjecture is needed, only a finite sum/integral swap. -/

/-- Base integrability brick for G5: the pointwise integrand of the kernel-as-integral identity
is `IntervalIntegrable` on the canonical window, for every fixed pair of indices. Extracted from
the case-split already used to prove `dynamicPairKernelClosedForm_eq_integral`. -/
theorem dynamicPairKernelIntegrand_intervalIntegrable (U : ℝ) (m n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ => dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2))
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := by
  set L : ℝ := windowBreak U (max m n) with hLdef
  set R : ℝ := min (4 * (p (min (canonicalTHorizon U) (min m n) + 1) : ℝ)) (2 * Real.exp U)
    with hRdef
  set g : ℝ → ℝ := fun t => if L < t ∧ t < R then (1:ℝ) / t ^ 2 else 0 with hgdef
  have hEqFun : (fun t : ℝ =>
      dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) = g := by
    funext t
    have h := pairActiveIndicator_eq_mul_fibreIndicators U t m n
    unfold primeClampEndpoint at h
    by_cases hcond : L < t ∧ t < R
    · rw [hgdef]; simp only [if_pos hcond]
      rw [← h, if_pos hcond]; ring
    · rw [hgdef]; simp only [if_neg hcond]
      rw [← h, if_neg hcond]; ring
  rw [hEqFun]
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos U) (windowBreak_ge U (max m n))
  have hLge : Real.exp U ≤ L := windowBreak_ge U (max m n)
  have hRle : R ≤ 2 * Real.exp U := min_le_right _ _
  by_cases hcase : R ≤ L
  · have hzero : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc (Real.exp U) (2 * Real.exp U)) := by
      intro t _
      rw [hgdef]
      apply if_neg
      rintro ⟨h1, h2⟩
      linarith
    exact (intervalIntegrable_congr (hzero.mono Set.uIoc_subset_uIcc)).mpr intervalIntegrable_const
  · push_neg at hcase
    have hRpos : 0 < R := lt_trans hLpos hcase
    have hzeroL : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc (Real.exp U) L) := by
      intro t ht
      have htL : t ≤ L := (Set.uIcc_of_le hLge).symm ▸ ht |>.2
      rw [hgdef]
      apply if_neg
      rintro ⟨h1, _⟩
      linarith
    have hzeroR : Set.EqOn g (fun _ => (0:ℝ)) (Set.uIcc R (2 * Real.exp U)) := by
      intro t ht
      have htR : R ≤ t := (Set.uIcc_of_le hRle).symm ▸ ht |>.1
      rw [hgdef]
      apply if_neg
      rintro ⟨_, h2⟩
      linarith
    have hEqMid : Set.EqOn (fun t : ℝ => (1:ℝ) / t ^ 2) g (Set.uIoo L R) := by
      intro t ht
      rw [Set.uIoo_of_le hcase.le] at ht
      rw [hgdef]
      exact (if_pos ⟨ht.1, ht.2⟩).symm
    have hIntL : IntervalIntegrable g MeasureTheory.volume (Real.exp U) L :=
      (intervalIntegrable_congr (hzeroL.mono Set.uIoc_subset_uIcc)).mpr intervalIntegrable_const
    have hIntMid : IntervalIntegrable g MeasureTheory.volume L R :=
      (intervalIntegrable_congr_uIoo hEqMid).mp (intervalIntegrable_inv_sq hLpos hcase.le)
    have hIntR : IntervalIntegrable g MeasureTheory.volume R (2 * Real.exp U) :=
      (intervalIntegrable_congr (hzeroR.mono Set.uIoc_subset_uIcc)).mpr intervalIntegrable_const
    exact hIntL.trans (hIntMid.trans hIntR)

/-- **G5 headline result: the pairwise Gram double sum is exactly the integral of a perfect
square.** No rank-one or positivity hypothesis on the kernel is used; only the finite
sum/integral interchange (`intervalIntegral.integral_finsetSum`) composed with
`dynamicPairKernelClosedForm_eq_integral` and `Finset.sum_mul_sum`. -/
theorem dynamicPairwiseInnovationClosedForm_eq_integral_fibre_sum_sq (U : ℝ) :
    dynamicPairwiseInnovationClosedForm U
      = ∫ t in Real.exp U..(2 * Real.exp U),
          (∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
              innovationJ m * dynamicFibreIndicator U m t) ^ 2 * (1 / t ^ 2) := by
  set N : ℕ := canonicalTHorizon (U + Real.log 2) with hNdef
  have hpoint : ∀ m n : ℕ,
      innovationJ m * innovationJ n * dynamicPairKernelClosedForm U m n
        = ∫ t in Real.exp U..(2 * Real.exp U),
            innovationJ m * innovationJ n
              * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) := by
    intro m n
    rw [dynamicPairKernelClosedForm_eq_integral U m n, intervalIntegral.integral_const_mul]
  have step1 : dynamicPairwiseInnovationClosedForm U
      = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ∫ t in Real.exp U..(2 * Real.exp U),
            innovationJ m * innovationJ n
              * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) := by
    unfold dynamicPairwiseInnovationClosedForm
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => hpoint m n))
  have step2 : ∀ m ∈ Finset.range N,
      (∑ n ∈ Finset.range N,
          ∫ t in Real.exp U..(2 * Real.exp U),
            innovationJ m * innovationJ n
              * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)))
        = ∫ t in Real.exp U..(2 * Real.exp U), ∑ n ∈ Finset.range N,
            innovationJ m * innovationJ n
              * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) := by
    intro m _
    rw [intervalIntegral.integral_finsetSum]
    intro n _
    exact (dynamicPairKernelIntegrand_intervalIntegrable U m n).const_mul _
  have step3 : (∑ m ∈ Finset.range N, ∫ t in Real.exp U..(2 * Real.exp U), ∑ n ∈ Finset.range N,
        innovationJ m * innovationJ n
          * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)))
      = ∫ t in Real.exp U..(2 * Real.exp U), ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          innovationJ m * innovationJ n
            * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)) := by
    rw [intervalIntegral.integral_finsetSum]
    intro m _
    have heq : (fun t : ℝ => ∑ n ∈ Finset.range N,
          innovationJ m * innovationJ n
            * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)))
        = ∑ n ∈ Finset.range N, (fun t : ℝ =>
            innovationJ m * innovationJ n
              * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2))) := by
      funext t
      rw [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum _
      (fun n _ => (dynamicPairKernelIntegrand_intervalIntegrable U m n).const_mul _)
  have hexpand : ∀ t : ℝ,
      (∑ m ∈ Finset.range N, innovationJ m * dynamicFibreIndicator U m t) ^ 2
        = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (innovationJ m * dynamicFibreIndicator U m t)
              * (innovationJ n * dynamicFibreIndicator U n t) := by
    intro t
    rw [sq]
    exact Finset.sum_mul_sum (Finset.range N) (Finset.range N)
      (fun m => innovationJ m * dynamicFibreIndicator U m t)
      (fun n => innovationJ n * dynamicFibreIndicator U n t)
  have hAlg : ∀ t : ℝ, (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        innovationJ m * innovationJ n
          * (dynamicFibreIndicator U m t * dynamicFibreIndicator U n t * (1 / t ^ 2)))
      = (∑ m ∈ Finset.range N, innovationJ m * dynamicFibreIndicator U m t) ^ 2 * (1 / t ^ 2) := by
    intro t
    rw [hexpand t, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [step1]
  rw [Finset.sum_congr rfl step2]
  rw [step3]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  exact hAlg t

/-! ## G6 — the active fibre sum telescopes to a difference of `Rgap`

Direct corollary of `sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary` (already compiled) once
G4's contiguous-block characterization is available. Genuinely open point, flagged explicitly
rather than forced: the hypothesis `activeLowerIndex U t ≤ activeUpperIndex U t` (the active
window is nonempty) is NOT proved unconditionally here. Individual fibres can be empty
(`dynamicFibreLeft U m ≥ dynamicFibreRight U m` for a given `m`), and while the scale-four
lookahead in `primeClampEndpoint` (`4 * p(...)` vs `windowBreak`'s bare `p(...)`) makes total
coverage of `(exp U, 2 exp U)` plausible, it is not yet established as a theorem; asserting it
without proof would be exactly the "forced" conclusion the mission forbids. -/

/-- **Unconditional core of G6**: the active-fibre sum equals the innovation sum over
`Finset.Ico (activeLowerIndex U t) (activeUpperIndex U t)`, with NO hypothesis on the ordering
of the two endpoints. This is the part of the argument that never needed the open
window-nonemptiness fact — only `dynamicFibreActive_iff_mem_Ico` and the horizon bound. -/
theorem active_fibre_innovation_sum_eq_sum_Ico
    (U t : ℝ) (ht : t < 2 * Real.exp U) :
    ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        innovationJ m * dynamicFibreIndicator U m t
      = ∑ m ∈ Finset.Ico (activeLowerIndex U t) (activeUpperIndex U t), innovationJ m := by
  set a : ℕ := activeLowerIndex U t with hadef
  set b : ℕ := activeUpperIndex U t with hbdef
  set N : ℕ := canonicalTHorizon (U + Real.log 2) with hNdef
  have hind : ∀ m : ℕ, innovationJ m * dynamicFibreIndicator U m t
      = if m ∈ Finset.Ico a b then innovationJ m else 0 := by
    intro m
    unfold dynamicFibreIndicator
    by_cases h : dynamicFibreActive U m t
    · rw [if_pos h]
      have hmem := (dynamicFibreActive_iff_mem_Ico U t ht m).mp h
      rw [if_pos hmem]; ring
    · rw [if_neg h]
      have hnmem : m ∉ Finset.Ico a b := fun hc =>
        h ((dynamicFibreActive_iff_mem_Ico U t ht m).mpr hc)
      rw [if_neg hnmem]; ring
  have hsub : Finset.Ico a b ⊆ Finset.range N := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    exact lt_of_lt_of_le hm.2 (activeUpperIndex_le_horizon U t ht)
  calc ∑ m ∈ Finset.range N, innovationJ m * dynamicFibreIndicator U m t
      = ∑ m ∈ Finset.range N, if m ∈ Finset.Ico a b then innovationJ m else 0 :=
        Finset.sum_congr rfl (fun m _ => hind m)
    _ = ∑ m ∈ (Finset.range N).filter (· ∈ Finset.Ico a b), innovationJ m :=
        (Finset.sum_filter _ _).symm
    _ = ∑ m ∈ Finset.Ico a b, innovationJ m := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- **G6, totalized ("cas vide/inversé" resolved, not sidestepped)**: no hypothesis on the
ordering of `activeLowerIndex`/`activeUpperIndex` is needed. When the active window is
nonempty (`a ≤ b`) the sum is the exact `Rgap`-minus-boundary block; when it is empty or
inverted (`b < a`, e.g. because no individual fibre happens to cover `t`) the sum is exactly
`0`, matching `Finset.Ico` being empty — not asserted, derived from `Finset.Ico_eq_empty_of_le`.
This closes the open point from the previous checkpoint without assuming the unproved global
fibre-coverage fact. -/
theorem active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary
    (U t : ℝ) (ht : t < 2 * Real.exp U) :
    ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        innovationJ m * dynamicFibreIndicator U m t
      = if activeLowerIndex U t ≤ activeUpperIndex U t
        then (R (activeUpperIndex U t) - R (activeLowerIndex U t))
          - (phiOf (activeUpperIndex U t) - phiOf (activeLowerIndex U t))
        else 0 := by
  rw [active_fibre_innovation_sum_eq_sum_Ico U t ht]
  by_cases hab : activeLowerIndex U t ≤ activeUpperIndex U t
  · rw [if_pos hab]
    exact sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary hab
  · rw [if_neg hab]
    have hba : activeUpperIndex U t ≤ activeLowerIndex U t := le_of_lt (not_le.mp hab)
    rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]

/-- G6 in its original conditional form, now derived as a corollary of the unconditional
`active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary` rather than proved from scratch. -/
theorem active_fibre_innovation_sum_eq_Rgap_sub_phi_boundary
    (U t : ℝ) (ht : t < 2 * Real.exp U)
    (hne : activeLowerIndex U t ≤ activeUpperIndex U t) :
    ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        innovationJ m * dynamicFibreIndicator U m t
      = (R (activeUpperIndex U t) - R (activeLowerIndex U t))
        - (phiOf (activeUpperIndex U t) - phiOf (activeLowerIndex U t)) := by
  rw [active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary U t ht, if_pos hne]

/-! ## G7 — exact elimination of the grammatical coboundary from the CELL constant

`scaleCellCenteredConstant j m` (imported unmodified from `Round26Round27RHClosure.lean`) is
`(Σ_{n∈Ico j m} innovationJ n) + scaleCellExplicitCorrection j m`, and
`scaleCellExplicitCorrection j m` carries a `+(phiOf m - phiOf j)` leading term by construction.
Composing `sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary` (which produces the matching
`-(phiOf m - phiOf j)`) makes the two cancel EXACTLY, termwise, not approximately: this is
master-doc §4.3/G7, not a new mechanism, only the composition it names. -/

/-- Telescoping sum for `log p`, proved by the same `Nat.le_induction` pattern already used for
`sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary`. -/
theorem sum_Ico_log_p_succ_sub_eq_log_p_sub {j m : ℕ} (hjm : j ≤ m) :
    ∑ n ∈ Finset.Ico j m, (Real.log (p (n + 1)) - Real.log (p n))
      = Real.log (p m) - Real.log (p j) := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    rw [Finset.sum_Ico_succ_top hjm, ih]
    ring

/-- **G7 headline result: the grammatical coboundary `phiOf` is eliminated exactly, not
bounded, from the complete CELL constant.** The right-hand side contains no `phiOf`, no sum
over grammar classes, and no estimate — only `Rgap`, an exact `log p` telescoping, and the
exact prime-position difference already present in `scaleCellExplicitCorrection`. -/
theorem grammar_coboundary_cancels_exactly_in_scaleCellCenteredConstant
    {j m : ℕ} (hjm : j ≤ m) :
    scaleCellCenteredConstant j m
      = (R m - R j) - (Real.log (p m) - Real.log (p j)) - ((p m : ℝ) - (p j : ℝ)) := by
  unfold scaleCellCenteredConstant scaleCellExplicitCorrection
  rw [sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary hjm,
    sum_Ico_log_p_succ_sub_eq_log_p_sub hjm]
  ring

/-! ## G8 — canonical energy of the `Rgap` blocks

Master-doc §3.3 defines `RGAP_FIBRE_BLOCK`/`GRAMMAR_FIBRE_BOUNDARY` as the bare
`R(activeUpperIndex) - R(activeLowerIndex)` and `phiOf(activeUpperIndex) -
phiOf(activeLowerIndex)`, unconditionally. That literal definition is NOT used here: on the
degenerate window (`activeUpperIndex < activeLowerIndex`, the open point from the G6
checkpoint) the bare `R`-difference can be arbitrarily large while the true active-fibre sum is
exactly `0`, which would break the identity §3.3 claims. The `if`-guarded definitions below are
the corrected, provably exact versions — same spirit as the earlier documented "H4.2
correction". With this fix the identity is EXACT (not merely a two-sided bound), which is
strictly stronger than the §4.2 target and is what actually gets composed forward. -/

/-- Corrected `RGAP_FIBRE_BLOCK`: zero exactly where the active window is empty/inverted,
matching `active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary`. -/
noncomputable def RGAP_FIBRE_BLOCK (U t : ℝ) : ℝ :=
  if activeLowerIndex U t ≤ activeUpperIndex U t
    then R (activeUpperIndex U t) - R (activeLowerIndex U t) else 0

/-- Corrected `GRAMMAR_FIBRE_BOUNDARY`: zero exactly where the active window is empty/inverted. -/
noncomputable def GRAMMAR_FIBRE_BOUNDARY (U t : ℝ) : ℝ :=
  if activeLowerIndex U t ≤ activeUpperIndex U t
    then phiOf (activeUpperIndex U t) - phiOf (activeLowerIndex U t) else 0

/-- **G8 core identity (stronger than master-doc §3.3's target): the active-fibre innovation
sum is EXACTLY `RGAP_FIBRE_BLOCK - GRAMMAR_FIBRE_BOUNDARY`, unconditionally in `t`.** Direct
corollary of the totalized G6 result; no new mechanism. -/
theorem active_fibre_innovation_sum_eq_Rgap_fibre_block_sub_boundary
    (U t : ℝ) (ht : t < 2 * Real.exp U) :
    ∑ m ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        innovationJ m * dynamicFibreIndicator U m t
      = RGAP_FIBRE_BLOCK U t - GRAMMAR_FIBRE_BOUNDARY U t := by
  unfold RGAP_FIBRE_BLOCK GRAMMAR_FIBRE_BOUNDARY
  rw [active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary U t ht]
  by_cases hab : activeLowerIndex U t ≤ activeUpperIndex U t
  · rw [if_pos hab, if_pos hab, if_pos hab]
  · rw [if_neg hab, if_neg hab, if_neg hab]; ring

/-- The corrected grammatical boundary is still uniformly bounded by `1`, exactly as master-doc
§4.2 requires (`phiOf ∈ [0,1]` gives `|Δphi| ≤ 1`; the degenerate branch is `0`). -/
theorem abs_GRAMMAR_FIBRE_BOUNDARY_le_one (U t : ℝ) : |GRAMMAR_FIBRE_BOUNDARY U t| ≤ 1 := by
  unfold GRAMMAR_FIBRE_BOUNDARY
  by_cases hab : activeLowerIndex U t ≤ activeUpperIndex U t
  · rw [if_pos hab]
    have h1 := phiOf_mem_zero_one (activeUpperIndex U t)
    have h2 := phiOf_mem_zero_one (activeLowerIndex U t)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [if_neg hab]; simp

/-- **G8 canonical quantitative object: the `Rgap`-block energy.** The sole remaining
quantitative kernel demanded by master-doc §5. -/
noncomputable def RGAP_FIBRE_ENERGY (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), RGAP_FIBRE_BLOCK U t ^ 2 * (1 / t ^ 2)

/-- **G8 headline result: `QJ(U)` (the already-compiled `dynamicPairwiseInnovationClosedForm`)
equals EXACTLY the integral of the squared difference `RGAP_FIBRE_BLOCK - GRAMMAR_FIBRE_BOUNDARY`.**
Composes G5 with the G8 core identity, pointwise under the integral sign. -/
theorem dynamicPairwiseInnovationClosedForm_eq_integral_Rgap_fibre_block_sq (U : ℝ) :
    dynamicPairwiseInnovationClosedForm U
      = ∫ t in Real.exp U..(2 * Real.exp U),
          (RGAP_FIBRE_BLOCK U t - GRAMMAR_FIBRE_BOUNDARY U t) ^ 2 * (1 / t ^ 2) := by
  rw [dynamicPairwiseInnovationClosedForm_eq_integral_fibre_sum_sq]
  apply intervalIntegral.integral_congr_ae_restrict
  have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ 2 * Real.exp U := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t ht htne
  have hUle : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  rw [Set.uIoc_of_le hUle] at ht
  have htlt : t < 2 * Real.exp U := lt_of_le_of_ne ht.2 htne
  rw [active_fibre_innovation_sum_eq_Rgap_fibre_block_sub_boundary U t htlt]

/-- The total Mellin mass of the window `[e^U, 2e^U]` under `dt/t²`, needed for the explicit
`exp(-U)` constant in the G8 bounds. -/
theorem total_mass_inv_sq_window (U : ℝ) :
    ∫ t in Real.exp U..(2 * Real.exp U), (1:ℝ) / t ^ 2 = (1 / 2) * Real.exp (-U) := by
  have h := integral_inv_sq_eq (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U] : Real.exp U ≤ 2 * Real.exp U)
  have hconv : (∫ t in Real.exp U..(2 * Real.exp U), (1:ℝ) / t ^ 2)
      = ∫ t in Real.exp U..(2 * Real.exp U), ((t:ℝ) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t _
    show (1:ℝ) / t ^ 2 = (t ^ 2)⁻¹
    rw [one_div]
  rw [hconv, h, Real.exp_neg]
  have hEpos := Real.exp_pos U
  field_simp
  ring

/-! ## G9.1–G9.2 — the exact bridge to `Nat.primeCounting'`

`p n := Nat.nth Nat.Prime n` (`Basic.lean`) is *literally* Mathlib's own prime enumeration, so
`Nat.primeCounting'_nth_eq` and the Galois connections `Nat.count_le_iff_le_nth` /
`Nat.lt_nth_iff_count_lt` apply with zero translation layer. This turns the breakpoint
characterization of §G9 into an EXACT (not asymptotic) count-of-primes identity: not a new
Chebyshev-strength estimate, but the precise finite combinatorial geometry of the active-fibre
support that master-doc §5 asks for. -/

/-- `p` composed with `Nat.primeCounting'` is the identity: the specialization of
`Nat.primeCounting'_nth_eq` to this repository's own prime enumeration. -/
theorem primeCounting'_p (n : ℕ) : Nat.primeCounting' (p n) = n := by
  unfold p
  exact Nat.primeCounting'_nth_eq n

/-- **G9.2 (unclamped case): the upper breakpoint index is exactly a prime count.** Whenever
neither `p (i+1)` nor `p (i+2)` has been clamped by the window `[e^U, 2e^U]` (i.e. both already
lie inside it, so `dynamicFibreLeft` reduces to the bare prime), `activeUpperIndex U t = i + 1`
holds exactly when `Nat.primeCounting' ⌈t⌉₊ = i + 2` — a genuine count of primes strictly below
`⌈t⌉₊`, not an estimate. Proved via `Nat.lt_ceil`/`Nat.ceil_le` (real-to-nat threshold transfer)
composed with the `Nat.nth`/`Nat.count` Galois connections. -/
theorem activeUpperIndex_eq_succ_iff_primeCounting_of_unclamped
    (U t : ℝ) (ht : t < 2 * Real.exp U) (i : ℕ)
    (h1lo : Real.exp U ≤ (p (i + 1) : ℝ)) (h1hi : (p (i + 1) : ℝ) ≤ 2 * Real.exp U)
    (h2lo : Real.exp U ≤ (p (i + 2) : ℝ)) (h2hi : (p (i + 2) : ℝ) ≤ 2 * Real.exp U) :
    activeUpperIndex U t = i + 1 ↔ Nat.primeCounting' ⌈t⌉₊ = i + 2 := by
  rw [activeUpperIndex_eq_succ_iff U t ht i]
  unfold dynamicFibreLeft windowBreak
  rw [min_eq_left h1hi, max_eq_right h1lo, min_eq_left h2hi, max_eq_right h2lo]
  have hcount_eq : Nat.count Nat.Prime ⌈t⌉₊ = Nat.primeCounting' ⌈t⌉₊ := rfl
  constructor
  · rintro ⟨hlt, hle⟩
    have e1 : p (i + 1) < ⌈t⌉₊ := Nat.lt_ceil.mpr hlt
    have e2 : ⌈t⌉₊ ≤ p (i + 2) := Nat.ceil_le.mpr hle
    have hc1 : i + 1 < Nat.count Nat.Prime ⌈t⌉₊ :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mpr e1
    have hc2 : Nat.count Nat.Prime ⌈t⌉₊ ≤ i + 2 :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mpr e2
    rw [hcount_eq] at hc1 hc2
    omega
  · intro heq
    have hc1 : i + 1 < Nat.count Nat.Prime ⌈t⌉₊ := by rw [hcount_eq]; omega
    have hc2 : Nat.count Nat.Prime ⌈t⌉₊ ≤ i + 2 := by rw [hcount_eq]; omega
    have e1 : p (i + 1) < ⌈t⌉₊ :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp hc1
    have e2 : ⌈t⌉₊ ≤ p (i + 2) :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mp hc2
    exact ⟨Nat.lt_ceil.mp e1, Nat.ceil_le.mp e2⟩

/-- **G9.2 (unclamped case, lower endpoint): symmetric to the upper-endpoint bridge.** Whenever
neither `j` nor `j + 1` has been clamped by `canonicalTHorizon U`, and neither `4 * p (j+1)` nor
`4 * p (j+2)` has been clamped by the window ceiling, `activeLowerIndex U t = j + 1` holds
exactly when `Nat.primeCounting ⌊t/4⌋₊ = j + 2` — an exact count of primes up to `⌊t/4⌋₊`. -/
theorem activeLowerIndex_eq_succ_iff_primeCounting_of_unclamped
    (U t : ℝ) (ht : t < 2 * Real.exp U) (ht0 : Real.exp U ≤ t) (j : ℕ)
    (hj1 : j ≤ canonicalTHorizon U) (hj1' : 4 * (p (j + 1) : ℝ) ≤ 2 * Real.exp U)
    (hj2 : j + 1 ≤ canonicalTHorizon U) (hj2' : 4 * (p (j + 2) : ℝ) ≤ 2 * Real.exp U) :
    activeLowerIndex U t = j + 1 ↔ Nat.primeCounting ⌊t / 4⌋₊ = j + 2 := by
  rw [activeLowerIndex_eq_succ_iff U t ht j]
  unfold dynamicFibreRight primeClampEndpoint
  rw [min_eq_right hj1, min_eq_right hj2, min_eq_left hj1', min_eq_left hj2']
  have htpos : 0 ≤ t / 4 := by nlinarith [Real.exp_pos U]
  have hcount_eq : Nat.count Nat.Prime (⌊t / 4⌋₊ + 1) = Nat.primeCounting ⌊t / 4⌋₊ := rfl
  have hpdef1 : p (j + 1) = Nat.nth Nat.Prime (j + 1) := rfl
  have hpdef2 : p (j + 2) = Nat.nth Nat.Prime (j + 2) := rfl
  constructor
  · rintro ⟨hle, hlt⟩
    have hle4 : (p (j + 1) : ℝ) ≤ t / 4 := by linarith
    have hlt4 : t / 4 < (p (j + 2) : ℝ) := by linarith
    have e1 : p (j + 1) ≤ ⌊t / 4⌋₊ := (Nat.le_floor_iff htpos).mpr hle4
    have e2 : ⌊t / 4⌋₊ < p (j + 2) := (Nat.floor_lt htpos).mpr hlt4
    rw [hpdef1] at e1
    rw [hpdef2] at e2
    have hc1 : j + 1 < Nat.count Nat.Prime (⌊t / 4⌋₊ + 1) :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mpr (by
        show Nat.nth Nat.Prime (j + 1) < ⌊t / 4⌋₊ + 1
        omega)
    have hc2 : Nat.count Nat.Prime (⌊t / 4⌋₊ + 1) ≤ j + 2 :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mpr (by
        show ⌊t / 4⌋₊ + 1 ≤ Nat.nth Nat.Prime (j + 2)
        omega)
    rw [hcount_eq] at hc1 hc2
    omega
  · intro heq
    have hc1 : j + 1 < Nat.count Nat.Prime (⌊t / 4⌋₊ + 1) := by rw [hcount_eq]; omega
    have hc2 : Nat.count Nat.Prime (⌊t / 4⌋₊ + 1) ≤ j + 2 := by rw [hcount_eq]; omega
    have e1 : Nat.nth Nat.Prime (j + 1) < ⌊t / 4⌋₊ + 1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOf_prime).mp hc1
    have e2 : ⌊t / 4⌋₊ + 1 ≤ Nat.nth Nat.Prime (j + 2) :=
      (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mp hc2
    rw [← hpdef1] at e1
    rw [← hpdef2] at e2
    have hle4 : (p (j + 1) : ℝ) ≤ t / 4 := (Nat.le_floor_iff htpos).mp (by
      show p (j + 1) ≤ ⌊t / 4⌋₊
      omega)
    have hlt4 : t / 4 < (p (j + 2) : ℝ) := (Nat.floor_lt htpos).mp (by
      show ⌊t / 4⌋₊ < p (j + 2)
      omega)
    constructor <;> linarith

/-- **G9.4: the endpoint pair `(i+1, j+1)` is exactly characterized by the four breakpoint
inequalities**, obtained by conjoining the already-compiled `activeUpperIndex_eq_succ_iff` and
`activeLowerIndex_eq_succ_iff`. No new mechanism: a direct `and_congr`. -/
theorem endpoint_pair_iff_cell (U t : ℝ) (ht : t < 2 * Real.exp U) (i j : ℕ) :
    (activeUpperIndex U t = i + 1 ∧ activeLowerIndex U t = j + 1)
      ↔ (dynamicFibreLeft U i < t ∧ t ≤ dynamicFibreLeft U (i + 1))
          ∧ (dynamicFibreRight U j ≤ t ∧ t < dynamicFibreRight U (j + 1)) :=
  and_congr (activeUpperIndex_eq_succ_iff U t ht i) (activeLowerIndex_eq_succ_iff U t ht j)

/-- Companion sanity fact: whenever the endpoint pair is achieved at some `t < 2 exp U`, the
cell is genuinely nonempty in the weak sense (`blockCellLeft ≤ blockCellRight`, both squeezed
by the witness `t`), so `blockWeight`'s `if`-guard is never spuriously triggered against a cell
that is actually witnessed (equality only in the knife-edge case where the two independent
breakpoint sequences — `dynamicFibreLeft`'s plain prime and `dynamicFibreRight`'s `4×`-clamped
prime — happen to coincide exactly at `t`, which `blockWeight`'s `if`-guard already handles
correctly by returning `0`). -/
theorem blockCellLeft_le_blockCellRight_of_endpoint_pair
    (U t : ℝ) (ht : t < 2 * Real.exp U) (i j : ℕ)
    (h : activeUpperIndex U t = i + 1 ∧ activeLowerIndex U t = j + 1) :
    blockCellLeft U i j ≤ blockCellRight U i j := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (endpoint_pair_iff_cell U t ht i j).mp h
  unfold blockCellLeft blockCellRight
  refine le_trans (max_le h1.le h3) (le_min h2 h4.le)

/-! ## G9.5 — the staircase is additive, not quadratic

Master-doc §4.1's central claim, made precise: the endpoint pair does not range over an
arbitrary `N²` grid. The key elementary fact is that the pair *sum*
`activeLowerIndex U t + activeUpperIndex U t` is monotone nondecreasing in `t` and, crucially,
strictly increases whenever the pair itself changes (since each component is separately
monotone, a change in the pair forces a strict increase in at least one component). This means
distinct realized pairs correspond to distinct values of a single ℕ-valued quantity confined to
an interval of length `canonicalTHorizon U + canonicalTHorizon (U + log 2)`: an additive bound
on the number of realizable cells, not the naive product of the two horizons. -/

/-- **G9.5 core fact: the pair sum strictly increases whenever the endpoint pair changes.**
Direct consequence of `activeLowerIndex_monotoneOn`/`activeUpperIndex_monotoneOn`: since both
components are individually monotone nondecreasing, a genuine change in the pair (either
component differing) forces a strict increase of at least one component, hence of the sum. -/
theorem endpoint_pair_sum_strictMono_of_ne (U : ℝ) {t1 t2 : ℝ}
    (ht12 : t1 ≤ t2) (ht2 : t2 < 2 * Real.exp U)
    (hne : activeLowerIndex U t1 ≠ activeLowerIndex U t2
      ∨ activeUpperIndex U t1 ≠ activeUpperIndex U t2) :
    activeLowerIndex U t1 + activeUpperIndex U t1
      < activeLowerIndex U t2 + activeUpperIndex U t2 := by
  have ha := activeLowerIndex_monotoneOn U ht12 ht2
  have hb := activeUpperIndex_monotoneOn U ht12 ht2
  rcases hne with hne | hne
  · have : activeLowerIndex U t1 < activeLowerIndex U t2 := lt_of_le_of_ne ha hne
    omega
  · have : activeUpperIndex U t1 < activeUpperIndex U t2 := lt_of_le_of_ne hb hne
    omega

/-- **G9.5 range bound: the pair sum never exceeds the sum of the two horizons.** Combines the
already-compiled `activeLowerIndex_le_horizon`/`activeUpperIndex_le_horizon`. -/
theorem endpoint_pair_sum_le_horizon_sum (U t : ℝ) (ht : t < 2 * Real.exp U) :
    activeLowerIndex U t + activeUpperIndex U t
      ≤ canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) := by
  have h1 := activeLowerIndex_le_horizon U t ht
  have h2 := activeUpperIndex_le_horizon U t ht
  omega

/-- **G9.5 headline result: the staircase support is additive, not the naive `N²` grid.**
Combining the two facts above: the map from `t` to the pair sum is a monotone nondecreasing
ℕ-valued function, injective across pair changes, confined to
`{0, ..., canonicalTHorizon U + canonicalTHorizon (U + log 2)}`. Consequently at most
`canonicalTHorizon U + canonicalTHorizon (U + log 2) + 1` distinct endpoint pairs — hence at
most that many cells with nonzero `blockWeight` — can be realized as `t` ranges over the
window, rather than the naive product of the two horizon sizes. -/
theorem endpoint_pair_distinct_count_le (U : ℝ)
    {t1 t2 : ℝ} (ht1 : t1 < 2 * Real.exp U) (ht2 : t2 < 2 * Real.exp U)
    (hne : activeLowerIndex U t1 ≠ activeLowerIndex U t2
      ∨ activeUpperIndex U t1 ≠ activeUpperIndex U t2) :
    activeLowerIndex U t1 + activeUpperIndex U t1
        ≠ activeLowerIndex U t2 + activeUpperIndex U t2
      ∧ activeLowerIndex U t1 + activeUpperIndex U t1
          ≤ canonicalTHorizon U + canonicalTHorizon (U + Real.log 2)
      ∧ activeLowerIndex U t2 + activeUpperIndex U t2
          ≤ canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) := by
  rcases le_total t1 t2 with hle | hle
  · exact ⟨(endpoint_pair_sum_strictMono_of_ne U hle ht2 hne).ne,
      endpoint_pair_sum_le_horizon_sum U t1 ht1, endpoint_pair_sum_le_horizon_sum U t2 ht2⟩
  · exact ⟨(endpoint_pair_sum_strictMono_of_ne U hle ht1
      (hne.imp Ne.symm Ne.symm)).ne',
      endpoint_pair_sum_le_horizon_sum U t1 ht1, endpoint_pair_sum_le_horizon_sum U t2 ht2⟩

/-! ## G9.6 (first brick) — `blockWeight` is nonnegative -/

/-- `blockCellLeft` is always strictly positive: it dominates `dynamicFibreLeft U i ≥ exp U > 0`. -/
theorem blockCellLeft_pos (U : ℝ) (i j : ℕ) : 0 < blockCellLeft U i j := by
  unfold blockCellLeft dynamicFibreLeft
  exact lt_of_lt_of_le (Real.exp_pos U) (le_max_of_le_left (windowBreak_ge U i))

/-- **`blockWeight` is always nonnegative.** On the nonempty branch, `blockCellLeft` is
strictly positive, so `blockCellLeft < blockCellRight` gives
`1/blockCellRight < 1/blockCellLeft`, i.e. a strictly positive antiderivative difference; on
the empty branch the value is `0` by definition. -/
theorem blockWeight_nonneg (U : ℝ) (i j : ℕ) : 0 ≤ blockWeight U i j := by
  unfold blockWeight
  split_ifs with h
  · have hLpos := blockCellLeft_pos U i j
    have h2 : 1 / blockCellRight U i j ≤ 1 / blockCellLeft U i j :=
      one_div_le_one_div_of_le hLpos h.le
    linarith
  · exact le_refl 0

/-! ## G9.6/G9.7 (mission item A) — closing the positive support of the staircase

Master-doc §10.A. `blockWeight U i j > 0` should imply the cell is genuinely witnessed by an
interior point `t`, giving a concrete `Finset` of realized pairs whose cardinality is bounded
additively (not `N²`) via the pair-sum injection already proved in G9.5. -/

/-- **`blockWeight` is positive exactly when the cell is nonempty (`blockCellLeft <
blockCellRight`).** Converse direction of `blockWeight_nonneg`'s case split, completing it to
an iff. -/
theorem blockWeight_pos_iff_overlap (U : ℝ) (i j : ℕ) :
    0 < blockWeight U i j ↔ blockCellLeft U i j < blockCellRight U i j := by
  have hLpos := blockCellLeft_pos U i j
  unfold blockWeight
  constructor
  · intro hpos
    by_contra hcon
    rw [if_neg hcon] at hpos
    exact lt_irrefl 0 hpos
  · intro hlt
    rw [if_pos hlt]
    have h2 : 1 / blockCellRight U i j < 1 / blockCellLeft U i j :=
      one_div_lt_one_div_of_lt hLpos hlt
    linarith

/-- **`blockWeight U i j > 0` implies the pair `(i+1, j+1)` is actually realized** by some
interior point `t < 2 exp U`. Constructive witness: the midpoint of the cell
`(blockCellLeft U i j, blockCellRight U i j)`. -/
theorem blockWeight_pos_implies_endpoint_pair_realized (U : ℝ) (i j : ℕ)
    (h : 0 < blockWeight U i j) :
    ∃ t : ℝ, t < 2 * Real.exp U
      ∧ activeUpperIndex U t = i + 1 ∧ activeLowerIndex U t = j + 1 := by
  have hlt := (blockWeight_pos_iff_overlap U i j).mp h
  set t : ℝ := (blockCellLeft U i j + blockCellRight U i j) / 2 with htdef
  have h1 : blockCellLeft U i j < t := by rw [htdef]; linarith
  have h2 : t < blockCellRight U i j := by rw [htdef]; linarith
  have hL_le : dynamicFibreLeft U i ≤ blockCellLeft U i j := le_max_left _ _
  have hR_le : dynamicFibreRight U j ≤ blockCellLeft U i j := le_max_right _ _
  have hL'_ge : blockCellRight U i j ≤ dynamicFibreLeft U (i + 1) := min_le_left _ _
  have hR'_ge : blockCellRight U i j ≤ dynamicFibreRight U (j + 1) := min_le_right _ _
  have h3 : dynamicFibreLeft U (i + 1) ≤ 2 * Real.exp U := windowBreak_le_two U (i + 1)
  have ht2 : t < 2 * Real.exp U := lt_of_lt_of_le h2 (le_trans hL'_ge h3)
  refine ⟨t, ht2, ?_, ?_⟩
  · rw [activeUpperIndex_eq_succ_iff U t ht2 i]
    exact ⟨lt_of_le_of_lt hL_le h1, le_of_lt (lt_of_lt_of_le h2 hL'_ge)⟩
  · rw [activeLowerIndex_eq_succ_iff U t ht2 j]
    exact ⟨(lt_of_le_of_lt hR_le h1).le, lt_of_lt_of_le h2 hR'_ge⟩

/-- The `Finset` of realized endpoint-pair indices, restricted to the horizons that already
bound any witnessed pair (`activeUpperIndex_le_horizon`/`activeLowerIndex_le_horizon`). -/
noncomputable def blockWeightSupport (U : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (canonicalTHorizon (U + Real.log 2)) ×ˢ Finset.range (canonicalTHorizon U)).filter
    (fun p => blockWeight U p.1 p.2 ≠ 0)

/-- **G9.5, fully closed: the positive support is a genuine `Finset` whose cardinality is
bounded additively by the sum of the two horizons, not by their product.** Proved via an
explicit injection into `Finset.range (Na + Nb + 1)` given by the pair sum
`i + j`, using `endpoint_pair_sum_strictMono_of_ne` (distinct realized pairs have distinct
sums) composed with `blockWeight_pos_implies_endpoint_pair_realized`. -/
theorem blockWeightSupport_card_le_horizon_sum (U : ℝ) :
    (blockWeightSupport U).card
      ≤ canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) + 1 := by
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 + p.2) (blockWeightSupport U)
      (Finset.range (canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) + 1)) := by
    intro p hp
    unfold blockWeightSupport at hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    have hpos : 0 < blockWeight U p.1 p.2 :=
      lt_of_le_of_ne (blockWeight_nonneg U p.1 p.2) (Ne.symm hp.2)
    obtain ⟨t, ht, hUp, hLo⟩ := blockWeight_pos_implies_endpoint_pair_realized U p.1 p.2 hpos
    have hle := endpoint_pair_sum_le_horizon_sum U t ht
    rw [hUp, hLo] at hle
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (blockWeightSupport U) := by
    intro p1 hp1 p2 hp2 heq
    simp only [] at heq
    by_contra hne
    unfold blockWeightSupport at hp1 hp2
    simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    have hpos1 : 0 < blockWeight U p1.1 p1.2 :=
      lt_of_le_of_ne (blockWeight_nonneg U p1.1 p1.2) (Ne.symm hp1.2)
    have hpos2 : 0 < blockWeight U p2.1 p2.2 :=
      lt_of_le_of_ne (blockWeight_nonneg U p2.1 p2.2) (Ne.symm hp2.2)
    obtain ⟨t1, ht1, hUp1, hLo1⟩ := blockWeight_pos_implies_endpoint_pair_realized U p1.1 p1.2 hpos1
    obtain ⟨t2, ht2, hUp2, hLo2⟩ := blockWeight_pos_implies_endpoint_pair_realized U p2.1 p2.2 hpos2
    have hpne : p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2 := by
      by_contra hc
      push_neg at hc
      exact hne (Prod.ext hc.1 hc.2)
    have hdisj : activeLowerIndex U t1 ≠ activeLowerIndex U t2
        ∨ activeUpperIndex U t1 ≠ activeUpperIndex U t2 := by
      rw [hLo1, hLo2, hUp1, hUp2]
      rcases hpne with hpne | hpne
      · right; omega
      · left; omega
    rcases le_total t1 t2 with hle12 | hle12
    · have := (endpoint_pair_sum_strictMono_of_ne U hle12 ht2 hdisj).ne
      rw [hUp1, hLo1, hUp2, hLo2] at this
      omega
    · have := (endpoint_pair_sum_strictMono_of_ne U hle12 ht1 (hdisj.imp Ne.symm Ne.symm)).ne
      rw [hUp1, hLo1, hUp2, hLo2] at this
      omega
  calc (blockWeightSupport U).card
      ≤ (Finset.range (canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = canonicalTHorizon U + canonicalTHorizon (U + Real.log 2) + 1 := Finset.card_range _

/-- Reverse-orientation telescoping sum, for moments (like the inverse mass) that are naturally
stated as `f j - f (j+1)` rather than `f (j+1) - f j`. -/
theorem telescope_range_rev (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (f j - f (j + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Row telescoping, cell log-mass.** -/
theorem scaleSubBreak_log_mass_row_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      = Real.log (windowBreak U (i + 1)) - Real.log (windowBreak U i) := by
  have h := telescope_range (fun j => Real.log (scaleSubBreak U i j)) (canonicalTHorizon U)
  rw [scaleSubBreak_left_eq hU i, scaleSubBreak_right_eq U i] at h
  exact h

/-- **Row telescoping, cell inverse-mass.** Note the reversed orientation
(`1/a - 1/b`, not `1/b - 1/a`), matching `blockWeight`'s own convention; hence the row sum
equals `1/windowBreak U i - 1/windowBreak U (i+1)`, not the other way round. -/
theorem scaleSubBreak_inverse_mass_row_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) (i : ℕ) :
    ∑ j ∈ Finset.range (canonicalTHorizon U),
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = 1 / windowBreak U i - 1 / windowBreak U (i + 1) := by
  have h := telescope_range_rev (fun j => 1 / scaleSubBreak U i j) (canonicalTHorizon U)
  rw [scaleSubBreak_left_eq hU i, scaleSubBreak_right_eq U i] at h
  exact h

/-- **Total telescoping of the cell log-mass**: `log(2 exp U) - log(exp U) = log 2` exactly. -/
theorem scaleSubBreak_log_mass_total_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) :
    ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
      = Real.log 2 := by
  have hlog3 : Real.log 3 ≤ U :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num : (3:ℝ) ≤ 12)) hU
  have hstep : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
          (Real.log (scaleSubBreak U i (j + 1)) - Real.log (scaleSubBreak U i j))
        = Real.log (windowBreak U (i + 1)) - Real.log (windowBreak U i) :=
    fun i _ => scaleSubBreak_log_mass_row_telescopes hU i
  rw [Finset.sum_congr rfl hstep]
  have h := telescope_range (fun i => Real.log (windowBreak U i))
    (canonicalTHorizon (U + Real.log 2))
  rw [windowBreak_zero_eq hlog3, windowBreak_horizon_eq] at h
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

/-- **Total telescoping of the cell inverse-mass**: `1/exp U - 1/(2 exp U) = (1/2) exp(-U)`
exactly, matching `total_mass_inv_sq_window`. -/
theorem scaleSubBreak_inverse_mass_total_telescopes {U : ℝ} (hU : Real.log 12 ≤ U) :
    ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
        ∑ j ∈ Finset.range (canonicalTHorizon U),
          (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = (1 / 2) * Real.exp (-U) := by
  have hlog3 : Real.log 3 ≤ U :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num : (3:ℝ) ≤ 12)) hU
  have hstep : ∀ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
      ∑ j ∈ Finset.range (canonicalTHorizon U),
          (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
        = 1 / windowBreak U i - 1 / windowBreak U (i + 1) :=
    fun i _ => scaleSubBreak_inverse_mass_row_telescopes hU i
  rw [Finset.sum_congr rfl hstep]
  have h := telescope_range_rev (fun i => 1 / windowBreak U i)
    (canonicalTHorizon (U + Real.log 2))
  rw [windowBreak_zero_eq hlog3, windowBreak_horizon_eq] at h
  rw [h, Real.exp_neg]
  have hEpos := Real.exp_pos U
  field_simp
  ring

/-- **§4.3: `staircaseCellDiscrepancy` is exactly the signed integral of the affine defect**
`((3/4)t + C)/t²` over the cell — not an algebraic artifact, the genuine Mellin-weighted
integral of the local CELL defect (`thetaScaleFourDefectReal t = (3/4)t + thetaScaleFourCellConstant`
on the cell, per the already-compiled `thetaScaleFourDefectReal_on_prime_scale_cell`). -/
theorem staircaseCellDiscrepancy_eq_integral {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    staircaseCellDiscrepancy a b C
      = ∫ t in a..b, ((3 / 4) * t + C) / t ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (3 / 4) * Real.log t - C * t⁻¹) (((3 / 4) * x + C) / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hxne : x ≠ 0 := hxpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => (3 / 4) * Real.log t) ((3 / 4) * x⁻¹) x :=
      (Real.hasDerivAt_log hxne).const_mul (3 / 4)
    have h2 : HasDerivAt (fun t : ℝ => -C * t⁻¹) (-C * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hxne).const_mul (-C)
    have hadd := h1.add h2
    have heq : (fun t : ℝ => (3 / 4) * Real.log t - C * t⁻¹)
        = (fun t : ℝ => (3 / 4) * Real.log t + -C * t⁻¹) := by funext t; ring
    have hval : (3 / 4) * x⁻¹ + -C * (-(x ^ 2)⁻¹) = ((3 / 4) * x + C) / x ^ 2 := by
      field_simp
    rw [heq, ← hval]
    exact hadd
  have hint : IntervalIntegrable (fun t : ℝ => ((3 / 4) * t + C) / t ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have : 0 < x := lt_of_lt_of_le ha hx.1
    positivity
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  unfold staircaseCellDiscrepancy
  ring

end RhGap

/-!
## Audit d'axiomes — prototype exploratoire (contenu certifié DÉPLACÉ au Tour 10E)
-/

#print axioms RhGap.bounded_measurable_div_intervalIntegrable
#print axioms RhGap.thetaScaleFourDefectReal_div_intervalIntegrable
#print axioms RhGap.affine_mellin_cell_linear_integral_exact
#print axioms RhGap.scaleCellLinearMoment_same
#print axioms RhGap.scale_subcell_linear_signal_exact
#print axioms RhGap.scale_subcell_linear_signal_exact_indexed
#print axioms RhGap.scale_subcell_linear_signal_exact_indexed_or_degenerate
#print axioms RhGap.scaleSubBreak_div_intervalIntegrable
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_double_partition_sum
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_indexed_linear_sum
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_indexed_log_mass_sum
#print axioms RhGap.thetaScaleFourCellConstant_succ_sub
#print axioms RhGap.scaleSubBreak_succ_eq_of_ge
#print axioms RhGap.inner_log_mass_sum_abel_by_parts
#print axioms RhGap.log_scaleSubBreak_diff_bound
#print axioms RhGap.inner_log_mass_sum_abs_le
#print axioms RhGap.inner_log_mass_sum_eq_effective_cutoff
#print axioms RhGap.inner_log_mass_sum_abel_by_parts_effective
#print axioms RhGap.triangularLogKernelRect_eq_triangularLogKernel
#print axioms RhGap.mem_range_min_succ_sub_one_iff
#print axioms RhGap.sum_range_ite_lt_eq_sum_Ico
#print axioms RhGap.sum_range_sum_range_min_pred_eq
#print axioms RhGap.inner_double_sum_eq_triangular_kernelRect
#print axioms RhGap.inner_double_sum_eq_triangular_kernel
#print axioms RhGap.scaleCellLinearMoment_sum_eq_endpoint_add_log_mass
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_global_signed_kernel_identity
#print axioms RhGap.triangularLogKernel_succ_sub
#print axioms RhGap.triangularLogWeight_succ_sub
#print axioms RhGap.triangularLogKernel_succ_sub_simplified
#print axioms RhGap.triangularLogKernel_second_diff
#print axioms RhGap.logPrimePrefix_succ_sub
#print axioms RhGap.triangularLogKernel_second_abel
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_double_abel_identity
#print axioms RhGap.M1_triangularLogKernel_telescopes
#print axioms RhGap.triangularLogWeight_abs_le
#print axioms RhGap.M2_triangularLogKernel_abs_le
#print axioms RhGap.M3_triangularLogKernel_linear_in_N
#print axioms RhGap.M4_triangularLogKernel_chasles
#print axioms RhGap.M5_triangularLogKernel_eq_zero_of_ge
#print axioms RhGap.S1_second_diff_sign_undetermined_statement
#print axioms RhGap.S2_triangularLogKernel_support
#print axioms RhGap.S3_triangularLogWeight_constant_uniform
#print axioms RhGap.second_abel_remainder_diagonal_bulk_split
#print axioms RhGap.sum_range_sum_Ico_add_two_eq
#print axioms RhGap.bulk_term_eq_column_sum
#print axioms RhGap.column_inner_sum_third_abel
#print axioms RhGap.bulk_term_eq_third_abel_column_sum
#print axioms RhGap.logPrimePrefix_ge_linear
#print axioms RhGap.column_inner_sum_third_abel_succ_sub
#print axioms RhGap.thetaScaleFourMellinLinearSignal_eq_completeGlobalSignedObject
#print axioms RhGap.scaleCellQuadraticForm_le_of_abs_le
#print axioms RhGap.thetaScaleFourMellinEnergy_le_of_cellConstant_bound
#print axioms RhGap.thetaScaleFourMellinEnergy_le_of_primeLogBlockSum_bound
#print axioms RhGap.canonicalTHorizon_nat_mul_upper
#print axioms RhGap.canonicalTHorizon_nat_mul_lower
#print axioms RhGap.canonicalTHorizon_double_bounds
#print axioms RhGap.canonicalTHorizon_quadruple_bounds
#print axioms RhGap.dynamicPairKernelClosedForm_le_inv_windowBreak
#print axioms RhGap.dynamicPairKernelClosedForm_le_exp_neg
#print axioms RhGap.dynamicPairKernelClosedForm_eq_zero_of_clamp_le
#print axioms RhGap.dynamicPairKernelClosedForm_eq_prime_endpoint
#print axioms RhGap.dynamicPairKernelClosedForm_eq_window_endpoint
#print axioms RhGap.dynamicPairKernelClosedForm_trichotomy
#print axioms RhGap.dynamicPairKernelClosedForm_pos_iff_lt_clamp
#print axioms RhGap.dynamicPairKernelClosedForm_eq_zero_of_windowBreak_eq_two_exp
#print axioms RhGap.dynamicPairKernelClosedForm_eq_zero_of_r_zero
#print axioms RhGap.dynamicPairwiseInnovationClosedForm_eq_two_branch
#print axioms RhGap.canonicalTHorizon_le_shift
#print axioms RhGap.canonicalTHorizon_persistent_subset
#print axioms RhGap.canonicalTHorizon_range_eq_persistent_union_entering
#print axioms RhGap.canonicalTHorizon_persistent_entering_disjoint
#print axioms RhGap.canonicalTHorizon_no_exiting_indices
#print axioms RhGap.p_succ_lt_two_exp_of_surviving
#print axioms RhGap.card_range_prime_succ_lt_le
#print axioms RhGap.H2_trivial_rate_no_gain
#print axioms RhGap.windowBreak_strictly_below_windowBreak_quadruple_shift
#print axioms RhGap.zero_reconstructed_Rgap_eq_Rgap
#print axioms RhGap.innovationJ_eq_Rgap_sub_coboundary
#print axioms RhGap.sum_union_sum_union_eq_four_blocks
#print axioms RhGap.dynamicPairwiseInnovationPrimeBranch_eq_sum_integrand
#print axioms RhGap.dynamicPairwiseInnovationPrimeBranch_shift_eq_four_blocks
#print axioms RhGap.sum_diag_add_sum_offdiag
#print axioms RhGap.scaleFourTransportedPersistentCore_diag_offdiag_split
#print axioms RhGap.dynamicPairwiseInnovationRightCapBranch_eq_sum_integrand
#print axioms RhGap.dynamicPairwiseInnovationRightCapBranch_shift_eq_four_blocks
#print axioms RhGap.dynamicPairwiseInnovationClosedForm_shift_eq_eight_blocks
#print axioms RhGap.sum_innovationJ_Ico_eq_Rgap_block_sub_coboundary
#print axioms RhGap.weighted_rank_one_pair_sum_eq_square
#print axioms RhGap.windowBreak_monotone
#print axioms RhGap.windowBreak_max_eq
#print axioms RhGap.primeClampEndpoint_min_eq
#print axioms RhGap.min_min_min_eq_real
#print axioms RhGap.dynamicRightEndpoint_pair_eq
#print axioms RhGap.pair_active_iff_both_fibres_active
#print axioms RhGap.pairActiveIndicator_eq_mul_fibreIndicators
#print axioms RhGap.intervalIntegrable_inv_sq
#print axioms RhGap.dynamicPairKernelClosedForm_eq_integral
#print axioms RhGap.primeClampEndpoint_monotone
#print axioms RhGap.dynamicFibreLeft_monotone
#print axioms RhGap.dynamicFibreRight_monotone
#print axioms RhGap.activeIndexSets_nonempty
#print axioms RhGap.dynamicFibreActive_iff_mem_Ico
#print axioms RhGap.activeUpperIndex_le_horizon
#print axioms RhGap.activeLowerIndex_le_horizon
#print axioms RhGap.activeUpperIndex_monotoneOn
#print axioms RhGap.activeLowerIndex_monotoneOn
#print axioms RhGap.activeUpperIndex_eq_succ_iff
#print axioms RhGap.activeLowerIndex_eq_succ_iff
#print axioms RhGap.dynamicPairKernelIntegrand_intervalIntegrable
#print axioms RhGap.dynamicPairwiseInnovationClosedForm_eq_integral_fibre_sum_sq
#print axioms RhGap.active_fibre_innovation_sum_eq_sum_Ico
#print axioms RhGap.active_fibre_innovation_sum_eq_ite_Rgap_sub_phi_boundary
#print axioms RhGap.active_fibre_innovation_sum_eq_Rgap_sub_phi_boundary
#print axioms RhGap.sum_Ico_log_p_succ_sub_eq_log_p_sub
#print axioms RhGap.grammar_coboundary_cancels_exactly_in_scaleCellCenteredConstant
#print axioms RhGap.active_fibre_innovation_sum_eq_Rgap_fibre_block_sub_boundary
#print axioms RhGap.abs_GRAMMAR_FIBRE_BOUNDARY_le_one
#print axioms RhGap.dynamicPairwiseInnovationClosedForm_eq_integral_Rgap_fibre_block_sq
#print axioms RhGap.total_mass_inv_sq_window
#print axioms RhGap.primeCounting'_p
#print axioms RhGap.activeUpperIndex_eq_succ_iff_primeCounting_of_unclamped
#print axioms RhGap.activeLowerIndex_eq_succ_iff_primeCounting_of_unclamped
#print axioms RhGap.endpoint_pair_iff_cell
#print axioms RhGap.blockCellLeft_le_blockCellRight_of_endpoint_pair
#print axioms RhGap.endpoint_pair_sum_strictMono_of_ne
#print axioms RhGap.endpoint_pair_sum_le_horizon_sum
#print axioms RhGap.endpoint_pair_distinct_count_le
#print axioms RhGap.blockCellLeft_pos
#print axioms RhGap.blockWeight_nonneg
#print axioms RhGap.blockWeight_pos_iff_overlap
#print axioms RhGap.blockWeight_pos_implies_endpoint_pair_realized
#print axioms RhGap.blockWeightSupport_card_le_horizon_sum
#print axioms RhGap.telescope_range
#print axioms RhGap.telescope_range_rev
#print axioms RhGap.scaleSubBreak_length_row_telescopes
#print axioms RhGap.scaleSubBreak_log_mass_row_telescopes
#print axioms RhGap.scaleSubBreak_inverse_mass_row_telescopes
#print axioms RhGap.scaleSubBreak_length_total_telescopes
#print axioms RhGap.scaleSubBreak_log_mass_total_telescopes
#print axioms RhGap.scaleSubBreak_inverse_mass_total_telescopes
#print axioms RhGap.scaleSubBreak_eq_blockCellLeft_of_overlap
#print axioms RhGap.scaleSubBreak_succ_eq_blockCellRight_of_overlap
#print axioms RhGap.scaleSubBreak_cell_degenerate_of_not_right_overlap
#print axioms RhGap.scaleSubBreak_cell_degenerate_of_not_left_overlap
#print axioms RhGap.cellInverseMass_eq_blockWeight_of_overlaps
#print axioms RhGap.cellInverseMass_eq_blockWeight
#print axioms RhGap.scaleCellQuadraticForm_completed_square_homogeneous
#print axioms RhGap.cellWeight_pos_of_active
#print axioms RhGap.scaleCellQuadraticForm_completed_square
#print axioms RhGap.staircaseCellDiscrepancy_eq_integral
#print axioms RhGap.two_mul_log_le_of_ge_one
#print axioms RhGap.log_le_sqrt_sub_inv_sqrt
#print axioms RhGap.log_ratio_sq_le
#print axioms RhGap.geometricCellVariance_nonneg
#print axioms RhGap.scaleCellQuadraticForm_completed_square_le
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_global_mean_variance_sum
#print axioms RhGap.geometricCellVariance_div_le_cellLength
#print axioms RhGap.geometricContribution_sum_le_exp
#print axioms RhGap.thetaScaleFourMellinEnergy_normalized_identity
#print axioms RhGap.normalizedGeometricStaircaseEnergy_le
#print axioms RhGap.thetaScaleFourDefectReal_eq_affine_on_cell
#print axioms RhGap.cellAffineState_eq_affine
#print axioms RhGap.thetaScaleFourDefectReal_eq_cellAffineState_add_drift
#print axioms RhGap.cellAffineState_step_eq_chebyshev
#print axioms RhGap.cellAffineState_step_eq_prime_log
#print axioms RhGap.cellAffineState_step_eq_R
#print axioms RhGap.cellAffineState_row_chasles
#print axioms RhGap.thetaScaleFourCellConstant_succ_sub_eq_innovation
#print axioms RhGap.cellAffineState_step_eq_innovation
#print axioms RhGap.staircaseCellDiscrepancy_eq_weighted_state_add_drift
#print axioms RhGap.staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy
#print axioms RhGap.staircaseCellDiscrepancy_sq_div_eq_weighted_state_energy_le
#print axioms RhGap.centeredMeanEnergy_eq_global_weighted_state_energy
#print axioms RhGap.sum_weight_mul_partial_sum_eq_tail_bilinear
#print axioms RhGap.row_energy_expansion
#print axioms RhGap.cellAffineState_row_energy_eq_cumulative_operator_plus_quadratic_remainder
#print axioms RhGap.cellWeight_eq_zero_of_ge
#print axioms RhGap.centeredMeanEnergyRow_eq_restricted_to_diagonal
#print axioms RhGap.cellAffineState_shifted_chasles
#print axioms RhGap.globalWeightedStateEnergy_eq_diagonal_restricted
#print axioms RhGap.scaleSubBreak_weight_pos_iff_step_pos
#print axioms RhGap.scaleSubBreak_step_pos_iff_maxmin
#print axioms RhGap.scaleSubBreak_step_pos_iff_four_conditions
#print axioms RhGap.scaleSubBreak_weight_pos_iff_four_conditions
#print axioms RhGap.blockWeight_pos_iff_scaleSubBreak_step_pos
#print axioms RhGap.blockWeight_pos_iff_strict_row_overlap
#print axioms RhGap.rowActiveStart_set_nonempty
#print axioms RhGap.rowActiveStopRaw_set_nonempty
#print axioms RhGap.lt_four_p_succ_succ_iff_rowActiveStart_le
#print axioms RhGap.four_p_succ_lt_iff_lt_rowActiveStopRaw
#print axioms RhGap.row_positive_support_interval
#print axioms RhGap.rowActiveStop_le_i_succ_of_nonempty
#print axioms RhGap.centeredMeanEnergyRow_eq_rowActiveSupport
#print axioms RhGap.globalWeightedStateEnergy_eq_rowActiveSupport
#print axioms RhGap.cellAffineState_eq_initial_plus_active_increments
#print axioms RhGap.rowActiveTailWeight_telescopes
#print axioms RhGap.rowActiveSupport_totalTailWeight_eq
#print axioms RhGap.log_ratio_second_order_upper
#print axioms RhGap.cellStateDrift_sq_div_le_cubic
#print axioms RhGap.logLinFracAuxFn_hasDerivAt
#print axioms RhGap.logLinFracAuxFn_deriv_nonneg
#print axioms RhGap.logLinFracAuxFn_continuousOn
#print axioms RhGap.two_mul_ratio_sub_one_div_add_one_le_log
#print axioms RhGap.log_ratio_second_order_lower
#print axioms RhGap.geometricCellVariance_div_le_cubic
#print axioms RhGap.rowActiveStart_le_canonicalTHorizon
#print axioms RhGap.rowActiveStopRaw_le_canonicalTHorizon
#print axioms RhGap.rowActiveStop_le_canonicalTHorizon
#print axioms RhGap.centeredMeanEnergyRow_eq_rowActiveSupport_canonical
#print axioms RhGap.globalWeightedStateEnergy_eq_rowActiveSupport_canonical
#print axioms RhGap.sum_weight_mul_partial_sum_eq_tail_bilinear_Ico
#print axioms RhGap.row_energy_expansion_Ico
#print axioms RhGap.quadraticRemainder_eq_gram_Ico
#print axioms RhGap.row_energy_expansion_Ico_gram
#print axioms RhGap.rowActiveEnergy_augmentedGram_factorization
#print axioms RhGap.globalWeightedStateEnergy_augmentedGram_factorization
#print axioms RhGap.tailWeight_eq_zero_of_ge
#print axioms RhGap.gram_linear_drops_terminal
#print axioms RhGap.gram_quadratic_drops_terminal
#print axioms RhGap.row_energy_expansion_Ico_gram_reduced
#print axioms RhGap.rowActiveEnergy_reducedGram_factorization
#print axioms RhGap.globalWeightedStateEnergy_reducedGram_factorization
#print axioms RhGap.reducedGram_of_any_state
#print axioms RhGap.centeredCellEnergy_eq_weighted_shiftedState_sq
#print axioms RhGap.centeredRowEnergy_eq_rowActiveSupport_canonical
#print axioms RhGap.centeredRowEnergy_eq_weighted_shiftedState_sq
#print axioms RhGap.rowActiveEnergy_reducedGram_shiftedState_factorization
#print axioms RhGap.centeredRowEnergy_reducedGram_factorization
#print axioms RhGap.globalCenteredEnergy_reducedGram_factorization
#print axioms RhGap.rowActiveEnergy_reducedGram_closedFormKernel
#print axioms RhGap.cellLength_le_four_prime_gap
#print axioms RhGap.scaleSubBreak_ge_exp
#print axioms RhGap.geometricCellVariance_div_le_cubic_uniform
#print axioms RhGap.geometricContribution_sum_le_of_maxCellLength
#print axioms RhGap.geometricContribution_sum_le_of_maxPrimeGap
#print axioms RhGap.cellStateDrift_sq_div_le_cubic_uniform
#print axioms RhGap.driftContribution_sum_le_of_maxCellLength
#print axioms RhGap.centeredCell_le_two_weighted_plus_two_drift
#print axioms RhGap.centeredContribution_sum_le_two_weighted_plus_drift
#print axioms RhGap.thetaScaleFourMellinEnergy_le_two_weighted_plus_remainder
#print axioms RhGap.geometricContribution_sum_le_exp
#print axioms RhGap.weightedMarkedState_cell_le_two_centered_plus_two_drift
#print axioms RhGap.weightedMarkedStateEnergy_sum_le_two_centered_plus_drift
#print axioms RhGap.weightedMarkedStateEnergy_le_two_B4_plus_remainder
#print axioms RhGap.thetaScaleFourDefectReal_bound_global
#print axioms RhGap.thetaScaleFourMellinEnergy_le_crude
#print axioms RhGap.thetaTwoScaleCorrelation_cross_pointwise
#print axioms RhGap.thetaTwoScaleCorrelation_intervalIntegrable
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_bilinear
#print axioms RhGap.thetaScaleFourMellinEnergy_le_two_thetaMellin_plus_half
#print axioms RhGap.thetaScaleFourDefectReal_intervalIntegrable_of_nonneg
#print axioms RhGap.thetaScaleFourMellinEnergy_le_crude_of_nonneg
#print axioms RhGap.subexponential_scale_four_of_subexponential_thetaMellin
#print axioms RhGap.subexponential_scale_four_iff_subexponential_thetaMellin
#print axioms RhGap.residue_sectorSimplePole
#print axioms RhGap.sum_transform6_expand
#print axioms RhGap.grammarSectorFamily_admits_arithmetically_empty_witness
#print axioms RhGap.globalCoord_does_not_bound_sectorEnergy
#print axioms RhGap.grammarSectorFamily_sectorEnergy_unbounded
