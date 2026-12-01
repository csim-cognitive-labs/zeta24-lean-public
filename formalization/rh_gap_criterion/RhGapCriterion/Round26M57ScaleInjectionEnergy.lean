/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25M50TerminalMellinEnergy
import RhGapCriterion.ScaleDifference
import RhGapCriterion.ScaleRigidity
import RhGapCriterion.Round26B4InnovationEnergy
import RhGapCriterion.Round25G2CVTkernelGramRepresentation
import RhGapCriterion.Round26M56ZeroMetaPatternScaleRigidity

/-!
# Tour 26-B4 (M.57) — énergie pairwise du défaut d'échelle réel, contraction, fermeture Round 26

Mission M.57. `docs/Strategie_Fondatrice_Recherche_RH.md` §9.4bis (M.57 correction of M.56's
claim boundary) is the mathematical authority for the scope of this file.

## Part I (this section) — continuous scale-four defect and its energy contraction

**M.57-A (§4).** `thetaScaleFourDefectReal x := thetaErrorReal x - thetaErrorReal (x / 4)` is
the real, continuous incarnation of the canonical scale-four defect `D₄`, and
`thetaErrorReal_eq_scaleFourDefect_add_previous` proves, reusing the already-compiled
`scale_four_discrepancy_reconstructs` (Round 14, `ScaleDifference.lean`), the EXACT
recomposition `thetaErrorReal x = D₄(x) + thetaErrorReal (x/4)` — no approximation.

**M.57 §5.** `thetaScaleFourMellinEnergy` is the dyadic Mellin energy of `D₄` (same window
convention as `thetaMellinLocalEnergy`, `Round25M50TerminalMellinEnergy.lean`).
`thetaMellinLocalEnergy_scale_four_recurrence` proves the genuine energy contraction

```
thetaMellinLocalEnergy U ≤ 2 * thetaScaleFourMellinEnergy U
                            + (1/2) * thetaMellinLocalEnergy (U - Real.log 4)
```

for `Real.log 4 ≤ U`, by (i) the pointwise bound `(a+b)² ≤ 2a²+2b²` applied to the exact
recomposition above, and (ii) the change of variable `t = 4s` on the shifted term
`thetaErrorReal (t/4)²/t²`, computed exactly via Mathlib's `intervalIntegral.integral_comp_div`
— the coefficient `1/2` is derived, not asserted.

**M.57 §6.** `theta_scale_four_energy_subexponential_implies_theta_mellin` iterates this
recurrence (via the already-compiled, previously-unused `contractive_energy_recurrence`,
`ScaleDifference.lean`) to transport `Subexponential thetaScaleFourMellinEnergy` to
`Subexponential thetaMellinLocalEnergy`. This is CONDITIONAL: the hypothesis
`Subexponential thetaScaleFourMellinEnergy` is not proved here or anywhere in this
repository. It is the exact B4 obligation fixed by this session (§9.5 of the strategy
document has the full report on whether it reduces further).

## Part II — discrete scale-block pairwise (cross-term-carrying) energy

**M.57-B (§7).** `scaleBlockIndex x n` marks `p(n+1) ∈ (x/4, x]`. `downClosed_filter_eq_range`
proves generically that a down-closed `ℕ`-predicate's filtered range is itself a genuine
`Finset.range` (using `p` strictly monotone). `fullATCumulative_sub_eq_sum_annulus` proves
the exact linear identity `fullATCumulative x - fullATCumulative y = Σ_{annulus} aT n`.
`scale_block_aT_eq_innovation_sum_add_boundary` upgrades this: the annulus is shown to be a
genuine contiguous `Finset.Ico`, so the grammatical coboundary telescopes EXACTLY (via
`path_coboundary_identity_v2`) to a single boundary term bounded by `1` — not a termwise
bound accumulated over the block.

**M.57-C (§8).** `scale_block_innovation_square_eq_pair_sum`: the square of the block's
innovation sum is EXACTLY the full pairwise double sum, retaining every cross term `m ≠ n`
— no Cauchy–Schwarz/AM-GM collapse anywhere (direct instance of `Finset.sum_mul_sum`).

**M.57 §9–10.** `VTkernel_eq_scaleBlockPairEnergy_add_rest` links the block's
`energyTerm`-weighted pairwise energy to the canonical `VTkernel`/`energyTerm`
(`TransformDecomposition.lean`) as an exact set-difference combination — no new kernel.
`zero_reconstructed_scale_block_pair_energy_eq_canonical` transports this PAIRWISE
(cross-term-carrying) object through the Round 24 `M(𝒵)=M` reconstruction
(`zero_reconstructed_any_derived_object_eq`), genuinely on the bilinear object, not merely a
sum of squares.

## M.57-D (§11–§12) — honest report: partition exploitation does NOT close 26-B4

Applying `TiltDriftLaw.lean`'s further grammar-pair-class closure tool,
`class_drift_conservation_under_tilt`, to the real cross terms
`innovationJ m * innovationJ n` was attempted and NOT completed: that theorem's own
hypothesis `htilt : Σ d i * P i = L` is a tilt/weighted-mean constraint that would need to be
discharged for the ACTUAL arithmetic cross-term family — no proof of any such constraint for
`innovationJ m * innovationJ n` exists in this repository, and establishing one
unconditionally is at least as hard as the residual itself (it amounts to a genuine
statistical/analytic regularity assumption on prime-gap fluctuations, of exactly the
RH-strength kind mission rule 9 in `docs/Strategie_Fondatrice_Recherche_RH.md` forbids
assuming). No mechanism in this session converts the exact pairwise identities of Part II
into a bound on the CONTINUOUS object Part I actually needs
(`thetaScaleFourMellinEnergy`) — that bridge (a discrete-to-Mellin correspondence for THIS
specific defect, analogous to `VTkernel_aT_eq_sum_weighted_R_sq`/`canonical_T_local_energy_eq_VTkernel`
for the older `R`/`aT` objects) is not established here.

```text
PAIRWISE_SCALE_IDENTITY_PROVED       = true  (scale_block_innovation_square_eq_pair_sum)
COBOUNDARY_TELESCOPED                = true  (scale_block_aT_eq_innovation_sum_add_boundary)
PAIR_CLASS_PARTITION_PROVED          = true, but only the energyTerm/VTkernel set-difference
                                        partition (VTkernel_eq_scaleBlockPairEnergy_add_rest);
                                        the further Transform6 grammar-pair-class partition
                                        via class_drift_conservation_under_tilt could NOT be
                                        instantiated (see above)
CYCLE_TRANSPORT_APPLIED              = true, on the pairwise object itself
                                        (zero_reconstructed_scale_block_pair_energy_eq_canonical)
ORDER_TERMS_APPLIED                  = the natural block order (Finset.Ico my mx); no further
                                        order-based decomposition was found productive
CROSS_TERMS_RETAINED                 = true, everywhere, no diagonalization performed

EXACT_REMAINING_PAIR_CLASS           = the full block Ico my mx × Ico my mx itself (no proper
                                        sub-partition of it was extracted)
EXACT_REMAINING_DOUBLE_SUM           = Σ_{m,n ∈ Ico my mx} innovationJ m * innovationJ n
                                        (= (scaleBlockInnovationSum x)^2), whose Mellin
                                        integral is exactly thetaScaleFourMellinEnergy
SIGN_OR_CANCELLATION_PROPERTY_REQUIRED = a genuine cross-term cancellation/decay estimate for
                                        Σ_{m≠n} innovationJ m · innovationJ n over dyadic
                                        prime-index blocks — the same weighted second moment
                                        of g_n − log p_n tracked as LEMMA-T-SPECTRAL-RIGIDITY
                                        since Round 6, now in its raw pairwise incarnation
FIRST_UNPROVED_LEAN_SIGNATURE         = Subexponential thetaScaleFourMellinEnergy
```

This is a genuine simplification of the M.56 obstruction (which left TWO entangled open
hypotheses, `hdecomp` and `hWT`, inside a single conditional theorem): M.57's Part I reduces
26-B4 to EXACTLY ONE clean, standalone, unconditionally-bridged hypothesis. It is not proved.
`GRAMMAR_INNOVATION_ENERGY_SUBEXPONENTIAL_PROVED`, `CANONICAL_DISCRETE_ENERGY_SUBEXPONENTIAL_PROVED`,
`THETA_MELLIN_ENERGY_SUBEXPONENTIAL_PROVED`, `ALL_NONTRIVIAL_ZEROS_RE_LE_HALF_PROVED`,
`ROUND26_B4_CLOSED`, and `ROUND26_CLOSED` remain `false`. `RIEMANN_HYPOTHESIS_PROVED = false`,
`RH_FOUND = false`.

No `sorry`/`admit`, no new axiom, anywhere in this file.
-/

noncomputable section

namespace RhGap

open Finset MeasureTheory

/-! ## M.57-A (§4) — Continuous scale-four defect, exact recomposition -/

/-- The continuous scale-four defect `D₄(x) = thetaErrorReal x - thetaErrorReal (x/4)`. -/
noncomputable def thetaScaleFourDefectReal (x : ℝ) : ℝ :=
  thetaErrorReal x - thetaErrorReal (x / 4)

/-- **Exact recomposition (mission §4 target, no approximation).** Reuses
`scale_four_discrepancy_reconstructs` (Round 14) instantiated at `thetaX = Chebyshev.theta x`,
`thetaQuarter = Chebyshev.theta (x/4)`. -/
theorem thetaErrorReal_eq_scaleFourDefect_add_previous (x : ℝ) :
    thetaErrorReal x = thetaScaleFourDefectReal x + thetaErrorReal (x / 4) := by
  have h := scale_four_discrepancy_reconstructs x (Chebyshev.theta x) (Chebyshev.theta (x / 4))
  unfold thetaScaleFourDefectReal
  rw [thetaErrorReal_eq, thetaErrorReal_eq]
  linarith [h]

/-! ## M.57 §5 — Mellin energy of the scale-four defect, and its contraction recurrence -/

theorem thetaScaleFourDefectReal_measurable : Measurable thetaScaleFourDefectReal := by
  have hshift : Measurable (fun x : ℝ => thetaErrorReal (x / 4)) :=
    thetaErrorReal_measurable.comp (measurable_id.div_const 4)
  exact thetaErrorReal_measurable.sub hshift

theorem thetaErrorReal_shift_measurable : Measurable (fun t : ℝ => thetaErrorReal (t / 4)) :=
  thetaErrorReal_measurable.comp (measurable_id.div_const 4)

/-- Auxiliary: `t/4` lies in the shifted window `[e^{U-log4}, 2e^{U-log4}]` whenever `t` lies
in `[e^U, 2e^U]`. -/
theorem shift_mem_window {U t : ℝ} (ht : t ∈ Set.Icc (Real.exp U) (2 * Real.exp U)) :
    t / 4 ∈ Set.Icc (Real.exp (U - Real.log 4)) (2 * Real.exp (U - Real.log 4)) := by
  have hexp : Real.exp (U - Real.log 4) = Real.exp U / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hexp]
  constructor
  · have := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4)).mpr ht.1
    linarith [this]
  · have h2 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4)).mpr ht.2
    have : (2 * Real.exp U) / 4 = 2 * (Real.exp U / 4) := by ring
    linarith [h2, this]

theorem thetaScaleFourDefectReal_bound_on_window {U : ℝ} (hU : Real.log 4 ≤ U) :
    ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |thetaScaleFourDefectReal t| ≤ (5 / 2) * Real.log 4 * Real.exp U := by
  intro t ht
  have hU0 : (0:ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have hUlog4 : (0:ℝ) ≤ U - Real.log 4 := by linarith
  have h1 := thetaErrorReal_bound_on_window hU0 t ht
  have h2 := thetaErrorReal_bound_on_window hUlog4 (t / 4) (shift_mem_window ht)
  have hexp : Real.exp (U - Real.log 4) = Real.exp U / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hexp] at h2
  unfold thetaScaleFourDefectReal
  calc |thetaErrorReal t - thetaErrorReal (t / 4)|
      ≤ |thetaErrorReal t| + |thetaErrorReal (t / 4)| := abs_sub _ _
    _ ≤ 2 * Real.log 4 * Real.exp U + 2 * Real.log 4 * (Real.exp U / 4) := add_le_add h1 h2
    _ = (5 / 2) * Real.log 4 * Real.exp U := by ring

theorem thetaErrorReal_shift_bound_on_window {U : ℝ} (hU : Real.log 4 ≤ U) :
    ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      |thetaErrorReal (t / 4)| ≤ (Real.log 4 / 2) * Real.exp U := by
  intro t ht
  have hUlog4 : (0:ℝ) ≤ U - Real.log 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    linarith
  have h2 := thetaErrorReal_bound_on_window hUlog4 (t / 4) (shift_mem_window ht)
  have hexp : Real.exp (U - Real.log 4) = Real.exp U / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hexp] at h2
  calc |thetaErrorReal (t / 4)| ≤ 2 * Real.log 4 * (Real.exp U / 4) := h2
    _ = (Real.log 4 / 2) * Real.exp U := by ring

theorem thetaScaleFourDefectReal_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) :
    IntervalIntegrable (fun t => (thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaScaleFourDefectReal_measurable
    (thetaScaleFourDefectReal_bound_on_window hU)

theorem thetaErrorReal_shift_intervalIntegrable {U : ℝ} (hU : Real.log 4 ≤ U) :
    IntervalIntegrable (fun t => (thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) :=
  bounded_measurable_sq_div_sq_intervalIntegrable (Real.exp_pos U)
    (by nlinarith [Real.exp_pos U]) thetaErrorReal_shift_measurable
    (thetaErrorReal_shift_bound_on_window hU)

/-- **Dyadic Mellin energy of the continuous scale-four defect** (mission §5). -/
noncomputable def thetaScaleFourMellinEnergy (U : ℝ) : ℝ :=
  ∫ t in Real.exp U..(2 * Real.exp U), (thetaScaleFourDefectReal t) ^ 2 / t ^ 2

theorem thetaScaleFourMellinEnergy_nonneg {U : ℝ} (hU : Real.log 4 ≤ U) :
    0 ≤ thetaScaleFourMellinEnergy U :=
  sq_div_sq_integral_nonneg (by nlinarith [Real.exp_pos U])
    (thetaScaleFourDefectReal_intervalIntegrable hU)

/-- Change of variable `t = 4s` on the shifted energy term, computed exactly via
`intervalIntegral.integral_comp_div` (Mathlib). -/
theorem thetaErrorReal_shift_integral_eq_quarter_mellin (U : ℝ) :
    (∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
      = (1 / 4) * thetaMellinLocalEnergy (U - Real.log 4) := by
  have hcongr : (fun t : ℝ => (thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
      = (fun t : ℝ => (thetaErrorReal (t / 4)) ^ 2 / (16 * (t / 4) ^ 2)) := by
    funext t; congr 1; ring
  rw [hcongr,
    intervalIntegral.integral_comp_div (fun s => (thetaErrorReal s) ^ 2 / (16 * s ^ 2))
      (show (4:ℝ) ≠ 0 by norm_num)]
  simp only [smul_eq_mul]
  have he : Real.exp U / 4 = Real.exp (U - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  have he2 : 2 * Real.exp U / 4 = 2 * Real.exp (U - Real.log 4) := by
    rw [← he]; ring
  rw [he, he2]
  have hfactor : (fun s : ℝ => (thetaErrorReal s) ^ 2 / (16 * s ^ 2))
      = (fun s : ℝ => (1 / 16) * ((thetaErrorReal s) ^ 2 / s ^ 2)) := by
    funext s; ring
  rw [hfactor, intervalIntegral.integral_const_mul]
  unfold thetaMellinLocalEnergy
  ring

/-- **The scale-four energy contraction recurrence (mission §5 target, coefficient `1/2`
derived, not asserted).** -/
theorem thetaMellinLocalEnergy_scale_four_recurrence {U : ℝ} (hU : Real.log 4 ≤ U) :
    thetaMellinLocalEnergy U
      ≤ 2 * thetaScaleFourMellinEnergy U + (1 / 2) * thetaMellinLocalEnergy (U - Real.log 4) := by
  have hU0 : (0:ℝ) ≤ U := le_trans (Real.log_nonneg (by norm_num)) hU
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hgD := (thetaScaleFourDefectReal_intervalIntegrable hU).const_mul (2:ℝ)
  have hgS := (thetaErrorReal_shift_intervalIntegrable hU).const_mul (2:ℝ)
  have hg : IntervalIntegrable
      (fun t => 2 * ((thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
        + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2))
      MeasureTheory.volume (Real.exp U) (2 * Real.exp U) := hgD.add hgS
  have hle := intervalIntegral.integral_mono_on hab
    (thetaErrorReal_intervalIntegrable hU0) hg
    (fun t ht => by
      have hsq : (thetaErrorReal t) ^ 2
          ≤ 2 * (thetaScaleFourDefectReal t) ^ 2 + 2 * (thetaErrorReal (t / 4)) ^ 2 := by
        have heq := thetaErrorReal_eq_scaleFourDefect_add_previous t
        rw [heq]; exact sq_add_le_two_mul_add_two_mul _ _
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht.1
      have ht2 : (0:ℝ) < t ^ 2 := by positivity
      have hcomb : 2 * ((thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
          + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2)
          = (2 * (thetaScaleFourDefectReal t) ^ 2 + 2 * (thetaErrorReal (t / 4)) ^ 2) / t ^ 2 := by
        field_simp
      rw [hcomb]
      exact (div_le_div_iff_of_pos_right ht2).mpr hsq)
  have hstep : thetaMellinLocalEnergy U
      ≤ (∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaScaleFourDefectReal t) ^ 2 / t ^ 2))
        + ∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2) := by
    calc thetaMellinLocalEnergy U
        = ∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2 := rfl
      _ ≤ ∫ t in Real.exp U..(2 * Real.exp U),
            (2 * ((thetaScaleFourDefectReal t) ^ 2 / t ^ 2)
              + 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2)) := hle
      _ = _ := intervalIntegral.integral_add hgD hgS
  have heq1 : (∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaScaleFourDefectReal t) ^ 2 / t ^ 2))
      = 2 * thetaScaleFourMellinEnergy U := by
    rw [intervalIntegral.integral_const_mul]; rfl
  have heq2 : (∫ t in Real.exp U..(2 * Real.exp U), 2 * ((thetaErrorReal (t / 4)) ^ 2 / t ^ 2))
      = 2 * ((1 / 4) * thetaMellinLocalEnergy (U - Real.log 4)) := by
    rw [intervalIntegral.integral_const_mul, thetaErrorReal_shift_integral_eq_quarter_mellin]
  rw [heq1, heq2] at hstep
  linarith [hstep]

/-! ## M.57 §6 — Conditional closure: scale-four subexponentiality ⟹ theta Mellin
subexponentiality -/

theorem thetaMellinLocalEnergy_le_exp_bound {U : ℝ} (hU : 0 ≤ U) :
    thetaMellinLocalEnergy U ≤ 4 * (Real.log 4) ^ 2 * Real.exp U := by
  have hab : Real.exp U ≤ 2 * Real.exp U := by nlinarith [Real.exp_pos U]
  have hbound : ∀ t ∈ Set.Icc (Real.exp U) (2 * Real.exp U),
      (thetaErrorReal t) ^ 2 / t ^ 2 ≤ 4 * (Real.log 4) ^ 2 := by
    intro t ht
    have h1 := thetaErrorReal_bound_on_window hU t ht
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos U) ht.1
    have ht1 : Real.exp U ≤ t := ht.1
    have hsq : (thetaErrorReal t) ^ 2 ≤ (2 * Real.log 4 * Real.exp U) ^ 2 := by
      have h1' := abs_le.mp h1
      nlinarith [h1'.1, h1'.2]
    have ht2 : Real.exp U ^ 2 ≤ t ^ 2 := by nlinarith [Real.exp_pos U, ht1]
    rw [div_le_iff₀ (by positivity)]
    calc (thetaErrorReal t) ^ 2 ≤ (2 * Real.log 4 * Real.exp U) ^ 2 := hsq
      _ = 4 * (Real.log 4) ^ 2 * (Real.exp U) ^ 2 := by ring
      _ ≤ 4 * (Real.log 4) ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
  calc thetaMellinLocalEnergy U
      = ∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2 := rfl
    _ ≤ ∫ _t in Real.exp U..(2 * Real.exp U), (4 * (Real.log 4) ^ 2 : ℝ) :=
        intervalIntegral.integral_mono_on hab (thetaErrorReal_intervalIntegrable hU)
          intervalIntegrable_const hbound
    _ = (2 * Real.exp U - Real.exp U) * (4 * (Real.log 4) ^ 2) := by
        rw [intervalIntegral.integral_const]; ring
    _ = Real.exp U * (4 * (Real.log 4) ^ 2) := by ring
    _ = 4 * (Real.log 4) ^ 2 * Real.exp U := by ring

/-- Uniform base bound on the residual window `[0, log 4)`. -/
theorem thetaMellinLocalEnergy_base_bound {U : ℝ} (hU0 : 0 ≤ U) (hU4 : U < Real.log 4) :
    thetaMellinLocalEnergy U ≤ 16 * (Real.log 4) ^ 2 := by
  have hexp4 : Real.exp U < 4 := by
    have h := Real.exp_lt_exp.mpr hU4
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 4)] at h
  have hmain := thetaMellinLocalEnergy_le_exp_bound hU0
  have hpos : (0:ℝ) ≤ 4 * (Real.log 4) ^ 2 := by positivity
  have hstep : 4 * (Real.log 4) ^ 2 * Real.exp U ≤ 4 * (Real.log 4) ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left hexp4.le hpos
  have : (4:ℝ) * (Real.log 4) ^ 2 * 4 = 16 * (Real.log 4) ^ 2 := by ring
  linarith [hmain, hstep, this]

/-- **Conditional closure (mission §6 target).** Genuinely CONDITIONAL: the hypothesis
`hD : Subexponential thetaScaleFourMellinEnergy` is the exact B4 obligation. Iterates
`thetaMellinLocalEnergy_scale_four_recurrence` via `contractive_energy_recurrence`
(`ScaleDifference.lean`, previously-compiled but unused) over the discrete grid `r + k·log4`
obtained by `Nat.floor`-decomposing `U = r + n·log4` with `r ∈ [0, log 4)`. -/
theorem theta_scale_four_energy_subexponential_implies_theta_mellin
    (hD : Subexponential thetaScaleFourMellinEnergy) :
    Subexponential thetaMellinLocalEnergy := by
  intro ε hε
  obtain ⟨C, hC, hDbound⟩ := hD ε hε
  refine ⟨16 * (Real.log 4) ^ 2 + 4 * C, by positivity, ?_⟩
  intro U hU
  have hlog4pos : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  set n : ℕ := ⌊U / Real.log 4⌋₊ with hndef
  set r : ℝ := U - (n : ℝ) * Real.log 4 with hrdef
  have hUdiv_nonneg : 0 ≤ U / Real.log 4 := div_nonneg hU hlog4pos.le
  have hnle : (n : ℝ) ≤ U / Real.log 4 := Nat.floor_le hUdiv_nonneg
  have hnlt : U / Real.log 4 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have h := (le_div_iff₀ hlog4pos).mp hnle
    rw [hrdef]; linarith
  have hr4 : r < Real.log 4 := by
    have h := (div_lt_iff₀ hlog4pos).mp hnlt
    rw [hrdef]; linarith
  set E : ℕ → ℝ := fun k => thetaMellinLocalEnergy (r + (k : ℝ) * Real.log 4) with hEdef
  set A : ℕ → ℝ := fun k => thetaScaleFourMellinEnergy (r + (k : ℝ) * Real.log 4) with hAdef
  set G : ℕ → ℝ := fun k => Real.exp (ε * (r + (k : ℝ) * Real.log 4)) with hGdef
  have hG0 : 1 ≤ G 0 := by
    have hrε : (0:ℝ) ≤ ε * r := mul_nonneg hε.le hr0
    calc (1:ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp (ε * (r + ((0:ℕ) : ℝ) * Real.log 4)) := by
          apply Real.exp_le_exp.mpr; push_cast; nlinarith [hrε]
  have hGnonneg : ∀ k, 0 ≤ G k := fun k => (Real.exp_pos _).le
  have hGmono : Monotone G := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    apply Real.exp_le_exp.mpr
    have hab2 : (a : ℝ) * Real.log 4 ≤ (b : ℝ) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hab' hlog4pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hE0 : E 0 ≤ 16 * (Real.log 4) ^ 2 := by
    have : E 0 = thetaMellinLocalEnergy r := by
      show thetaMellinLocalEnergy (r + ((0:ℕ):ℝ) * Real.log 4) = thetaMellinLocalEnergy r
      norm_num
    rw [this]
    exact thetaMellinLocalEnergy_base_bound hr0 hr4
  have hAbound : ∀ k, A k ≤ C * G k := by
    intro k
    exact hDbound (r + (k : ℝ) * Real.log 4) (by positivity)
  have hrec : ∀ k, E (k + 1) ≤ 2 * A (k + 1) + E k / 2 := by
    intro k
    have hstep : Real.log 4 ≤ r + ((k : ℝ) + 1) * Real.log 4 := by nlinarith [hr0, hlog4pos]
    have hkey := thetaMellinLocalEnergy_scale_four_recurrence hstep
    have heq : r + ((k : ℝ) + 1) * Real.log 4 - Real.log 4 = r + (k : ℝ) * Real.log 4 := by ring
    rw [heq] at hkey
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    show thetaMellinLocalEnergy (r + ((k + 1 : ℕ) : ℝ) * Real.log 4)
        ≤ 2 * thetaScaleFourMellinEnergy (r + ((k + 1 : ℕ) : ℝ) * Real.log 4)
          + thetaMellinLocalEnergy (r + (k : ℝ) * Real.log 4) / 2
    rw [hcast]
    linarith [hkey]
  have hclosure := contractive_energy_recurrence E A G (16 * (Real.log 4) ^ 2) C
    (by positivity) hC.le hG0 hGnonneg hGmono hE0 hAbound hrec
  have hEn := hclosure n
  have hfinal : r + (n : ℝ) * Real.log 4 = U := by rw [hrdef]; ring
  have hEn2 : thetaMellinLocalEnergy (r + (n : ℝ) * Real.log 4)
      ≤ (16 * (Real.log 4) ^ 2 + 4 * C) * Real.exp (ε * (r + (n : ℝ) * Real.log 4)) := hEn
  rw [← hfinal]
  exact hEn2

/-! ## M.57-B (§7) — Discrete scale-block identity for `fullATCumulative` -/

/-- **Scale-block indicator (mission §7): `p(n+1)` lies in the real annulus `(x/4, x]`.** -/
abbrev scaleBlockIndex (x : ℝ) (n : ℕ) : Prop := x / 4 < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x

/-- Generic fact: a down-closed filtered subset of `range (N+1)` is itself a range. Used to
show the real scale-block annulus is a genuine contiguous `ℕ`-interval (via `p` strictly
monotone), so that the grammatical coboundary telescopes EXACTLY over it. -/
theorem downClosed_filter_eq_range {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (hdown : ∀ n n', P n → n' ≤ n → P n') :
    ∃ m, (Finset.range (N + 1)).filter P = Finset.range m := by
  by_cases hne : ((Finset.range (N + 1)).filter P).Nonempty
  · refine ⟨((Finset.range (N + 1)).filter P).max' hne + 1, ?_⟩
    have hmmem : ((Finset.range (N + 1)).filter P).max' hne ∈ (Finset.range (N + 1)).filter P :=
      Finset.max'_mem _ hne
    rw [Finset.mem_filter, Finset.mem_range] at hmmem
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hk2⟩
      have hkle : k ≤ ((Finset.range (N + 1)).filter P).max' hne :=
        Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hk2⟩)
      omega
    · intro hk
      have hkm : k ≤ ((Finset.range (N + 1)).filter P).max' hne := by omega
      exact ⟨by omega, hdown _ k hmmem.2 hkm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

/-- **M.57-B core identity (mission §7 target `fullATCumulative_scale_difference_eq_sum_aT`).**
The scale-four difference of `fullATCumulative` equals exactly the sum of `aT` over the real
annulus `(y, x]`, for any `y ≤ x`, `0 ≤ y`. Instantiated at `y = x/4` this is exactly the
mission's requested identity. -/
theorem fullATCumulative_sub_eq_sum_annulus {x y : ℝ} (hxy : y ≤ x) (hy0 : 0 ≤ y) :
    fullATCumulative x - fullATCumulative y
      = ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter
          (fun n => y < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x), aT n := by
  have hNy_le_Nx : Nat.floor y ≤ Nat.floor x := Nat.floor_mono hxy
  have hSyext : (Finset.range (Nat.floor y + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y)
      = (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hn, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hn, hp⟩
      have hle : (n : ℝ) + 1 ≤ (p (n + 1) : ℝ) := by exact_mod_cast le_p (n + 1)
      have hny : (n : ℝ) ≤ y := by linarith
      have hnfloor : n ≤ Nat.floor y := Nat.le_floor hny
      exact ⟨by omega, hp⟩
  have hpartition : (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x)
      = (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y)
        ∪ (Finset.range (Nat.floor x + 1)).filter
            (fun n => y < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hn, hpx⟩
      by_cases hpy : (p (n + 1) : ℝ) ≤ y
      · exact Or.inl ⟨hn, hpy⟩
      · exact Or.inr ⟨hn, not_le.mp hpy, hpx⟩
    · rintro (⟨hn, hpy⟩ | ⟨hn, _, hpx⟩)
      · exact ⟨hn, le_trans hpy hxy⟩
      · exact ⟨hn, hpx⟩
  have hdisjoint : Disjoint
      ((Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y))
      ((Finset.range (Nat.floor x + 1)).filter
        (fun n => y < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    linarith [hn1.2, hn2.2.1]
  have hsum_split : ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x), aT n
      = (∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y), aT n)
        + ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter
            (fun n => y < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x), aT n := by
    rw [hpartition]; exact Finset.sum_union hdisjoint
  have hfx : fullATCumulative x
      = ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x), aT n := rfl
  have hfy : fullATCumulative y
      = ∑ n ∈ (Finset.range (Nat.floor y + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ y), aT n := rfl
  rw [hfx, hfy, hSyext, hsum_split]
  ring

/-- **M.57-B, `aT`-block rewritten as innovation plus a genuinely telescoped, uniformly
bounded coboundary (mission §7 target `scale_block_aT_eq_innovation_sum_add_boundary`).**
The annulus filter over `range (Nat.floor x + 1)` is a down-closed set of `ℕ` (since `p` is
strictly monotone, `downClosed_filter_eq_range`), hence a genuine `Finset.range`; both the
`≤ x/4` set and the `≤ x` set are such ranges, so the annulus itself is a genuine `Finset.Ico`,
and the coboundary telescopes EXACTLY via `path_coboundary_identity_v2` (not merely a termwise
bound). -/
theorem scale_block_aT_eq_innovation_sum_add_boundary (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary : ℝ, |boundary| ≤ 1 ∧
      fullATCumulative x - fullATCumulative (x / 4)
        = (∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x), innovationJ n)
          + boundary := by
  have hy0 : (0:ℝ) ≤ x / 4 := by linarith
  have hxy : x / 4 ≤ x := by linarith
  have hdownP : ∀ (z : ℝ) (n n' : ℕ), (p (n + 1) : ℝ) ≤ z → n' ≤ n → (p (n' + 1) : ℝ) ≤ z := by
    intro z n n' hp hn'
    have hmono : p (n' + 1) ≤ p (n + 1) := p_strictMono.monotone (by omega)
    have : (p (n' + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by exact_mod_cast hmono
    linarith
  obtain ⟨my, hmy⟩ := downClosed_filter_eq_range (N := Nat.floor x)
    (P := fun n => (p (n + 1) : ℝ) ≤ x / 4) (hdownP (x / 4))
  obtain ⟨mx, hmx⟩ := downClosed_filter_eq_range (N := Nat.floor x)
    (P := fun n => (p (n + 1) : ℝ) ≤ x) (hdownP x)
  have hmy_le_mx : my ≤ mx := by
    have hsub : (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x / 4)
        ⊆ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 hxy⟩
    rw [hmy, hmx] at hsub
    exact Finset.range_subset_range.mp hsub
  have hannulus_eq : (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x)
      = Finset.Ico my mx := by
    unfold scaleBlockIndex
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hn, hy, hx⟩
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        have hmem : n ∈ Finset.range my := Finset.mem_range.mpr hcon
        rw [← hmy] at hmem
        simp only [Finset.mem_filter, Finset.mem_range] at hmem
        linarith [hmem.2]
      · have hmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hx⟩
        rw [hmx] at hmem
        exact Finset.mem_range.mp hmem
    · rintro ⟨hmyle, hmxlt⟩
      have hxmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) := by
        rw [hmx]; exact Finset.mem_range.mpr hmxlt
      simp only [Finset.mem_filter, Finset.mem_range] at hxmem
      refine ⟨hxmem.1, ?_, hxmem.2⟩
      by_contra hcon
      push_neg at hcon
      have hmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxmem.1, hcon⟩
      rw [hmy] at hmem
      have := Finset.mem_range.mp hmem
      omega
  have hannulus := fullATCumulative_sub_eq_sum_annulus hxy hy0
  rw [hannulus_eq] at hannulus
  have htel_x := path_coboundary_identity_v2 innovationJ phiOf mx
  have htel_y := path_coboundary_identity_v2 innovationJ phiOf my
  have hcongr_x : ∑ n ∈ Finset.range mx, (innovationJ n + (phiOf (n + 1) - phiOf n))
      = ∑ n ∈ Finset.range mx, aT n :=
    Finset.sum_congr rfl (fun n _ => (aT_eq_innovationJ_add_coboundary n).symm)
  have hcongr_y : ∑ n ∈ Finset.range my, (innovationJ n + (phiOf (n + 1) - phiOf n))
      = ∑ n ∈ Finset.range my, aT n :=
    Finset.sum_congr rfl (fun n _ => (aT_eq_innovationJ_add_coboundary n).symm)
  rw [hcongr_x] at htel_x
  rw [hcongr_y] at htel_y
  have hIco_aT : ∑ n ∈ Finset.Ico my mx, aT n
      = (∑ n ∈ Finset.range mx, aT n) - ∑ n ∈ Finset.range my, aT n := by
    have hconsecutive : (∑ n ∈ Finset.range my, aT n) + ∑ n ∈ Finset.Ico my mx, aT n
        = ∑ n ∈ Finset.range mx, aT n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive aT (Nat.zero_le my) hmy_le_mx]
    linarith [hconsecutive]
  have hIco_innovation : ∑ n ∈ Finset.Ico my mx, innovationJ n
      = (∑ n ∈ Finset.range mx, innovationJ n) - ∑ n ∈ Finset.range my, innovationJ n := by
    have hconsecutive : (∑ n ∈ Finset.range my, innovationJ n)
        + ∑ n ∈ Finset.Ico my mx, innovationJ n
        = ∑ n ∈ Finset.range mx, innovationJ n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive innovationJ (Nat.zero_le my) hmy_le_mx]
    linarith [hconsecutive]
  refine ⟨phiOf mx - phiOf my, ?_, ?_⟩
  · exact unit_potential_difference_bound_v2 (phiOf my) (phiOf mx)
      (phiOf_mem_zero_one my).1 (phiOf_mem_zero_one my).2
      (phiOf_mem_zero_one mx).1 (phiOf_mem_zero_one mx).2
  · rw [hannulus, hIco_aT, htel_x, htel_y, hannulus_eq, hIco_innovation]
    ring

/-! ## M.57-C (§8) — Pairwise cross-term-preserving square of the block innovation sum -/

/-- **Scale-block innovation sum (mission §8): `Jblock(x) = Σ_{block} innovationJ n`.** -/
noncomputable def scaleBlockInnovationSum (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x), innovationJ n

/-- **M.57-C target (mission §8 `scale_block_innovation_square_eq_pair_sum`, NO
diagonalization).** The square of the scale-block innovation sum is EXACTLY the full
pairwise double sum over the block, retaining every cross term `m ≠ n` alongside the
diagonal `m = n` — no Cauchy–Schwarz/AM-GM collapse to `(#indices) · Σ innovationJ²` is
performed anywhere. Direct instance of Mathlib's `Finset.sum_mul_sum`. -/
theorem scale_block_innovation_square_eq_pair_sum (x : ℝ) :
    (scaleBlockInnovationSum x) ^ 2
      = ∑ m ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
          ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x),
            innovationJ m * innovationJ n := by
  unfold scaleBlockInnovationSum
  rw [sq, Finset.sum_mul_sum]

/-! ## M.57 §9 — Linking the block's pairwise energy to the existing `energyTerm`/`VTkernel`
kernel (no new classifier: a direct exact partition of `VTkernel` by set difference) -/

/-- **The block's `energyTerm`-weighted pairwise energy (mission §9): the SAME canonical
kernel `energyTerm`/`VTkernel` (`TransformDecomposition.lean`), restricted to the block
`Finset.Ico my mx`, with every cross term `m ≠ n` retained.** -/
noncomputable def scaleBlockPairEnergy (X : ℝ) (my mx : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico my mx, ∑ n ∈ Finset.Ico my mx, energyTerm innovationJ X m n

/-- **M.57 §9 target (`scale_injection_pair_energy_eq_existing_kernel_combination`).** The
block's pairwise `energyTerm` energy is EXACTLY `VTkernel innovationJ X N` minus the sum of
`energyTerm` over the complementary index pairs — a genuine exact difference/combination of
the already-proved canonical objects (`energyTerm`, `VTkernel`), no new kernel or
classifier. -/
theorem VTkernel_eq_scaleBlockPairEnergy_add_rest (X : ℝ) (my mx N : ℕ)
    (hmxN : mx ≤ N) :
    VTkernel innovationJ X N
      = scaleBlockPairEnergy X my mx
        + ∑ mn ∈ (Finset.range N ×ˢ Finset.range N) \ (Finset.Ico my mx ×ˢ Finset.Ico my mx),
            energyTerm innovationJ X mn.1 mn.2 := by
  have hsub : Finset.Ico my mx ×ˢ Finset.Ico my mx ⊆ Finset.range N ×ˢ Finset.range N := by
    intro mn hmn
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hmn ⊢
    exact ⟨lt_of_lt_of_le hmn.1.2 hmxN, lt_of_lt_of_le hmn.2.2 hmxN⟩
  have hVT : VTkernel innovationJ X N
      = ∑ mn ∈ Finset.range N ×ˢ Finset.range N, energyTerm innovationJ X mn.1 mn.2 := by
    unfold VTkernel
    rw [← Finset.sum_product']
  have hblock : scaleBlockPairEnergy X my mx
      = ∑ mn ∈ Finset.Ico my mx ×ˢ Finset.Ico my mx, energyTerm innovationJ X mn.1 mn.2 := by
    unfold scaleBlockPairEnergy
    rw [← Finset.sum_product']
  rw [hVT, hblock, add_comm]
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]

/-! ## M.57 §10 — `M(𝒵)=M` zero-reconstruction of the block's pairwise energy -/

/-- Generic (never a direct alias of `p`/`gnat`) scale-block pairwise energy, mirroring
M.56's `innovationJFrom` pattern: built from a free position/gap pair. -/
noncomputable def scaleBlockPairEnergyFrom (pos gap : ℕ → ℕ) (X : ℝ) (my mx : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico my mx, ∑ n ∈ Finset.Ico my mx, energyTerm (innovationJFrom pos gap) X m n

theorem scaleBlockPairEnergyFrom_p_gnat_eq (X : ℝ) (my mx : ℕ) :
    scaleBlockPairEnergyFrom p gnat X my mx = scaleBlockPairEnergy X my mx := by
  unfold scaleBlockPairEnergyFrom scaleBlockPairEnergy energyTerm
  simp_rw [innovationJFrom_p_gnat_eq]

/-- **M.57 §10 target (`zero_reconstructed_scale_block_pair_energy_eq_canonical`).** The
scale-block PAIRWISE energy — retaining every cross term `m ≠ n`, via the real bilinear
kernel `energyTerm`, not merely a sum of squares — built from the zero-reconstructed
position/gap pair equals EXACTLY the canonical one. Genuine instance of the Round 24
universal transport theorem `zero_reconstructed_any_derived_object_eq` applied directly to
the pairwise object. -/
theorem zero_reconstructed_scale_block_pair_energy_eq_canonical (X : ℝ) (my mx : ℕ) :
    scaleBlockPairEnergyFrom zerosPrimePosition zerosPrimeGap X my mx
      = scaleBlockPairEnergy X my mx := by
  rw [zero_reconstructed_any_derived_object_eq
      (fun pos gap => scaleBlockPairEnergyFrom pos gap X my mx),
    scaleBlockPairEnergyFrom_p_gnat_eq]

end RhGap

/-!
## Audit d'axiomes (Tour 26-B4, M.57, partie continue)
-/

#print axioms RhGap.thetaErrorReal_eq_scaleFourDefect_add_previous
#print axioms RhGap.thetaScaleFourDefectReal_measurable
#print axioms RhGap.thetaScaleFourDefectReal_bound_on_window
#print axioms RhGap.thetaScaleFourDefectReal_intervalIntegrable
#print axioms RhGap.thetaScaleFourMellinEnergy_nonneg
#print axioms RhGap.thetaErrorReal_shift_integral_eq_quarter_mellin
#print axioms RhGap.thetaMellinLocalEnergy_scale_four_recurrence
#print axioms RhGap.thetaMellinLocalEnergy_base_bound
#print axioms RhGap.theta_scale_four_energy_subexponential_implies_theta_mellin
#print axioms RhGap.downClosed_filter_eq_range
#print axioms RhGap.fullATCumulative_sub_eq_sum_annulus
#print axioms RhGap.scale_block_aT_eq_innovation_sum_add_boundary
#print axioms RhGap.scale_block_innovation_square_eq_pair_sum
#print axioms RhGap.VTkernel_eq_scaleBlockPairEnergy_add_rest
#print axioms RhGap.scaleBlockPairEnergyFrom_p_gnat_eq
#print axioms RhGap.zero_reconstructed_scale_block_pair_energy_eq_canonical
