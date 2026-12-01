/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26B4GrammarSpectralClosure

/-!
# Round 26-B4 — projected annular scale-four accumulation

This module executes the helper steps of the single active Round 26 lock
`GRAMMAR_SPECTRAL_SCALE_RIGIDITY_PROVED`, in the order fixed by the normative addendum
`RH_TERMINAL_POST_CODEX_SHIFT_LOCK_2026_07_27`:

1. `CELL` recomposition before any absolute value, square or Cauchy–Schwarz;
2. the exact Walsh–Hadamard basis of the four `Transform6` sectors;
3. the genuine projected sector residue state `vρ` and its global coordinate;
4. the *induced* scale-four shift `U ↦ U + log 4` on that trajectory (never a universal
   finite `G4`, never `G4ρ v := λρ • v`);
5. the terminal spectral contradiction from a polynomial/subexponential accumulation bound.

No new gate, no new round, no new channel, no `sorry`, no new axiom.
-/

noncomputable section

open Finset Filter Complex Asymptotics
open scoped BigOperators Topology

namespace RhGap

/-! ## 1. `CELL` recomposition (addendum §4)

The nine historical pairwise groups are the over-parametrised expansion of a single
annular logarithmic mass.  The exact recomposition below collapses them to one Chebyshev
block *before* any estimation. -/

/-- **CELL, Chebyshev form.**  The scale-four cell constant is exactly minus the Chebyshev
`θ`-block between the two prime heights of the cell.  Every `p m` cancels: only the
logarithmic annular mass survives. -/
theorem thetaScaleFourCellConstant_eq_neg_chebyshev_block
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    thetaScaleFourCellConstant m j
      = -(chebyshevθ (p m) - chebyshevθ (p j)) := by
  have hm : 1 ≤ m := le_trans hj hjm
  unfold thetaScaleFourCellConstant
  rw [correctedTAtPrime_eq_p_sub_chebyshev m hm,
    correctedTAtPrime_eq_p_sub_chebyshev j hj]
  ring

/-- **CELL, prime-index form (the addendum's `θm` statement).**
`C_{m,j} = -(θm (m+1) - θm (j+1))`. -/
theorem thetaScaleFourCellConstant_eq_neg_theta_block
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    thetaScaleFourCellConstant m j
      = -(θm (m + 1) - θm (j + 1)) := by
  rw [thetaScaleFourCellConstant_eq_neg_chebyshev_block hj hjm,
    enumeration_bookkeeping m, enumeration_bookkeeping j]

/-- **CELL, explicit annular logarithmic mass.**
`C_{m,j} = -∑_{n=j+1}^{m} log p_n`.  This is the exact centered scale-four annular prime
mass demanded by the addendum, with the sign preserved. -/
theorem thetaScaleFourCellConstant_eq_neg_sum_log_primes
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    thetaScaleFourCellConstant m j
      = -∑ n ∈ Finset.Ico (j + 1) (m + 1), Real.log (p n) := by
  rw [thetaScaleFourCellConstant_eq_neg_theta_block hj hjm]
  have hsplit :
      ∑ n ∈ Finset.range (j + 1), Real.log (p n)
        + ∑ n ∈ Finset.Ico (j + 1) (m + 1), Real.log (p n)
      = ∑ n ∈ Finset.range (m + 1), Real.log (p n) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)
  unfold θm
  linarith [hsplit]

/-- A degenerate scale-four subcell carries no energy, for *any* cell constant. -/
theorem scaleCellQuadraticForm_degenerate (a C : ℝ) :
    scaleCellQuadraticForm a a C = 0 := by
  unfold scaleCellQuadraticForm
  ring

/-- **B4 rewritten through `CELL`, before any estimation (addendum §15, step 2).**
The scale-four Mellin energy is the exact double sum of subcell quadratic forms whose
constant is a *single centered annular Chebyshev block*.  The nine historical pairwise
groups `k×k, …, log×log` no longer appear anywhere: they have been recomposed, with the
sign preserved, before any absolute value, square or Cauchy–Schwarz. -/
theorem thetaScaleFourMellinEnergy_eq_cell_recomposed_annular_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellQuadraticForm
              (scaleSubBreak U i j)
              (scaleSubBreak U i (j + 1))
              (-(chebyshevθ (p (i + 1)) - chebyshevθ (p (j + 1)))) := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_or_eq_of_le (scaleSubBreak_step_nonneg U i j) with hlt | heq
  · have hji : j ≤ i := scaleSubBreak_nontrivial_inner_index_le_outer_index hlt
    rw [thetaScaleFourCellConstant_eq_neg_chebyshev_block
      (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ i + 1)]
  · rw [← heq, scaleCellQuadraticForm_degenerate, scaleCellQuadraticForm_degenerate]

/-- The same recomposition with the annular constant written as the explicit centered
logarithmic prime mass `-∑_{n=j+2}^{i+1} log p_n`. -/
theorem thetaScaleFourMellinEnergy_eq_cell_recomposed_log_mass_sum
    {U : ℝ} (hU : Real.log 12 ≤ U) :
    thetaScaleFourMellinEnergy U
      = ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            scaleCellQuadraticForm
              (scaleSubBreak U i j)
              (scaleSubBreak U i (j + 1))
              (-∑ n ∈ Finset.Ico (j + 2) (i + 2), Real.log (p n)) := by
  rw [thetaScaleFourMellinEnergy_eq_indexed_quadratic_sum hU]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_or_eq_of_le (scaleSubBreak_step_nonneg U i j) with hlt | heq
  · have hji : j ≤ i := scaleSubBreak_nontrivial_inner_index_le_outer_index hlt
    rw [thetaScaleFourCellConstant_eq_neg_sum_log_primes
      (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ i + 1)]
  · rw [← heq, scaleCellQuadraticForm_degenerate, scaleCellQuadraticForm_degenerate]

/-! ## 2. Exact Walsh–Hadamard basis of the four sectors (addendum §5)

`σ_n := grammarPrimeStateChi3 n ∈ {-1, +1}`.  Everything here is a change of basis of the
already canonical grammar: no new state, no new family. -/

/-- `φ_n = (1 - σ_n)/2`. -/
theorem phiOf_eq_walsh (n : ℕ) :
    phiOf n = (1 - grammarPrimeStateChi3 n) / 2 := by
  unfold phiOf grammarPrimeStateChi3
  ring

/-- `Δφ_n = (σ_n - σ_{n+1})/2`. -/
theorem phiOf_coboundary_eq_walsh (n : ℕ) :
    phiOf (n + 1) - phiOf n
      = (grammarPrimeStateChi3 n - grammarPrimeStateChi3 (n + 1)) / 2 := by
  rw [phiOf_eq_walsh, phiOf_eq_walsh]
  ring

/-- `cross_n = (1 - σ_n σ_{n+1})/2` (restatement of the compiled character correlation). -/
theorem grammarCross_eq_walsh
    {n : ℕ} (hn : 2 ≤ n) :
    (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
      = (1 - grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1)) / 2 :=
  grammarCrossV2_eq_character_correlation hn

/-- **The `cross` channel is the exact square of the coboundary channel.**
`cross_n = (Δφ_n)²`.  This is the precise structural reason why the summation-by-parts
argument that discharges the coboundary coordinate (addendum §7) does *not* transfer to the
`Y = σ_n σ_{n+1}` Walsh coordinate: squaring destroys the telescoping cancellation. -/
theorem grammarCross_eq_coboundary_sq
    {n : ℕ} (hn : 2 ≤ n) :
    (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
      = (phiOf (n + 1) - phiOf n) ^ 2 := by
  rw [grammarCross_eq_walsh hn, phiOf_coboundary_eq_walsh]
  have hsq : grammarPrimeStateChi3 n ^ 2 = 1 := grammarPrimeStateChi3_sq hn
  have hsq' : grammarPrimeStateChi3 (n + 1) ^ 2 = 1 :=
    grammarPrimeStateChi3_sq (by omega)
  nlinarith [hsq, hsq']

/-- `I_{11} = (1 + σ_n)(1 + σ_{n+1})/4`. -/
theorem transform6_indicator_walsh_11
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau11 n
      = (1 + grammarPrimeStateChi3 n) * (1 + grammarPrimeStateChi3 (n + 1)) / 4 := by
  rw [grammarTransformIndicator_tau11_eq hn]
  unfold grammarPrimeStateChi3
  ring

/-- `I_{15} = (1 + σ_n)(1 - σ_{n+1})/4`. -/
theorem transform6_indicator_walsh_15
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      = (1 + grammarPrimeStateChi3 n) * (1 - grammarPrimeStateChi3 (n + 1)) / 4 := by
  rw [grammarTransformIndicator_tau15_eq hn]
  unfold grammarPrimeStateChi3
  ring

/-- `I_{51} = (1 - σ_n)(1 + σ_{n+1})/4`. -/
theorem transform6_indicator_walsh_51
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      = (1 - grammarPrimeStateChi3 n) * (1 + grammarPrimeStateChi3 (n + 1)) / 4 := by
  rw [grammarTransformIndicator_tau51_eq hn]
  unfold grammarPrimeStateChi3
  ring

/-- `I_{55} = (1 - σ_n)(1 - σ_{n+1})/4`. -/
theorem transform6_indicator_walsh_55
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau55 n
      = (1 - grammarPrimeStateChi3 n) * (1 - grammarPrimeStateChi3 (n + 1)) / 4 := by
  rw [grammarTransformIndicator_tau55_eq hn]
  unfold grammarPrimeStateChi3
  ring

/-! ## 3. Walsh coordinates of a sector state and the Walsh energy formula (addendum §6)

The four Walsh rows on `(τ11, τ15, τ51, τ55)` are
`(1,1,1,1)`, `(1,1,-1,-1)`, `(1,-1,-1,1)`, `(1,-1,1,-1)`.
The first three are the global channel `G`, the `σ_n` channel `H` and the `σ_n σ_{n+1}`
channel `Y`; the already canonical `sectorCoboundaryCoord` is `(H - D)/2` where `D` is the
fourth row, so `C = 0` is exactly `D = H`, which is what produces the `1/4, 1/2, 1/4`
weights. -/

/-- Walsh `σ_n` channel `H` of a sector state. -/
noncomputable def sectorWalshStateCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau11 + v Transform6.tau15 - v Transform6.tau51 - v Transform6.tau55

/-- Walsh `σ_n σ_{n+1}` channel `Y` of a sector state. -/
noncomputable def sectorWalshCrossCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau11 - v Transform6.tau15 - v Transform6.tau51 + v Transform6.tau55

/-- Auxiliary: the four-term expansion of a finite sum over `Transform6`. -/
theorem transform6_sum_expand {M : Type*} [AddCommMonoid M] (f : Transform6 → M) :
    ∑ τ : Transform6, f τ
      = f Transform6.tau11 + f Transform6.tau15
        + f Transform6.tau51 + f Transform6.tau55 := by
  rw [show (Finset.univ : Finset Transform6)
      = {Transform6.tau11, Transform6.tau15, Transform6.tau51, Transform6.tau55} by decide]
  simp [add_assoc]

/-- Auxiliary: real form of the squared complex norm. -/
private theorem norm_sq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_def, Complex.normSq_apply,
    Real.sq_sqrt (by nlinarith [sq_nonneg z.re, sq_nonneg z.im] :
      (0 : ℝ) ≤ z.re * z.re + z.im * z.im)]
  ring

/-- **Walsh reconstruction of a sector state with vanishing coboundary.**
`vρ = (1/4)(G + 2H + Y, G - Y, G - Y, G - 2H + Y)`, exactly the boxed form of the
addendum. -/
theorem sector_state_walsh_reconstruction_of_coboundary_zero
    {v : Transform6 → ℂ} (hcob : sectorCoboundaryCoord v = 0) :
    v Transform6.tau11
        = (sectorGlobalCoord v + 2 * sectorWalshStateCoord v + sectorWalshCrossCoord v) / 4
      ∧ v Transform6.tau15
        = (sectorGlobalCoord v - sectorWalshCrossCoord v) / 4
      ∧ v Transform6.tau51
        = (sectorGlobalCoord v - sectorWalshCrossCoord v) / 4
      ∧ v Transform6.tau55
        = (sectorGlobalCoord v - 2 * sectorWalshStateCoord v + sectorWalshCrossCoord v) / 4 := by
  have h15 : v Transform6.tau15 = v Transform6.tau51 :=
    sector_tau15_eq_tau51_of_coboundary_zero hcob
  unfold sectorGlobalCoord sectorWalshStateCoord sectorWalshCrossCoord
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h15] <;> ring

/-- **Walsh energy formula (addendum §6).**
`Q(vρ) = (1/4)|G|² + (1/2)|H|² + (1/4)|Y|²` once the coboundary coordinate vanishes. -/
theorem grammarResidueEnergy_walsh_formula_of_coboundary_zero
    {v : Transform6 → ℂ} (hcob : sectorCoboundaryCoord v = 0) :
    grammarResidueEnergy v
      = ‖sectorGlobalCoord v‖ ^ 2 / 4
        + ‖sectorWalshStateCoord v‖ ^ 2 / 2
        + ‖sectorWalshCrossCoord v‖ ^ 2 / 4 := by
  have h15 : v Transform6.tau15 = v Transform6.tau51 :=
    sector_tau15_eq_tau51_of_coboundary_zero hcob
  unfold grammarResidueEnergy sectorGlobalCoord sectorWalshStateCoord sectorWalshCrossCoord
  rw [transform6_sum_expand (fun τ => ‖v τ‖ ^ 2), h15]
  simp only [norm_sq_re_add_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-! ## 4. The genuine projected sector residue state `vρ` (addendum §6, §10)

The four components are the four *arithmetic sector residues* supplied by the canonical
`GrammarSectorMeromorphicFamilyAt` interface, renormalised by the exact Mellin factor
`-1/ρ` that separates the `-ζ'/ζ` principal part from the `theta` continuation.  The
`U`-dependence is the same zero-mode transport that already defines
`canonicalThetaZeroMode`; it is not an extra envelope.

The global-coordinate theorem below is *not* true by definition: it consumes
`F.residue_sum_eq_global`, i.e. the arithmetic fact that the four sector residues recompose
the global scale-four residue. -/

/-- Exact Mellin normalisation between the frozen `-ζ'/ζ` residue and the canonical `theta`
scale-four amplitude: the `theta` continuation carries the extra `1/s` factor. -/
theorem canonicalScaleFourThetaZeroAmplitude_eq_neg_explicit_div
    (ρ : ℂ) :
    canonicalScaleFourThetaZeroAmplitude ρ
      = -(explicitNonzeroScaleFourResidue ρ) / ρ := by
  unfold canonicalScaleFourThetaZeroAmplitude explicitNonzeroScaleFourResidue
  ring

/-- **The projected sector residue state.** -/
noncomputable def projectedGrammarResidueState
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) : Transform6 → ℂ :=
  grammarZeroModeState ρ (fun τ => -(grammarSectorResidue F τ) / ρ) U

/-- Finite four-term form of the sector residue recomposition. -/
theorem grammar_sector_residue_four_term_sum
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) :
    grammarSectorResidue F Transform6.tau11 + grammarSectorResidue F Transform6.tau15
        + grammarSectorResidue F Transform6.tau51 + grammarSectorResidue F Transform6.tau55
      = explicitNonzeroScaleFourResidue ρ := by
  have h := grammar_sector_residue_sum_eq_global_residue F
  rwa [transform6_sum_expand (fun τ => grammarSectorResidue F τ)] at h

/-- **Global coordinate of the projected state (addendum §6, first obligation).**
`sectorGlobalCoord (vρ U) = canonicalThetaZeroMode ρ U`. -/
theorem projectedGrammarResidueState_global
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) :
    sectorGlobalCoord (projectedGrammarResidueState F U)
      = canonicalThetaZeroMode ρ U := by
  have hsum := grammar_sector_residue_four_term_sum F
  unfold sectorGlobalCoord projectedGrammarResidueState grammarZeroModeState
    canonicalThetaZeroMode zeroMode
  rw [canonicalScaleFourThetaZeroAmplitude_eq_neg_explicit_div]
  linear_combination
    (-(Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ))) / ρ) * hsum

/-- The canonical theta zero mode never vanishes at a nontrivial zero. -/
theorem canonicalThetaZeroMode_ne_zero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (U : ℝ) :
    canonicalThetaZeroMode ρ U ≠ 0 := by
  unfold canonicalThetaZeroMode zeroMode
  exact mul_ne_zero (canonicalScaleFourThetaZeroAmplitude_ne_zero hρ)
    (Complex.exp_ne_zero _)

/-- The projected state is a genuine nonzero grammar state. -/
theorem projectedGrammarResidueState_ne_zero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) :
    projectedGrammarResidueState F U ≠ 0 := by
  intro hv
  have hglobal := projectedGrammarResidueState_global F U
  rw [hv] at hglobal
  simp only [sectorGlobalCoord, Pi.zero_apply, add_zero] at hglobal
  exact canonicalThetaZeroMode_ne_zero hρ U hglobal.symm

/-- Coercivity of the projected state, consuming the already compiled positivity. -/
theorem projectedGrammarResidueState_energy_pos
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) :
    0 < grammarResidueEnergy (projectedGrammarResidueState F U) :=
  grammarResidueEnergy_pos_of_globalCoord_ne_zero
    (by rw [projectedGrammarResidueState_global F U]
        exact canonicalThetaZeroMode_ne_zero hρ U)

/-- Coboundary transport: the residual coboundary of the projected state is the transported
coboundary of the four sector residues, so it vanishes exactly when the arithmetic
coboundary channel has no pole at `ρ`. -/
theorem projectedGrammarResidueState_coboundary_zero
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ)
    (hcob : sectorCoboundaryCoord (grammarSpectralResidue F) = 0) (U : ℝ) :
    sectorCoboundaryCoord (projectedGrammarResidueState F U) = 0 := by
  unfold sectorCoboundaryCoord projectedGrammarResidueState grammarZeroModeState
    grammarSpectralResidue at *
  linear_combination
    (-(Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ))) / ρ) * hcob

/-- Walsh energy of the projected state under a vanishing residual coboundary. -/
theorem projectedGrammarResidueState_walsh_energy
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ)
    (hcob : sectorCoboundaryCoord (grammarSpectralResidue F) = 0) (U : ℝ) :
    grammarResidueEnergy (projectedGrammarResidueState F U)
      = ‖canonicalThetaZeroMode ρ U‖ ^ 2 / 4
        + ‖sectorWalshStateCoord (projectedGrammarResidueState F U)‖ ^ 2 / 2
        + ‖sectorWalshCrossCoord (projectedGrammarResidueState F U)‖ ^ 2 / 4 := by
  rw [grammarResidueEnergy_walsh_formula_of_coboundary_zero
      (projectedGrammarResidueState_coboundary_zero F hcob U),
    projectedGrammarResidueState_global]

/-! ## 5. The real scale-four shift `S4 : U ↦ U + log 4` (addendum §10)

`projectedScaleFourShift` is the *induced* action of the true shift on the already
constructed trajectory.  It is never a universal finite operator on the grammar and never
`λρ • v`. -/

/-- Induced scale-four shift on the projected trajectory. -/
noncomputable def projectedScaleFourShift
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) : Transform6 → ℂ :=
  projectedGrammarResidueState F (U + Real.log 4)

/-- **Global scale-four eigenlaw, derived and not defined.** -/
theorem projectedGrammarResidueState_global_shift
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) :
    sectorGlobalCoord (projectedScaleFourShift F U)
      = (4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))
        * sectorGlobalCoord (projectedGrammarResidueState F U) := by
  unfold projectedScaleFourShift
  rw [projectedGrammarResidueState_global, projectedGrammarResidueState_global,
    canonicalThetaZeroMode_scale_four]

/-- Componentwise version: here the whole vector *does* satisfy the shift law, because each
component is the transported sector residue.  This is derived component by component from
`grammarZeroModeState_scale_four`; it is not postulated. -/
theorem projectedScaleFourShift_eq_smul
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (U : ℝ) :
    projectedScaleFourShift F U
      = fun τ => (4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ)) * projectedGrammarResidueState F U τ := by
  unfold projectedScaleFourShift projectedGrammarResidueState
  rw [grammarZeroModeState_scale_four]
  funext τ
  rw [exp_log_four_eigenvalue]

/-! ## 6. Iterated annular orbit and the terminal quantitative statement (addendum §12–13) -/

/-- Iterated scale-four law along the annular orbit `U + n log 4`. -/
theorem canonicalThetaZeroMode_scale_four_iterate
    (ρ : ℂ) (U : ℝ) : ∀ n : ℕ,
    canonicalThetaZeroMode ρ (U + n * Real.log 4)
      = ((4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))) ^ n * canonicalThetaZeroMode ρ U := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      have hstep :
          canonicalThetaZeroMode ρ (U + (k : ℝ) * Real.log 4 + Real.log 4)
            = (4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))
              * canonicalThetaZeroMode ρ (U + (k : ℝ) * Real.log 4) :=
        canonicalThetaZeroMode_scale_four ρ _
      rw [show (U + ((k + 1 : ℕ) : ℝ) * Real.log 4)
          = (U + (k : ℝ) * Real.log 4 + Real.log 4) by push_cast; ring, hstep, ih]
      ring

/-- **The single quantitative obligation of the lock (addendum §12).**
A polynomial accumulation bound for the *same* nonzero global Perron/P5 mode along the real
scale-four orbit. -/
def ProjectedAnnularScaleFourAccumulation (ρ : ℂ) (U : ℝ) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧
    ∀ n : ℕ,
      ‖canonicalThetaZeroMode ρ (U + n * Real.log 4)‖ ≤ C * ((n : ℝ) + 1) ^ d

/-- Exact norm of the annular orbit. -/
theorem norm_canonicalThetaZeroMode_orbit
    (ρ : ℂ) (U : ℝ) (n : ℕ) :
    ‖canonicalThetaZeroMode ρ (U + n * Real.log 4)‖
      = (‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U))
        * Real.exp ((ρ.re - 1 / 2) * Real.log 4) ^ n := by
  unfold canonicalThetaZeroMode
  rw [zeroMode_norm]
  rw [show (ρ.re - 1 / 2) * (U + (n : ℝ) * Real.log 4)
      = (ρ.re - 1 / 2) * U + (n : ℝ) * ((ρ.re - 1 / 2) * Real.log 4) by ring,
    Real.exp_add, ← Real.exp_nat_mul]
  ring

/-- Elementary terminal lemma: an exponential of base `> 1` cannot be dominated by a
polynomial. -/
theorem not_geometric_le_polynomial
    {K C q : ℝ} {d : ℕ} (hK : 0 < K) (hq : 1 < q)
    (hbound : ∀ n : ℕ, K * q ^ n ≤ C * ((n : ℝ) + 1) ^ d) : False := by
  have hqpos : (0 : ℝ) < q := lt_trans zero_lt_one hq
  have hratio : Filter.Tendsto
      (fun n : ℕ => C * (((n : ℝ) + 1) ^ d / q ^ n)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun m : ℕ => ((m : ℝ)) ^ d / q ^ m) Filter.atTop (nhds 0) :=
      (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d hq).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto
        (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ d / q ^ (n + 1)) Filter.atTop (nhds 0) :=
      h0.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := (h1.const_mul q).const_mul C
    simp only [mul_zero] at h2
    refine h2.congr (fun n => ?_)
    field_simp
    push_cast
    ring
  have hle : ∀ n : ℕ, K ≤ C * (((n : ℝ) + 1) ^ d / q ^ n) := by
    intro n
    have hqn : (0 : ℝ) < q ^ n := pow_pos hqpos n
    have := hbound n
    rw [mul_div_assoc']
    rw [le_div_iff₀ hqn]
    linarith [this]
  have hKle : K ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hratio hle
  linarith

/-- **Terminal spectral rigidity from the annular accumulation bound (addendum §13).** -/
theorem round26_grammar_spectral_scale_rigidity_of_annular_accumulation
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) {U : ℝ}
    (hacc : ProjectedAnnularScaleFourAccumulation ρ U) :
    ρ.re ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨C, d, hC, hbound⟩ := hacc
  set K : ℝ :=
    ‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) with hKdef
  have hKpos : 0 < K := by
    rw [hKdef]
    exact mul_pos (norm_pos_iff.mpr (canonicalScaleFourThetaZeroAmplitude_ne_zero hρ))
      (Real.exp_pos _)
  set q : ℝ := Real.exp ((ρ.re - 1 / 2) * Real.log 4) with hqdef
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hqgt : 1 < q := by
    have hpos : (0 : ℝ) < (ρ.re - 1 / 2) * Real.log 4 := by nlinarith
    have := Real.exp_lt_exp.mpr hpos
    rw [Real.exp_zero] at this
    rw [hqdef]
    exact this
  refine not_geometric_le_polynomial (K := K) (C := C) (q := q) (d := d) hKpos hqgt ?_
  intro n
  have := hbound n
  rwa [norm_canonicalThetaZeroMode_orbit ρ U n, ← hKdef, ← hqdef] at this

/-- Converse: the annular accumulation bound is *implied* by `Re ρ ≤ 1/2`. -/
theorem projected_annular_accumulation_of_re_le_half
    {ρ : ℂ} (hre : ρ.re ≤ 1 / 2) (U : ℝ) :
    ProjectedAnnularScaleFourAccumulation ρ U := by
  refine ⟨‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) + 1,
    0, by positivity, fun n => ?_⟩
  rw [norm_canonicalThetaZeroMode_orbit ρ U n]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hqle : Real.exp ((ρ.re - 1 / 2) * Real.log 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hqpos : 0 < Real.exp ((ρ.re - 1 / 2) * Real.log 4) := Real.exp_pos _
  have hpow : Real.exp ((ρ.re - 1 / 2) * Real.log 4) ^ n ≤ 1 :=
    pow_le_one₀ hqpos.le hqle
  have hKnonneg :
      0 ≤ ‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) := by
    positivity
  calc
    (‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U))
        * Real.exp ((ρ.re - 1 / 2) * Real.log 4) ^ n
        ≤ (‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U)) * 1 := by
          exact mul_le_mul_of_nonneg_left hpow hKnonneg
    _ ≤ (‖canonicalScaleFourThetaZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) + 1)
          * ((n : ℝ) + 1) ^ 0 := by
          simp only [pow_zero, mul_one]
          linarith

/-- **Exact obstruction statement.**  For every nontrivial zero and every base point, the
annular accumulation bound of addendum §12 is *logically equivalent* to the lock it is meant
to establish.  It is therefore not a reduction of the lock: it is the lock, restated on the
orbit of the canonical residue mode. -/
theorem projected_annular_accumulation_iff_re_le_half
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (U : ℝ) :
    ProjectedAnnularScaleFourAccumulation ρ U ↔ ρ.re ≤ 1 / 2 :=
  ⟨fun h => round26_grammar_spectral_scale_rigidity_of_annular_accumulation hρ h,
    fun h => projected_annular_accumulation_of_re_le_half h U⟩

/-! ## 7. Conditional Round 27 composition (addendum §15, steps 17–19)

The reflection mechanism `riemann_hypothesis_from_left_half_bound` is already compiled and
unconditional.  The chain below is therefore complete except for the single open
quantitative input. -/

theorem all_nontrivial_zeros_re_le_half_of_annular_accumulation
    (hacc : ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      ProjectedAnnularScaleFourAccumulation ρ 0) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re ≤ 1 / 2 := fun ρ hρ =>
  round26_grammar_spectral_scale_rigidity_of_annular_accumulation hρ (hacc ρ hρ)

theorem round27_all_zeros_on_critical_line_of_annular_accumulation
    (hacc : ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      ProjectedAnnularScaleFourAccumulation ρ 0) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 :=
  round27_from_left_half_bound
    (all_nontrivial_zeros_re_le_half_of_annular_accumulation hacc)

theorem riemann_hypothesis_of_annular_accumulation
    (hacc : ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      ProjectedAnnularScaleFourAccumulation ρ 0) :
    RiemannHypothesis :=
  riemann_hypothesis_from_left_half_bound
    (all_nontrivial_zeros_re_le_half_of_annular_accumulation hacc)

end RhGap

/-! ## Axiom audit -/

#print axioms RhGap.thetaScaleFourCellConstant_eq_neg_chebyshev_block
#print axioms RhGap.thetaScaleFourCellConstant_eq_neg_theta_block
#print axioms RhGap.thetaScaleFourCellConstant_eq_neg_sum_log_primes
#print axioms RhGap.scaleCellQuadraticForm_degenerate
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_cell_recomposed_annular_sum
#print axioms RhGap.thetaScaleFourMellinEnergy_eq_cell_recomposed_log_mass_sum
#print axioms RhGap.transform6_sum_expand
#print axioms RhGap.phiOf_eq_walsh
#print axioms RhGap.phiOf_coboundary_eq_walsh
#print axioms RhGap.grammarCross_eq_walsh
#print axioms RhGap.grammarCross_eq_coboundary_sq
#print axioms RhGap.transform6_indicator_walsh_11
#print axioms RhGap.transform6_indicator_walsh_15
#print axioms RhGap.transform6_indicator_walsh_51
#print axioms RhGap.transform6_indicator_walsh_55
#print axioms RhGap.sector_state_walsh_reconstruction_of_coboundary_zero
#print axioms RhGap.grammarResidueEnergy_walsh_formula_of_coboundary_zero
#print axioms RhGap.canonicalScaleFourThetaZeroAmplitude_eq_neg_explicit_div
#print axioms RhGap.grammar_sector_residue_four_term_sum
#print axioms RhGap.projectedGrammarResidueState_global
#print axioms RhGap.projectedGrammarResidueState_ne_zero
#print axioms RhGap.projectedGrammarResidueState_energy_pos
#print axioms RhGap.projectedGrammarResidueState_coboundary_zero
#print axioms RhGap.projectedGrammarResidueState_walsh_energy
#print axioms RhGap.projectedGrammarResidueState_global_shift
#print axioms RhGap.projectedScaleFourShift_eq_smul
#print axioms RhGap.canonicalThetaZeroMode_scale_four_iterate
#print axioms RhGap.norm_canonicalThetaZeroMode_orbit
#print axioms RhGap.not_geometric_le_polynomial
#print axioms RhGap.round26_grammar_spectral_scale_rigidity_of_annular_accumulation
#print axioms RhGap.projected_annular_accumulation_of_re_le_half
#print axioms RhGap.projected_annular_accumulation_iff_re_le_half
#print axioms RhGap.riemann_hypothesis_of_annular_accumulation
