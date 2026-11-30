/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CCorrectedTEmbedding

/-! # Axiom audit and contract checks — Round 25-G2C (M.47), Étape 4:
P5-orbit/corrected-`T` embedding -/

#print axioms RhGap.correctedTAtPrime_eq_p_sub_chebyshev
#print axioms RhGap.corrected_T_at_prime_orbit_rest_decomposition
#print axioms RhGap.orbitTContribution_eq_fromP5
#print axioms RhGap.corrected_T_at_prime_P5_orbit_rest_decomposition
#print axioms RhGap.zeroReconstructedCorrectedTAtPrime_eq_correctedTAtPrime
#print axioms RhGap.zero_reconstructed_corrected_T_orbit_rest_decomposition
#print axioms RhGap.correctedTAtPrime_eq_Tmode_add_boundaryCorrection
#print axioms RhGap.TChebyshevBoundaryCorrection_increment
#print axioms RhGap.correctedTAtPrime_increment
#print axioms RhGap.zeroReconstructedTChebyshevBoundaryCorrection_eq
#print axioms RhGap.zeroReconstructedCorrectedTAtPrime_eq_mode_add_correction
#print axioms RhGap.TChebyshevBoundaryCorrection_abs_le_log

namespace RhGap

/-- Anti-vacuity: `correctedTAtPrime` really depends on `Tmode`/`p`/`g`, not a constant —
its value at `m = 1` unfolds to the concrete arithmetic combination, not a fixed number. -/
example : correctedTAtPrime 1
    = Tmode 1 + ((g 0 : ℝ) - Real.log (p 0)) + (p 0 : ℝ) - Real.log (p 1) := rfl

/-- Contract example: the orbit/rest split at a concrete prime index really uses the
hypothesis `hzero`, `hm`, and both named contributions non-vacuously. -/
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    correctedTAtPrime 1
      = orbitTContribution hzero 1 + restTContribution hzero 1 :=
  corrected_T_at_prime_orbit_rest_decomposition hzero 1 le_rfl

/-- Contract example: the P5-projector embedding really instantiates
`orbitTContributionFromP5` with the same `ρ` as `hzero`, not a vacuous parameter. -/
example {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    correctedTAtPrime 1
      = orbitTContributionFromP5 ρ hzero 1 + restTContribution hzero 1 :=
  corrected_T_at_prime_P5_orbit_rest_decomposition hzero 1 le_rfl

/-- Anti-vacuity: the boundary correction really carries the `- log (p m)` dependence on
`m`, i.e. it is not a constant function of `m`. -/
example : TChebyshevBoundaryCorrection 1 ≠ TChebyshevBoundaryCorrection 5 := by
  unfold TChebyshevBoundaryCorrection
  have h1 : p 1 ≠ p 5 := (p_strictMono.injective).ne (by norm_num)
  have h2 : Real.log (p 1 : ℝ) ≠ Real.log (p 5 : ℝ) := by
    intro heq
    apply h1
    have hp1 : (0 : ℝ) < (p 1 : ℝ) := by
      have := two_le_p 1; exact_mod_cast (by omega : 0 < p 1)
    have hp5 : (0 : ℝ) < (p 5 : ℝ) := by
      have := two_le_p 5; exact_mod_cast (by omega : 0 < p 5)
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr hp1) (Set.mem_Ioi.mpr hp5) heq
  intro heq
  apply h2
  linarith [heq]

/-- Contract example: the quantitative bound really produces a finite explicit number at a
concrete index, not a vacuous `True`. -/
example : |TChebyshevBoundaryCorrection 10| ≤ |3 - Real.log 2| + Real.log (p 10) :=
  TChebyshevBoundaryCorrection_abs_le_log 10

end RhGap
