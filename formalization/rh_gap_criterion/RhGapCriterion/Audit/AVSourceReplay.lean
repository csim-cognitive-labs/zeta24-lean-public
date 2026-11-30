/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26AUReflectedDefectEventuality

/-!
# Independent lower-source replay of the first AV load-bearing formula

This audit module deliberately imports `Round26AUReflectedDefectEventuality`, the immediate
lower source of AV, and does not import `Round26AVReflectedDifferenceClosedForm`, any AV alias,
or a descendant of AV.  It reconstructs the canonical coefficient and the exact complex closed
form directly from the Perron residue definition.

The later norm-square and eventual-monotonicity chain is recorded in the machine-readable audit
DAG.  It is not labelled replay-complete here: this module certifies only the first load-bearing
closed-form stage.
-/

open Complex Finset

noncomputable section

namespace RhGap.Audit.AVSourceReplay

/-- Fresh audit copy of the canonical row coefficient, defined from lower sources only. -/
noncomputable def auditedReflectedRowCoeff
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ :=
  -(RhGap.zetaZeroMultiplicity (rho : ℂ) : ℂ) /
    ((rho : ℂ) * ((rho : ℂ) + 1))

/-- Source replay of `nontrivialZeroResidueTerm_eq_coeff_mul_cpow`, without importing AV. -/
theorem replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow
    (x : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.nontrivialZeroResidueTerm x rho =
      auditedReflectedRowCoeff rho * (x : ℂ) ^ (rho : ℂ) := by
  unfold RhGap.nontrivialZeroResidueTerm auditedReflectedRowCoeff
  simp only [Perron.f]
  ring

/-- Fresh exact complex reflected-difference formula, reconstructed before any norm-square or
eventual monotonicity argument. -/
theorem replay_reflectedResidueDifference_complex_closedForm
    (x : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.reflectedResidueDifference rho x =
      auditedReflectedRowCoeff rho * (x : ℂ) ^ (rho : ℂ) -
        auditedReflectedRowCoeff (RhGap.reflectConjZero rho) *
          (x : ℂ) ^
            ((RhGap.reflectConjZero rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ) := by
  unfold RhGap.reflectedResidueDifference
  rw [replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow,
    replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow]

#print axioms RhGap.Audit.AVSourceReplay.replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow
#print axioms RhGap.Audit.AVSourceReplay.replay_reflectedResidueDifference_complex_closedForm

end RhGap.Audit.AVSourceReplay
