/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaSmoothedExplicitFormulaP4_6
import RhGapCriterion.ZetaP4_4Closure

/-!
# P4.6 axiom audit
-/

#print axioms RhGap.exists_admissible_heights_all_boundary_limits_with_tendsto
#print axioms RhGap.smoothedVonMangoldtSum_eq_fixed_left_boundary_limit
#print axioms RhGap.smoothed_riemann_explicit_formula

-- Required inherited terminal audits.
#print axioms RhGap.p4_4_quantitative_horizontal_control_complete
#print axioms RhGap.right_vertical_tails_tendsto_zero
#print axioms RhGap.trivial_zero_residue_series_summable
#print axioms RhGap.nontrivial_zero_residue_series_summable
#print axioms RhGap.nontrivial_zero_residue_series_symmetric_convergent
#print axioms RhGap.P4_4e.left_vertical_boundary_tendsto_zero
