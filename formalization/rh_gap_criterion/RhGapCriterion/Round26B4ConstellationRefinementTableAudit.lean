/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4ConstellationRefinementTable

/-!
# Axiom audit for the constellation refinement table
-/

#print axioms RhGap.heightConstellation
#print axioms RhGap.zeroPrimeStepContribution
#print axioms RhGap.constellationRefinementDomain
#print axioms RhGap.constellationRefinementEntry
#print axioms RhGap.heightConstellation_eq
#print axioms RhGap.mem_heightConstellation
#print axioms RhGap.heightConstellation_mono
#print axioms RhGap.refinementColumn_left_prime
#print axioms RhGap.refinementColumn_right_prime
#print axioms RhGap.refinementColumn_strictMono
#print axioms RhGap.refinementColumn_order
#print axioms RhGap.zeroPrimeStepContribution_eq_block_step
#print axioms RhGap.row_telescoping_zero
#print axioms RhGap.row_telescoping_one
#print axioms RhGap.row_telescoping
#print axioms RhGap.constellationRefinementDomain_succ
#print axioms RhGap.constellationRefinementDomain_mono_col
#print axioms RhGap.constellationRefinementEntry_indep
#print axioms RhGap.constellationRefinementDomain_mono_row
#print axioms RhGap.constellationRefinementDomain_height_restrict
#print axioms RhGap.double_refinement_commutes
#print axioms RhGap.double_refinement_union_le
#print axioms RhGap.collective_column_projection
#print axioms RhGap.collective_block_projection
#print axioms RhGap.collective_block_projection_columns
#print axioms RhGap.heightConstellation_sum_eq_canonical
#print axioms RhGap.heightConstellation_empty_of_nonpos
#print axioms RhGap.constellationRefinementDomain_zero
#print axioms RhGap.constellationRefinementDomain_empty_of_nonpos
#print axioms RhGap.conjugate_rows_distinct
#print axioms RhGap.row_total_is_boundary_only
#print axioms RhGap.entry_recovers_from_table
#print axioms RhGap.boundary_hyps_force_equal_blocks
#print axioms RhGap.no_distinct_same_boundary_blocks
#print axioms RhGap.nontrivialZeroResidueTerm_conj
#print axioms RhGap.collective_projection_conj_invariant
#print axioms RhGap.collective_projection_im_eq_zero
