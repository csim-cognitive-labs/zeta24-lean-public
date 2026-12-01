/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4OrderedConstellationView

/-!
# Axiom audit for the ordered constellation view
-/

#print axioms RhGap.zeroOrderKey
#print axioms RhGap.zeroOrderKey_injective
#print axioms RhGap.ZeroLe
#print axioms RhGap.positiveRepresentatives
#print axioms RhGap.orderedPositiveRepresentatives
#print axioms RhGap.mem_orderedPositiveRepresentatives
#print axioms RhGap.mem_orderedPositiveRepresentatives_iff_lt
#print axioms RhGap.orderedPositiveRepresentatives_pairwise_lt
#print axioms RhGap.orderedPositiveRepresentatives_pairwise_lt_human
#print axioms RhGap.orderedPositiveRepresentatives_nodup
#print axioms RhGap.orderedPositiveRepresentatives_toFinset
#print axioms RhGap.orderedPositiveRepresentatives_conjugate_distinct
#print axioms RhGap.heightConstellation_mem_ordered_or_conjugate
#print axioms RhGap.orderedPositiveRepresentatives_sum_eq
#print axioms RhGap.positiveRepresentatives_subset_heightConstellation
#print axioms RhGap.conjugateMate
#print axioms RhGap.conjugateMate_coe
#print axioms RhGap.conjugateMate_involutive
#print axioms RhGap.conjugateMate_injective
#print axioms RhGap.conjugateMate_ne_self
#print axioms RhGap.conjugateMate_im
#print axioms RhGap.conjugateMate_mem_heightConstellation
#print axioms RhGap.negativeRepresentatives
#print axioms RhGap.heightConstellation_disjoint_pos_neg
#print axioms RhGap.heightConstellation_eq_pos_union_neg
#print axioms RhGap.negativeRepresentatives_eq_image
#print axioms RhGap.heightConstellation_sum_eq_pair_sum
#print axioms RhGap.nontrivialZeroResidueTerm_conjugateMate
#print axioms RhGap.collective_projection_eq_two_re_over_positive
