/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4GrammarVoiceRow

/-!
# Axiom audit for the grammar-voice row functional
-/

#print axioms RhGap.grammarWeight
#print axioms RhGap.grammarWeight_eq_family_signed
#print axioms RhGap.grammarWeight_mem_neg_one_zero_one
#print axioms RhGap.grammarVoiceStep
#print axioms RhGap.grammarVoiceRow
#print axioms RhGap.grammarVoiceRow_zero
#print axioms RhGap.grammarVoiceRow_succ
#print axioms RhGap.zeroPrimeStepContribution_conjugateMate
#print axioms RhGap.grammarVoiceStep_conjugateMate
#print axioms RhGap.grammarVoiceRow_conjugateMate
#print axioms RhGap.grammarVoiceRowFin
#print axioms RhGap.grammarVoiceRowPerm
#print axioms RhGap.grammarVoiceRowFin_eq_grammarVoiceRow
#print axioms RhGap.grammarVoiceRowPerm_id
#print axioms RhGap.perm_preserves_increment_multiset_sum
#print axioms RhGap.perm_preserves_weight_multiset_sum
#print axioms RhGap.grammarVoiceRow_swap_diff
#print axioms RhGap.grammarVoiceRow_swap_ne_of_weights_and_increments_ne
#print axioms RhGap.grammarVoiceRow_swap_eq_of_weights_eq_or_increments_eq
#print axioms RhGap.grammarWeight_two_zero
#print axioms RhGap.grammarWeight_two_one
#print axioms RhGap.grammarWeight_not_constant
#print axioms RhGap.grammarVoiceRow_summation_by_parts
#print axioms RhGap.grammarVoiceRow_boundary_only_of_constant_weight
