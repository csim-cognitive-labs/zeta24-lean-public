/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeCompleteGrammarBridge
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences

/-!
# Tour 10S — audit d'axiomes du pont de grammaire complète

Ce module ne démontre rien. Il exécute `#print axioms` sur chaque théorème terminal du
pont complet entre l'histoire des zéros non triviaux et l'histoire des nombres premiers.

Résultat attendu pour CHAQUE ligne :

```text
propext, Classical.choice, Quot.sound
```

Aucun autre axiome n'est autorisé. `rh_claimed = false`.
-/

namespace RhGap

/-! ## Fondations : nombre de nombres premiers, positions, écarts -/

#print axioms zeros_prime_count_eq_prime_count
#print axioms zeros_prime_positions_eq_prime_positions
#print axioms zeros_prime_gaps_eq_prime_gaps
#print axioms round23_zero_prime_gap_reconstruction

/-! ## Transport universel -/

#print axioms zero_reconstructed_any_derived_object_eq
#print axioms zero_reconstructed_any_count_position_gap_object_eq

/-! ## Transitions -/

#print axioms zero_reconstructed_relations_eq
#print axioms zero_prime_transitions_eq_all_positions
#print axioms completeGrammarBlock_transitions_eq_pattern_relation

/-! ## Patterns -/

#print axioms zero_prime_pattern_object_eq_all_positions_all_lengths
#print axioms zero_prime_shape_eq_all_positions_all_lengths
#print axioms zero_prime_patternShape_eq
#print axioms completeGrammarBlock_pattern_eq_canonical

/-! ## Familles -/

#print axioms zero_prime_family_eq_all_positions_all_lengths
#print axioms completeGrammarBlock_family_is_the_canonical_family

/-! ## Entrées et sorties -/

#print axioms zero_prime_entry_eq
#print axioms zero_prime_exit_eq
#print axioms prime_completeGrammarBlock_entry_eq_blockEntryState
#print axioms prime_completeGrammarBlock_exit_eq_blockExitState
#print axioms zero_completeGrammarBlock_entry_eq_zeroReconstructedBlockEntryState
#print axioms zero_completeGrammarBlock_exit_eq_zeroReconstructedBlockExitState
#print axioms zero_prime_entry_exit_eq_at_every_occurrence

/-! ## Ordre -/

#print axioms zero_prime_transition_order_eq
#print axioms zero_prime_pattern_order_eq
#print axioms zero_prime_family_order_eq
#print axioms zero_prime_completeGrammar_positions_strictMono
#print axioms zero_prime_block_positions_strictMono

/-! ## Densité globale -/

#print axioms zero_prime_global_density_eq
#print axioms zero_prime_global_density_theta_eq
#print axioms prime_completeGrammarBlock_globalDensity_eq_rank
#print axioms prime_completeGrammarBlock_globalDensityTheta_eq_thetaM
#print axioms zero_completeGrammarBlock_globalDensityTheta_eq_zeroReconstructedTheta

/-! ## Objet de grammaire complète -/

#print axioms zero_completeGrammarBlock_eq_prime_completeGrammarBlock
#print axioms zero_prime_positions_eq_all_positions
#print axioms zero_prime_gaps_eq_all_positions

/-! ## Successions ordonnées finies -/

#print axioms zero_prime_transitionSuccession_eq
#print axioms zero_prime_familySuccession_eq
#print axioms zero_prime_patternSuccession_eq
#print axioms zero_prime_finite_ordered_succession_eq

/-! ## Positions d'apparition -/

#print axioms zero_prime_pattern_occurrence_set_eq
#print axioms zero_prime_pattern_occurrence_iff
#print axioms zero_prime_family_occurrence_set_eq
#print axioms zero_prime_family_occurrence_iff
#print axioms zero_prime_transition_occurrence_set_eq
#print axioms zero_prime_grammar_occurrence_set_eq
#print axioms zero_prime_pattern_occurrence_initial_segment_eq
#print axioms zero_prime_pattern_occurrence_count_eq
#print axioms zero_prime_pattern_occurrence_order_eq
#print axioms zero_prime_family_occurrence_initial_segment_eq
#print axioms zero_prime_family_occurrence_count_eq
#print axioms zero_prime_family_occurrence_order_eq

/-! ## Conservation des apparitions infiniment répétées -/

#print axioms zero_prime_pattern_infinite_occurrence_iff
#print axioms zero_prime_family_infinite_occurrence_iff
#print axioms zero_prime_grammar_infinite_occurrence_iff

/-! ## Théorèmes terminaux du pont -/

#print axioms zero_prime_complete_grammar_bridge
#print axioms zero_prime_complete_grammar_occurrence_bridge

end RhGap
