/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.ZeroPrimeIntruderExclusion

/-!
# Tour 10U — audit des axiomes de la capture et de l'exclusion de l'intrus

Attendu pour chaque déclaration : `propext`, `Classical.choice`, `Quot.sound`
uniquement. Aucun `sorry`, aucun `admit`, aucun nouvel axiome.

Cet audit inclut délibérément le théorème de portée
`capture_defect_preservation_iff_critical_line` : la rupture du Tour 10U est un
théorème compilé, pas une remarque.
-/

namespace RhGap

-- §1 — audit d'indexation
#print axioms RhGap.zeroConstellationWindow_length
#print axioms RhGap.zeroConstellationWindow_length_of_le
#print axioms RhGap.zeroConstellationWindowHeights_length
#print axioms RhGap.zeroConstellationWindowGaps_length
#print axioms RhGap.zeroConstellationWindowGaps_length_of_le
#print axioms RhGap.zeroTransitionSuccession_length
#print axioms RhGap.zipWith_tail_getElem
#print axioms RhGap.zeroConstellationWindowGaps_getElem
#print axioms RhGap.prime_completeGrammarBlock_gaps_getElem
#print axioms RhGap.prime_completeGrammarBlock_positions_getElem

-- §1′ — identification des deux vues ordonnées
#print axioms RhGap.complexZeroOrderKey_val
#print axioms RhGap.zeroConstellationWindowHeights_canonical_full
#print axioms RhGap.zeroConstellationWindowGaps_canonical_full

-- §2 — le canal des zéros paramétré par la source
#print axioms RhGap.sourceZeroChannel_canonical
#print axioms RhGap.sourceSmoothedZeroFormula_canonical
#print axioms RhGap.sourceSmoothedZeroPrimitive_canonical
#print axioms RhGap.sourcePsiRecovered_canonical
#print axioms RhGap.sourcePiMangoldt_canonical
#print axioms RhGap.sourcePrimeCountReal_canonical
#print axioms RhGap.sourcePrimeCount_canonical
#print axioms RhGap.sourcePrimePosition_canonical
#print axioms RhGap.sourcePrimeGap_canonical

-- §3 — non-tautologie de l'encodeur
#print axioms RhGap.encodeZeroGrammar_congr_of_channel_eq
#print axioms RhGap.encodeZeroGrammar_reads_source

-- §4 — le théorème central de capture
#print axioms RhGap.encodeZeroGrammar_canonical_eq_prime_grammar
#print axioms RhGap.capture_compatible_with_MZ_eq_M
#print axioms RhGap.capture_compatible_with_prime_determined_zero_grammar
#print axioms RhGap.capture_encodes_canonical_prime_grammar

-- §5 — les projections conservées
#print axioms RhGap.capture_preserves_member_order
#print axioms RhGap.capture_preserves_window
#print axioms RhGap.capture_preserves_transitions
#print axioms RhGap.capture_preserves_transition_succession
#print axioms RhGap.capture_preserves_patterns
#print axioms RhGap.capture_preserves_shape
#print axioms RhGap.capture_preserves_pattern_order
#print axioms RhGap.capture_preserves_families
#print axioms RhGap.capture_preserves_family_order
#print axioms RhGap.capture_preserves_entry
#print axioms RhGap.capture_preserves_exit
#print axioms RhGap.capture_preserves_positions
#print axioms RhGap.capture_preserves_gaps
#print axioms RhGap.capture_preserves_occurrences

-- §6 — interdiction inconditionnelle du défaut côté premier
#print axioms RhGap.gnat_pos
#print axioms RhGap.gnat_no_defect
#print axioms RhGap.canonical_prime_grammar_has_no_captured_zero_gap_defect
#print axioms RhGap.capture_prime_side_has_no_defect

-- §7 — production inconditionnelle du défaut côté zéros
#print axioms RhGap.intruder_gives_captured_zero_gap_defect
#print axioms RhGap.critical_line_gives_no_captured_zero_gap_defect

-- §8 — les deux chaînes, et la portée exacte de la rupture
#print axioms RhGap.capture_defect_preservation_forbids_zero_gap
#print axioms RhGap.capture_defect_preservation_forces_critical_line
#print axioms RhGap.capture_defect_preservation_forces_critical_line_via_gap_positivity
#print axioms RhGap.captured_gaps_pos_iff_critical_line
#print axioms RhGap.capture_defect_preservation_iff_critical_line
#print axioms RhGap.capture_prime_side_is_intruder_insensitive

-- §9 — l'obstruction est universelle en l'encodeur
#print axioms RhGap.no_encoder_transports_the_defect
#print axioms RhGap.defect_transporting_encoder_breaks_capture

-- §10 — passage borné vers global
#print axioms RhGap.bounded_critical_line_gives_global
#print axioms RhGap.capture_defect_preservation_everywhere_gives_rh

end RhGap
