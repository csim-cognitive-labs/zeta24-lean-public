/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.PrimeDeterminedZeroRecovery

/-!
# Tour 10T — audit des axiomes de la grammaire des zéros déterminée par les premiers

Attendu pour chaque déclaration : `propext`, `Classical.choice`, `Quot.sound`
uniquement. Aucun `sorry`, aucun `admit`, aucun nouvel axiome.
-/

namespace RhGap

-- §1 — la source et les deux égalités de transport
#print axioms RhGap.primeDeterminedZeroMember_eq
#print axioms RhGap.primeDeterminedZeroMultiplicity_eq
#print axioms RhGap.primeDeterminedZeroSource_eq_canonical
#print axioms RhGap.prime_determined_any_zero_source_object_eq

-- §2 — l'équivalence canonique des membres et le transport de multiplicité
#print axioms RhGap.primeDeterminedZeroEquiv
#print axioms RhGap.primeDeterminedZeroEquiv_coe
#print axioms RhGap.primeDeterminedZeroMultiplicity_transport

-- §3 — la spécialisation canonique (non-vacuité)
#print axioms RhGap.zeroHeightFinset_canonical
#print axioms RhGap.zeroPositiveMembers_canonical
#print axioms RhGap.mem_zeroOrderedMembers_canonical
#print axioms RhGap.zeroOrderedMembers_canonical

-- §4 — les quatre transitions des zéros
#print axioms RhGap.zeroMemberState_eq_one_or_five
#print axioms RhGap.zeroMemberTransition_exactly_four
#print axioms RhGap.zeroMemberTransition_depends_on_both

-- §5 — le théorème central et ses projections
#print axioms RhGap.prime_determined_zero_complete_grammar_eq_canonical
#print axioms RhGap.prime_determined_zero_members_eq_canonical
#print axioms RhGap.prime_determined_zero_heights_eq_canonical
#print axioms RhGap.prime_determined_zero_multiplicities_eq_canonical
#print axioms RhGap.prime_determined_zero_symmetries_eq_canonical
#print axioms RhGap.prime_determined_zero_gaps_eq_canonical
#print axioms RhGap.prime_determined_zero_transitions_eq_canonical
#print axioms RhGap.prime_determined_zero_patterns_eq_canonical
#print axioms RhGap.prime_determined_zero_families_eq_canonical
#print axioms RhGap.prime_determined_zero_entry_eq_canonical
#print axioms RhGap.prime_determined_zero_exit_eq_canonical
#print axioms RhGap.prime_determined_zero_member_order_eq_canonical
#print axioms RhGap.prime_determined_zero_transition_order_eq_canonical
#print axioms RhGap.prime_determined_zero_pattern_order_eq_canonical
#print axioms RhGap.prime_determined_zero_family_order_eq_canonical
#print axioms RhGap.prime_determined_zero_global_density_eq_canonical

-- §6 — apparitions, successions, comptage global
#print axioms RhGap.prime_determined_zero_pattern_occurrence_eq
#print axioms RhGap.prime_determined_zero_family_occurrence_eq
#print axioms RhGap.prime_determined_zero_pattern_succession_eq
#print axioms RhGap.prime_determined_zero_family_succession_eq
#print axioms RhGap.prime_determined_zero_transition_succession_eq
#print axioms RhGap.prime_determined_zero_ordered_members_eq
#print axioms RhGap.prime_determined_zero_count_eq
#print axioms RhGap.zeroCountUpTo_canonical_mono
#print axioms RhGap.zeroCountUpTo_prime_determined_mono

-- §7 — le paquet terminal
#print axioms RhGap.prime_determined_zero_grammar_bridge

-- §8 — les applications à cinq et cent membres
#print axioms RhGap.prime_determined_first_five_zero_members_eq_canonical
#print axioms RhGap.prime_determined_first_five_zero_heights_eq_canonical
#print axioms RhGap.prime_determined_first_five_zero_grammar_eq_canonical
#print axioms RhGap.prime_determined_first_hundred_zero_members_eq_canonical
#print axioms RhGap.prime_determined_first_hundred_zero_heights_eq_canonical
#print axioms RhGap.prime_determined_first_hundred_zero_grammar_eq_canonical
#print axioms RhGap.prime_determined_zero_window_eq_canonical_any_length

end RhGap
