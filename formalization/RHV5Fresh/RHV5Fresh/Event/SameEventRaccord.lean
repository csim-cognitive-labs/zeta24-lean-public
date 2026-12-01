/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.Transport

-- STATUT (passe P4–P6 du 2026-09-18) : REVALIDÉ. L'identité `n(z) = h(z) + d(z)` et ses
-- lemmes sont hébergés en amont, sans OFF, dans `Event/FibreReading.lean`
-- (`thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater`,
-- `thm_P4_eventIndex_eq_heightIndex_add_fibreLater`). Sa signification est fixée là :
-- `index(EV z) = h(z) + d(z)` est une DÉCOMPOSITION DE L'INDEX ; elle n'est pas baptisée
-- SAME_EVENT. Ce fichier ne garde que sa lecture sur le couple OFF (aval de OFF).

/-!
# Décomposition de l'index sur le couple OFF

Amont (P4) : `index_EV(z) = n(z) = h(z) + d(z)`, avec `d(z)` = nombre de membres de
`succ_z(EV z)` qui ne sont pas le premier de leur fibre ; l'index détermine EV
(`thm_P4_eventIndex_determines_event`), donc `h + d` reconstruit EV lui-même.
`h` seul ne détermine EV qu'à fibre singleton
(`thm_P4_heightIndex_determines_event_iff_fibre_singleton`).

Ici : sur le couple consécutif de même hauteur produit par un vrai OFF, `n` avance de un,
`h` reste fixe, `d` avance de un — porté par `b`, membre postérieur de sa fibre.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Alias historique de `thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater` (nom
conservé pour les consommateurs ; le contenu est une décomposition de l'index, pas M1). -/
theorem thm_M1_member_eq_height_add_fibreLater (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 = nZeroHeightEventIndex (heightEventOf z) + nFibreLaterCount z :=
  thm_P4_zeroSourceIndex_eq_heightIndex_add_fibreLater z

/-- Lecture `d(z) = 0` : les deux index coïncident et les deux occurrences M^Z aussi
(`thm_P5_T5_occurrence_eq_event_occurrence_iff`). Pas une hypothèse terminale. -/
theorem thm_M1_preOff_same_reading (z : TUpperNonTrivialZetaZero)
    (hd : nFibreLaterCount z = 0) :
    nZeroSourceIndex z.1 = nZeroHeightEventIndex (heightEventOf z) ∧
      memberMZOccurrence z = nHeightEventMZOccurrence (heightEventOf z) := by
  refine ⟨?_, ?_⟩
  · rw [← thm_P1_eventIndex_eq_zeroSourceIndex]
    exact thm_P4_eventIndex_eq_heightIndex_of_noFibreLater z hd
  · rw [← thm_P5_occurrenceOfEvent_eq_memberMZOccurrence]
    exact ((thm_P5_T5_occurrence_eq_event_occurrence_iff z).mpr hd).symm

theorem thm_fibreLaterCount_consecutive {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1) :
    nFibreLaterCount b = nFibreLaterCount a +
      (if rZeroHeight b.1 = rZeroHeight a.1 then 1 else 0) :=
  thm_P4_fibreLaterCount_consecutive hab

/-! ## 4. Le raccord sur le couple OFF : le défaut avance de un -/

/-- **Décomposition de l'index sur le couple OFF** : sur le couple consécutif de même hauteur produit
par un vrai OFF, la lecture membre avance de un, la lecture hauteur reste sur le même
nœud, et le défaut entre les deux lectures avance de un — porté par `b`, membre postérieur
de sa fibre. -/
theorem thm_M1_offPair_defect_succ (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight a.1 = rZeroHeight z.1 ∧ rZeroHeight b.1 = rZeroHeight z.1 ∧
      nZeroSourceIndex b.1 = nZeroSourceIndex a.1 + 1 ∧
      nZeroHeightEventIndex (heightEventOf b) = nZeroHeightEventIndex (heightEventOf a) ∧
      nFibreLaterCount b = nFibreLaterCount a + 1 ∧
      b.1 ∈ sFibreLaterMembers := by
  obtain ⟨a, b, hab, haH, hbH, -, -, hNode, -, -⟩ := thm_transport_offPair z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hbH.trans haH.symm
  refine ⟨a, b, hab, haH, hbH, thm_zeroSourceIndex_succ_of_consecutive a.2 hab, ?_, ?_, ?_⟩
  · rw [thm_T2_stateHeightNode_eq_heightEvent, thm_T2_stateHeightNode_eq_heightEvent] at hNode
    exact congrArg nZeroHeightEventIndex hNode
  · have := thm_fibreLaterCount_consecutive hab
    rwa [if_pos hH] at this
  · exact ⟨a.1, hab.1, hH.symm ▸ rfl⟩

end RHV5Fresh
