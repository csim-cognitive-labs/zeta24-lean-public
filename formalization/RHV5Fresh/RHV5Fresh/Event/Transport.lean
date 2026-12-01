/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.SameEvent
import RHV5Fresh.Event.OccurrenceReading
import RHV5Fresh.Tower.GrammarJump
import RHV5Fresh.Bridge.MemberSensitivePreOffWeld
import RHV5Fresh.Off.OffSameHeightPassage

-- STATUT (passe P4–P6 du 2026-09-18) : REVALIDÉ contre le socle P0–P6
-- (`Event/Foundation`, `Event/TowerReading`, `Event/FibreReading`, `Event/OccurrenceReading`).
-- T1/T2/T6 sont hébergés en amont ; ce fichier ne garde que les formes sur l'état de chaîne
-- (`chainState`), T3 (comptage), et le couple OFF (`thm_transport_offPair`, aval de OFF).

/-!
# S3 comme contrat de transport : composition des raccords pré-OFF

Aucun index n'est choisi comme événement. Les index historiques (`nZeroSourceIndex`,
`nZeroHeightEventIndex`, `countedPlace`) sont des **lectures** ; ce fichier compose les
constructions déjà compilées qui **transportent** l'identité de l'événement d'une couche à
l'autre, sur un même objet : un état propre `S : TTrueHarmonicTowerState z`.

Transports existants dans le corpus (tous sans hypothèse) :

| couche | transport | théorème | verdict P4–P6 |
|---|---|---|---|
| Z → Tour | `chainState z` : état de réception | `chainState` | état de EV |
| contacts → membre | les contacts décodent `(β,T)` | `thm_T1_…` (P3) | détermine EV |
| contacts → fibre | la largeur `π/T` décode `T` | `stateHeightNode` (P4) | observable de EV |
| contacts → M | place comptée `π(C⁺)`, ancre | `thm_T3_chain_contacts_to_M` | observable |
| membre → M^Z | Seam sur l'occurrence de l'état | `thm_T4_state_to_MZ` | occurrence de EV |
| fibre → M^Z | occurrence à l'index hauteur | `thm_T5_node_to_MZ` | lecture de `T`, = EV ssi `d=0` |

`thm_transport_consecutive` compose ces transports sur un couple consécutif ;
`thm_transport_offPair` les applique au couple consécutif de même hauteur produit par un
vrai zéro OFF, **sur le même état de chaîne du membre postérieur**, lu par les trois
transports (membre, nœud, comptage).
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## T1 / T2 / T6 — hébergés en amont (P3 : `Event/TowerReading.lean`, P4 :
`Event/FibreReading.lean`). Les noms historiques restent disponibles ici comme alias. -/

theorem thm_T1_state_transports_member {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    S.rDecodedRadialPosition = rZeroRadialPosition z.1 ∧
      S.rDecodedHeight = rZeroHeight z.1 :=
  thm_P3_T1_state_transports_member S

theorem thm_T1_decoded_member_injective {z w : TUpperNonTrivialZetaZero}
    (Sz : TTrueHarmonicTowerState z) (Sw : TTrueHarmonicTowerState w)
    (hR : Sw.rDecodedRadialPosition = Sz.rDecodedRadialPosition)
    (hH : Sw.rDecodedHeight = Sz.rDecodedHeight) : w = z :=
  thm_P3_T1_decoded_member_injective Sz Sw hR hH

/-! ## T2 sur l'état de chaîne — VERDICT P4 : T2 transporte l'observable `T` de EV, pas EV.
`stateHeightNode`, `thm_T2_stateHeightNode_eq_heightEvent`, `thm_T2_sameWidth_sameNode`,
`thm_T2_sameHeight_sameNode` : `Event/FibreReading.lean`. -/

/-- **Successeur du nœud au changement de hauteur.** Sur un couple consécutif dont la
hauteur change, l'index de hauteur `h` avance de un (P4,
`thm_P4_consecutive_height_dichotomy`). Ceci concerne l'index de hauteur `h`, lecture de
l'observable `T` ; le successeur de EV lui-même est `thm_P2_consecutive_event_succ`, qui
avance à **chaque** couple consécutif. -/
theorem thm_T2_consecutive_heightChange_node_succ {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight z.1 < rZeroHeight w.1) :
    nZeroHeightEventIndex (stateHeightNode (chainState w)) =
      nZeroHeightEventIndex (stateHeightNode (chainState z)) + 1 := by
  rw [thm_T2_stateHeightNode_eq_heightEvent, thm_T2_stateHeightNode_eq_heightEvent]
  rcases thm_P4_consecutive_height_dichotomy hc with ⟨_, h⟩ | ⟨hEq, _⟩
  · exact h
  · exact absurd hEq (ne_of_gt hH)

/-- Sur un couple consécutif, la lecture hauteur lit soit le nœud suivant (hauteur
change), soit le même nœud (même hauteur) ; EV avance toujours de un (P2). Forme sur
l'état de chaîne de `thm_P4_consecutive_height_dichotomy`. -/
theorem thm_T2_consecutive_node_dichotomy {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (rZeroHeight z.1 < rZeroHeight w.1 ∧
        nZeroHeightEventIndex (stateHeightNode (chainState w)) =
          nZeroHeightEventIndex (stateHeightNode (chainState z)) + 1) ∨
      (rZeroHeight w.1 = rZeroHeight z.1 ∧
        stateHeightNode (chainState w) = stateHeightNode (chainState z)) := by
  rcases thm_P4_consecutive_height_dichotomy hc with ⟨hLt, _⟩ | ⟨hEq, _⟩
  · exact Or.inl ⟨hLt, thm_T2_consecutive_heightChange_node_succ hc hLt⟩
  · exact Or.inr ⟨hEq, thm_T2_sameHeight_sameNode _ _ hEq⟩

/-! ## T3 — Tour/contacts → M : place comptée, écart engagé, ancre du suivant -/

theorem thm_T3_chain_contacts_to_M {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (engagedEvent (chainState z)).rightPrime = countingAnchor w ∧
      Nat.Prime (countingAnchor w) ∧
      (chainState z).contactPlus < (countingAnchor w : ℝ) ∧
      (countingAnchor w : ℝ) ≤ (chainState w).contactPlus ∧
      Nat.count Nat.Prime (countingAnchor w) = countedPlace (chainState z) :=
  ⟨thm_chain_engagedEvent_rightPrime hc, thm_countingAnchor_prime w, thm_chain_exit hc,
    (thm_chain_anchor_in_cell w).2, thm_chain_rank_succ hc⟩

/-! ## T4 — membre → M^Z : l'état porte l'occurrence Seam de son membre
(VERDICT P5 : c'est l'occurrence de EV, `occurrenceOfEvent (sCanonicalEvent z)`,
`thm_P5_occurrenceOfEvent_eq_memberMZOccurrence`). -/

theorem thm_T4_state_to_MZ {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    (grammarOccurrenceOfState S).terminalPrimePosition.val = memberMZOccurrence z ∧
      memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1) :=
  ⟨rfl, thm_S4_MZ_read z⟩

/-! ## T5 — fibre/nœud → M^Z : occurrence reconstruite **à l'index de hauteur** `h(z)`
(VERDICT P4/P5 : lecture dérivée de l'observable `T`, égale à l'occurrence de EV exactement
quand `d(z) = 0` — `thm_P5_T5_occurrence_eq_event_occurrence_iff`). Ce n'est pas, en
général, « le même événement » : ce théorème ne le prétend pas. -/

theorem thm_T5_node_to_MZ {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    nHeightEventMZOccurrence (stateHeightNode S) =
      fnPrimeAtRank (nZeroHeightEventIndex (stateHeightNode S)) :=
  thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional _

/-! ## Composition sur un couple consécutif : identité transportée couche par couche -/

theorem thm_transport_consecutive {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    -- Z : membre suivant
    nZeroSourceIndex w.1 = nZeroSourceIndex z.1 + 1 ∧
    -- Tour : l'état de chaîne de `w` reçoit la transition engagée par les contacts de `z`
    countingAnchor w = nextCountedAnchor (chainState z) ∧
    (engagedEvent (chainState z)).rightPrime = countingAnchor w ∧
    -- membre → M^Z : la même transition lue au successeur du Seam
    memberMZOccurrence w = fnPrimeAtRank (nZeroSourceIndex z.1 + 1) ∧
    memberMZOccurrence w ≠ memberMZOccurrence z ∧
    -- contacts → M : la place comptée avance
    countedPlace (chainState z) < countedPlace (chainState w) := by
  refine ⟨thm_S2_member_progression hc, thm_countingAnchor_of_consecutive hc,
    thm_chain_engagedEvent_rightPrime hc, thm_S4_MZ_progression hc, ?_,
    thm_chain_countedPlace_strictMono hc⟩
  intro hEq
  exact thm_consecutive_members_distinct hc
    (congrArg Subtype.val (thm_M9_memberOccurrence_injective hEq)).symm

/-! ## Le même état lu par les trois transports, sur le couple OFF de même hauteur -/

/-- Un vrai zéro OFF produit un couple consécutif `a, b` de sa fibre. Sur **le même état**
`chainState b` : le transport membre (T1 ∘ T4) lit `p_(n(a)+1)`, distinct de `Occ_MZ a` ;
le transport fibre (T2 ∘ T5) lit le nœud de `a`, même occurrence de nœud ; le transport
comptage (T3) avance strictement. -/
theorem thm_transport_offPair (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight a.1 = rZeroHeight z.1 ∧ rZeroHeight b.1 = rZeroHeight z.1 ∧
      -- T1 ∘ T4 sur `chainState b`
      (grammarOccurrenceOfState (chainState b)).terminalPrimePosition.val =
        fnPrimeAtRank (nZeroSourceIndex a.1 + 1) ∧
      memberMZOccurrence b ≠ memberMZOccurrence a ∧
      -- T2 ∘ T5 sur `chainState b`
      stateHeightNode (chainState b) = stateHeightNode (chainState a) ∧
      nHeightEventMZOccurrence (stateHeightNode (chainState b)) =
        nHeightEventMZOccurrence (stateHeightNode (chainState a)) ∧
      -- T3 sur `chainState a → chainState b`
      countedPlace (chainState a) < countedPlace (chainState b) := by
  obtain ⟨P, hEarlier, hLater⟩ :=
    thm_rhv4_off_exists_sameHeight_consecutivePassage ⟨z, hOff⟩
  have hPosA : 0 < rZeroHeight P.zEarlierMember := by rw [hEarlier]; exact z.2
  have hPosB : 0 < rZeroHeight P.zLaterMember := by rw [hLater]; exact z.2
  refine ⟨⟨P.zEarlierMember, hPosA⟩, ⟨P.zLaterMember, hPosB⟩, P.hConsecutive,
    hEarlier, hLater, ?_, ?_, ?_, ?_, ?_⟩
  · exact (thm_T4_state_to_MZ (chainState ⟨P.zLaterMember, hPosB⟩)).1.trans
      (thm_S4_MZ_progression (z := ⟨P.zEarlierMember, hPosA⟩) P.hConsecutive)
  · exact (thm_transport_consecutive (z := ⟨P.zEarlierMember, hPosA⟩)
      (w := ⟨P.zLaterMember, hPosB⟩) P.hConsecutive).2.2.2.2.1
  · exact thm_T2_sameHeight_sameNode _ _ (hLater.trans hEarlier.symm)
  · rw [thm_T2_sameHeight_sameNode (chainState ⟨P.zEarlierMember, hPosA⟩)
      (chainState ⟨P.zLaterMember, hPosB⟩) (hLater.trans hEarlier.symm)]
  · exact thm_chain_countedPlace_strictMono P.hConsecutive

/-! ## Mesure locale (non normative, non terminale) : égalité des deux lectures aux deux
membres du couple OFF ⇒ False

Les hypothèses `hM1a`, `hM1b` disent `Occ_MZ m = p_{h(m)}`, c'est-à-dire `d(m) = 0`
(`thm_P5_T5_occurrence_eq_event_occurrence_iff`). Ce théorème ne prétend pas que la
lecture hauteur soit EV : il mesure que « `d = 0` aux deux membres du couple OFF » est
contradictoire — cohérent avec `thm_M1_offPair_defect_succ` (`d(b) = d(a) + 1`). -/
theorem thm_transport_M1_pair_to_False {a b : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive a.1 b.1)
    (hH : rZeroHeight b.1 = rZeroHeight a.1)
    (hM1a : (grammarOccurrenceOfState (chainState a)).terminalPrimePosition.val =
      nHeightEventMZOccurrence (stateHeightNode (chainState a)))
    (hM1b : (grammarOccurrenceOfState (chainState b)).terminalPrimePosition.val =
      nHeightEventMZOccurrence (stateHeightNode (chainState b))) : False := by
  have hNe := (thm_transport_consecutive hc).2.2.2.2.1
  apply hNe
  change (grammarOccurrenceOfState (chainState b)).terminalPrimePosition.val =
    (grammarOccurrenceOfState (chainState a)).terminalPrimePosition.val
  rw [hM1a, hM1b, thm_T2_sameHeight_sameNode (chainState a) (chainState b) hH]

/-! ## T6 — Tour/fibre → lecture hauteur : hébergé en amont (`Event/FibreReading.lean` :
`thm_T6_node_determines_fibre`, `thm_T6_fibre_iff_node`, `thm_T6_height_rank_le_member_rank`).
VERDICT P4 : T6 transporte l'observable `T` dans les deux sens, rien d'autre. -/

/-- T6c — les deux lectures d'un même état sont deux rangs du **même** `M^Z`, le rang
hauteur ne dépassant pas l'index de EV (forme EV : `thm_P5_two_readings_same_MZ`). -/
theorem thm_T6_two_readings_same_MZ {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    (grammarOccurrenceOfState S).terminalPrimePosition.val =
        fnPrimeAtRank (nZeroSourceIndex z.1) ∧
      nHeightEventMZOccurrence (stateHeightNode S) =
        fnPrimeAtRank (nZeroHeightEventIndex (stateHeightNode S)) ∧
      nZeroHeightEventIndex (stateHeightNode S) ≤ nZeroSourceIndex z.1 := by
  refine ⟨(thm_T4_state_to_MZ S).1.trans (thm_T4_state_to_MZ S).2, thm_T5_node_to_MZ S, ?_⟩
  rw [thm_T2_stateHeightNode_eq_heightEvent]
  exact thm_T6_height_rank_le_member_rank z

end RHV5Fresh
