/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.PassageRoles
import RHV5Fresh.Prime.TwoSidedCorrespondence
import RHV5Fresh.Prime.ContactProgression

/-!
# L'objet arithmétique du passage et sa lecture OFF (A27)

Audit et raccordement du 2026-09-18 (A27). A26 a établi que l'état synchronisé et
l'état de réception de `w` sont deux états distincts ; leur identification n'est
**pas** la contradiction recherchée. La contradiction doit porter sur
**l'ordre / le rang / l'occurrence première du même passage**, jamais sur l'égalité
de deux cellules.

## Ce qui est déjà compilé (audit)

La chaîne membre → occurrence `M^Z` → `M^Z = M` → occurrence `M` → ordre premier
existe, hypothèse-libre, et n'est pas modifiée ici :

* `memberMZOccurrence z` (`Global/M9Port.lean`) — **intrinsèque** au membre : lue à
  son seul index zéro-source `nZeroSourceIndex z.1`, jamais sur une cellule ;
* `thm_M9_memberOccurrence_eq_canonicalAnchor` — **transport `M^Z = M`** :
  `memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1)` ;
* `thm_zeroSourceIndex_succ_of_consecutive` — sur un passage consécutif, l'index
  avance de un (intrinsèque au passage, aucune cellule) ;
* `passagePrimeEvent P = ⟨nZeroSourceIndex P.zEarlierMember⟩`
  (`Prime/TwoSidedCorrespondence.lean`) — l'événement `(p(n), p(n+1))` du passage,
  dont les deux bornes sont exactement les occurrences des deux membres
  (`thm_rhv4_passageEvent_leftOccurrence`, `thm_rhv4_passageEvent_rightOccurrence`).

Ce que l'audit exclut : aucun objet compilé n'identifie la place comptée d'un état
de Tour à l'index zéro-source (`y = n`) ; l'ancien raccord de cette forme n'est pas
réutilisé. `thm_chain_rank_ge_index` donne seulement `y ≥ n`. La fibre de hauteur
ne transporte que la hauteur (grammaire d'événements de hauteur, β-aveugle,
`thm_rhv4_betaChange_does_not_increment_primeEvent`), avec un index distinct
(`thm_sameHeight_passage_indices_diverge`) ; l'identification des deux index est la
loi de fibre, hors route (↔ RH).

## Ce que ce module construit (dérivé, sans prémisse)

1. `passageEvent hc` : l'objet arithmétique du passage consécutif `z → w`, avec
   ses deux occurrences et la direction canonique (rang `+1`, occurrence strictement
   croissante).
2. La **lecture Tour** de l'occurrence d'un membre, pour tout état `S` : dichotomie
   exacte `occ ≤ C⁺(S) ⇒ n < place(S)` / `C⁺(S) < occ ⇒ place(S) ≤ n`.
3. L'**image canonique** `canonicalState z` : l'unique cellule de la Tour de `z`
   contenant sa propre occurrence (intrinsèque au membre, aucune dépendance au
   prédécesseur ; c'est la réalisation par lecture de la cible RHV3
   `PMemberAnchorLandsInOwnCell`). Sa transition Tour coïncide avec la transition
   arithmétique du passage exactement quand l'occurrence du suivant est au-delà de
   `C⁺` (bloc singleton) ; sinon elle est strictement postérieure (bloc pluriel).
4. La **lecture OFF sur l'objet arithmétique** : à même hauteur et même barreau,
   la Tour de `z` engage l'événement du passage et la Tour de `w` lit sa propre
   occurrence sont **incompatibles** (`thm_sameHeight_passageEvent_residue`) ; donc
   la Tour de `w` lit son occurrence strictement au-dessus de tout barreau où `z`
   engage l'événement du passage (`thm_sameHeight_canonicalAddress_gt` dans le cas
   singleton). Direction canonique et géométrie OFF sont **compatibles** sur les
   images canoniques (`thm_sameHeight_canonical_compatible`).

Résidu exact (rien n'est posé) : la contradiction sur l'objet arithmétique exige
qu'un même barreau `k` porte à la fois l'engagement de l'événement du passage par
`z` et la lecture de l'occurrence de `w` ; cette conjonction est réfutée pour tout
`k` à même hauteur. Aucun contrat des maîtres ne fixe le barreau où un membre lit
sa propre occurrence (A5, A20 : tout `k` est habité).
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. L'objet arithmétique du passage consécutif -/

/-- Le passage réel entre deux membres consécutifs, sous la forme `TZeroPassage`. -/
def consecutivePassage {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) : TZeroPassage :=
  ⟨z.1, w.1, hc⟩

/-- **L'événement premier du passage** `z → w` : `(p(n), p(n+1))` avec
`n = nZeroSourceIndex z.1`. Intrinsèque au passage ; aucune Tour n'intervient. -/
noncomputable def passageEvent {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) : TPrimeGapEvent :=
  passagePrimeEvent (consecutivePassage hc)

theorem thm_passageEvent_rank {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (passageEvent hc).rank = nZeroSourceIndex z.1 := rfl

/-- Le premier gauche de l'événement du passage est l'occurrence `M^Z` du membre
d'entrée (transport `M^Z = M`). -/
theorem thm_passageEvent_leftPrime {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (passageEvent hc).leftPrime = memberMZOccurrence z :=
  (thm_rhv4_passageEvent_leftOccurrence (consecutivePassage hc) z.2).symm

/-- Le premier droit de l'événement du passage est l'occurrence `M^Z` du membre de
sortie (transport `M^Z = M` + succession zéro-source). -/
theorem thm_passageEvent_rightPrime {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (passageEvent hc).rightPrime = memberMZOccurrence w :=
  (thm_rhv4_passageEvent_rightOccurrence (consecutivePassage hc) z.2 w.2).symm

/-- Direction canonique : l'index zéro-source avance de un. -/
theorem thm_passage_index_succ {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    nZeroSourceIndex w.1 = nZeroSourceIndex z.1 + 1 :=
  thm_zeroSourceIndex_succ_of_consecutive z.2 hc

/-- Direction canonique : l'occurrence du suivant est le successeur premier de
l'occurrence du précédent. -/
theorem thm_passage_occurrence_succ {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    memberMZOccurrence w = fnPrimeSuccessor (nZeroSourceIndex z.1) :=
  thm_M9_memberOccurrence_succ_of_passage (consecutivePassage hc) z.2 w.2

/-- L'occurrence du membre est le premier de rang son index. -/
theorem thm_memberOccurrence_eq_primeAtRank (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = fnPrimeAtRank (nZeroSourceIndex z.1) := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
  rfl

/-- Direction canonique : l'occurrence croît strictement sur le passage. -/
theorem thm_passage_occurrence_lt {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    memberMZOccurrence z < memberMZOccurrence w := by
  rw [thm_passage_occurrence_succ hc, thm_memberOccurrence_eq_primeAtRank]
  exact thm_primeAtRank_lt_successor _

/-- L'événement du membre de sortie est le successeur de l'événement du passage. -/
theorem thm_passageEvent_next {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (passageEvent hc).next = memberGrammarRightEvent w := by
  apply TPrimeGapEvent.ext
  change nZeroSourceIndex z.1 + 1 = nZeroSourceIndex w.1
  exact (thm_passage_index_succ hc).symm

theorem thm_memberOccurrence_prime (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (memberMZOccurrence z) := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
  exact thm_M9_canonicalAnchor_isPrime z

theorem thm_memberOccurrence_pos (z : TUpperNonTrivialZetaZero) :
    (0 : ℝ) < memberMZOccurrence z := by
  exact_mod_cast (thm_memberOccurrence_prime z).pos

/-- Le rang (comptage) de l'occurrence est exactement l'index zéro-source. -/
theorem thm_memberOccurrence_count (z : TUpperNonTrivialZetaZero) :
    Nat.count Nat.Prime (memberMZOccurrence z) = nZeroSourceIndex z.1 := by
  rw [thm_memberOccurrence_eq_primeAtRank]
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _

/-! ## 2. Lecture Tour de l'occurrence d'un membre : dichotomie exacte -/

/-- Si l'occurrence du membre est atteinte par `C⁺(S)`, la place comptée dépasse
strictement l'index : l'écart engagé par `S` est au rang `≥ n`. -/
theorem thm_countedPlace_gt_index_of_occurrence_le {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (h : (memberMZOccurrence z : ℝ) ≤ S.contactPlus) :
    nZeroSourceIndex z.1 < countedPlace S := by
  rw [← thm_memberOccurrence_count z]
  exact thm_rank_lt_countedPlace_of_le S (thm_memberOccurrence_prime z) h

/-- Si `C⁺(S)` est sous l'occurrence du membre, la place comptée est au plus
l'index : l'écart engagé par `S` est strictement antérieur à l'événement du membre. -/
theorem thm_countedPlace_le_index_of_lt_occurrence {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (h : S.contactPlus < (memberMZOccurrence z : ℝ)) :
    countedPlace S ≤ nZeroSourceIndex z.1 := by
  rw [thm_countedPlace_eq_edgeRank, thm_edgeRank_le_iff_lt_primeAtRank S.contactPlus_pos.le,
    ← thm_memberOccurrence_eq_primeAtRank]
  exact h

/-- Dichotomie exacte : `n < place(S) ↔ occ ≤ C⁺(S)`. -/
theorem thm_index_lt_countedPlace_iff {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    nZeroSourceIndex z.1 < countedPlace S ↔ (memberMZOccurrence z : ℝ) ≤ S.contactPlus := by
  constructor
  · intro h
    by_contra hnot
    have := thm_countedPlace_le_index_of_lt_occurrence S (not_le.mp hnot)
    omega
  · exact thm_countedPlace_gt_index_of_occurrence_le S

/-- La place comptée vaut exactement `n + 1` — l'écart engagé par `S` **est**
l'événement du membre — ssi `p(n) ≤ C⁺(S) < p(n+1)`. -/
theorem thm_countedPlace_eq_index_succ_iff {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    countedPlace S = nZeroSourceIndex z.1 + 1 ↔
      (memberMZOccurrence z : ℝ) ≤ S.contactPlus ∧
        S.contactPlus < (fnPrimeSuccessor (nZeroSourceIndex z.1) : ℝ) := by
  have h1 := thm_index_lt_countedPlace_iff S
  have h2 : countedPlace S ≤ nZeroSourceIndex z.1 + 1 ↔
      S.contactPlus < (fnPrimeSuccessor (nZeroSourceIndex z.1) : ℝ) := by
    rw [thm_countedPlace_eq_edgeRank]
    exact thm_edgeRank_le_iff_lt_primeAtRank S.contactPlus_pos.le _
  constructor
  · intro h
    exact ⟨h1.mp (by omega), h2.mp (by omega)⟩
  · rintro ⟨ha, hb⟩
    have := h1.mpr ha
    have := h2.mpr hb
    omega

/-! ## 3. L'image canonique du membre dans sa propre Tour -/

/-- Adresse canonique : barreau de la Tour de `z` contenant l'occurrence `M^Z` de
`z` (`C⁻ < occ ≤ C⁺`). Intrinsèque au membre ; aucune dépendance au prédécesseur. -/
noncomputable def canonicalAddress (z : TUpperNonTrivialZetaZero) : ℤ :=
  countingAddress z (memberMZOccurrence z)

/-- Image canonique du membre : l'état de sa Tour lu au barreau canonique. C'est la
réalisation, par lecture, de la cible RHV3 `PMemberAnchorLandsInOwnCell`. -/
noncomputable def canonicalState (z : TUpperNonTrivialZetaZero) : TTrueHarmonicTowerState z :=
  countingState z (memberMZOccurrence z)

theorem thm_canonicalState_address (z : TUpperNonTrivialZetaZero) :
    stateAddress (canonicalState z) = canonicalAddress z :=
  thm_countingState_address z _

theorem thm_canonicalState_def (z : TUpperNonTrivialZetaZero) :
    canonicalState z = towerStateAt z (canonicalAddress z) := rfl

/-- L'occurrence du membre est dans sa cellule canonique. -/
theorem thm_canonicalState_contains_occurrence (z : TUpperNonTrivialZetaZero) :
    (canonicalState z).contactMinus < memberMZOccurrence z ∧
      (memberMZOccurrence z : ℝ) ≤ (canonicalState z).contactPlus :=
  thm_countingCell_contains z _ (thm_memberOccurrence_pos z)

/-- La place comptée de l'image canonique dépasse strictement l'index. -/
theorem thm_canonicalState_countedPlace_gt_index (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 < countedPlace (canonicalState z) :=
  thm_countedPlace_gt_index_of_occurrence_le _ (thm_canonicalState_contains_occurrence z).2

/-- L'écart engagé par l'image canonique est au rang `≥ n` : au plus tôt,
l'événement du membre lui-même. -/
theorem thm_canonicalState_engagedEvent_rank_ge (z : TUpperNonTrivialZetaZero) :
    nZeroSourceIndex z.1 ≤ (engagedEvent (canonicalState z)).rank := by
  have := thm_canonicalState_countedPlace_gt_index z
  unfold engagedEvent; simp only
  omega

/-- L'occurrence d'un barreau quelconque : tout barreau qui atteint l'occurrence est
au-dessus (ou égal) du barreau canonique. -/
theorem thm_canonicalAddress_le_of_occurrence_le (z : TUpperNonTrivialZetaZero) (k : ℤ)
    (h : (memberMZOccurrence z : ℝ) ≤ contactPlusAt z k) :
    canonicalAddress z ≤ k := by
  by_contra hnot
  have hlt : k < canonicalAddress z := not_le.mp hnot
  have h1 : contactPlusAt z k < contactPlusAt z (canonicalAddress z) :=
    thm_trueTower_incidence_strictOrder z (by omega)
  have h2 : (canonicalState z).contactMinus < memberMZOccurrence z :=
    (thm_canonicalState_contains_occurrence z).1
  -- `C⁻(canonique) = C⁺` du barreau précédent ; `C⁺(k) ≤ C⁻(canonique) < occ`.
  have h3 : contactPlusAt z k ≤ (canonicalState z).contactMinus := by
    change contactPlusAt z k ≤ contactMinusAt z (canonicalAddress z)
    unfold contactPlusAt contactMinusAt
    rcases lt_or_eq_of_le (show k + 1 ≤ canonicalAddress z by omega) with hh | hh
    · exact le_of_lt (thm_trueTower_incidence_strictOrder z hh)
    · rw [hh]
  linarith

/-- Tout barreau dont `C⁺` est sous l'occurrence est strictement sous le barreau
canonique. -/
theorem thm_lt_canonicalAddress_of_contactPlus_lt (z : TUpperNonTrivialZetaZero) (k : ℤ)
    (h : contactPlusAt z k < memberMZOccurrence z) :
    k < canonicalAddress z := by
  by_contra hnot
  have hle : canonicalAddress z ≤ k := not_lt.mp hnot
  have h1 : contactPlusAt z (canonicalAddress z) ≤ contactPlusAt z k := thm_contactPlusAt_mono z hle
  have h2 : (memberMZOccurrence z : ℝ) ≤ contactPlusAt z (canonicalAddress z) :=
    (thm_canonicalState_contains_occurrence z).2
  linarith

/-! ## 4. Transition Tour de l'image canonique vs transition arithmétique du passage -/

/-- L'ancre suivante de l'image canonique de `z` est au moins l'occurrence de `w`. -/
theorem thm_canonical_nextAnchor_ge_occurrence {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    memberMZOccurrence w ≤ nextCountedAnchor (canonicalState z) := by
  rw [thm_passage_occurrence_succ hc]
  unfold nextCountedAnchor fnPrimeSuccessor
  apply thm_primeAtRank_strictMono.monotone
  exact thm_canonicalState_countedPlace_gt_index z

/-- **Cas singleton.** La transition Tour de l'image canonique de `z` est exactement
la transition arithmétique du passage ssi l'occurrence de `w` est au-delà de
`C⁺(canonique z)`. -/
theorem thm_canonical_transition_eq_iff {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    nextCountedAnchor (canonicalState z) = memberMZOccurrence w ↔
      (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) := by
  constructor
  · intro h
    rw [← h]
    exact thm_contactPlus_lt_nextCountedAnchor _
  · intro h
    exact le_antisymm (thm_nextCountedAnchor_minimal _ (thm_memberOccurrence_prime w) h)
      (thm_canonical_nextAnchor_ge_occurrence hc)

/-- Cas singleton : l'écart engagé par l'image canonique de `z` est l'événement du
passage. -/
theorem thm_canonical_engagedEvent_eq_passageEvent {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (h : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) :
    engagedEvent (canonicalState z) = passageEvent hc := by
  apply TPrimeGapEvent.ext
  change countedPlace (canonicalState z) - 1 = nZeroSourceIndex z.1
  have := (thm_countedPlace_eq_index_succ_iff (canonicalState z)).mpr
    ⟨(thm_canonicalState_contains_occurrence z).2,
      by rw [← thm_passage_occurrence_succ hc]; exact h⟩
  omega

/-- Cas singleton : la réception de la transition arithmétique du passage dans la
Tour de `w` **est** l'image canonique de `w`. -/
theorem thm_canonical_reception_eq_canonical {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (h : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) :
    receptionState (canonicalState z) w = canonicalState w := by
  change countingState w (nextCountedAnchor (canonicalState z) : ℝ) =
    countingState w (memberMZOccurrence w : ℝ)
  rw [(thm_canonical_transition_eq_iff hc).mpr h]

/-- Cas singleton : progression grammaticale de l'image canonique de `z` vers celle
de `w`. -/
theorem thm_canonical_progression_of_singleton {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (h : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) :
    PGrammaticalProgression (canonicalState z) (canonicalState w) := by
  rw [← thm_canonical_reception_eq_canonical hc h]
  exact thm_reception_progression _ w

/-- **Cas pluriel.** Si l'occurrence de `w` est déjà dans la cellule canonique de
`z`, l'écart engagé par cette cellule est strictement postérieur à l'événement du
passage : la transition Tour n'est pas la transition arithmétique du passage. -/
theorem thm_canonical_engagedEvent_later_of_plural {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (h : (memberMZOccurrence w : ℝ) ≤ (canonicalState z).contactPlus) :
    (passageEvent hc).rank < (engagedEvent (canonicalState z)).rank := by
  have h1 : nZeroSourceIndex w.1 < countedPlace (canonicalState z) := by
    rw [← thm_memberOccurrence_count w]
    exact thm_rank_lt_countedPlace_of_le _ (thm_memberOccurrence_prime w) h
  have h2 := thm_passage_index_succ hc
  rw [thm_passageEvent_rank]
  unfold engagedEvent; simp only
  omega

/-! ## 5. Lecture OFF sur l'objet arithmétique du passage -/

/-- **Transfert à même barreau.** À même hauteur, si la Tour de `w` lit son occurrence
au barreau `k`, la Tour de `z` au même barreau a déjà compté l'occurrence de `w` :
l'événement du passage est entièrement sous `C⁺(z, k)`. -/
theorem thm_sameHeight_sameRung_occurrence_transfer {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hw : (memberMZOccurrence w : ℝ) ≤ contactPlusAt w k) :
    (memberMZOccurrence w : ℝ) ≤ contactPlusAt z k :=
  le_trans hw (thm_sameHeight_contactPlus_lt hc.1 hH k).le

/-- **Résidu sur l'objet arithmétique.** À même hauteur, il n'existe aucun barreau `k`
où, simultanément, la Tour de `z` engage exactement l'événement du passage
(`place(z, k) = n + 1`) et la Tour de `w` lit sa propre occurrence
(`occ(w) ≤ C⁺(w, k)`). Théorème, pas hypothèse : la conjonction est réfutée. -/
theorem thm_sameHeight_passageEvent_residue {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hz : countedPlace (towerStateAt z k) = nZeroSourceIndex z.1 + 1)
    (hw : (memberMZOccurrence w : ℝ) ≤ contactPlusAt w k) : False := by
  have h1 := (thm_countedPlace_eq_index_succ_iff (towerStateAt z k)).mp hz
  have h2 := thm_sameHeight_sameRung_occurrence_transfer hc hH k hw
  rw [thm_passage_occurrence_succ hc] at h2
  have h3 : contactPlusAt z k < (fnPrimeSuccessor (nZeroSourceIndex z.1) : ℝ) := h1.2
  linarith

/-- Forme positive du résidu : à même hauteur, la Tour de `w` lit son occurrence
strictement au-dessus de tout barreau où `z` engage l'événement du passage. -/
theorem thm_sameHeight_occurrence_above_passageEvent {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    (hz : countedPlace (towerStateAt z k) = nZeroSourceIndex z.1 + 1) :
    k < canonicalAddress w := by
  apply thm_lt_canonicalAddress_of_contactPlus_lt
  by_contra hnot
  exact thm_sameHeight_passageEvent_residue hc hH k hz (not_lt.mp hnot)

/-- Cas singleton, à même hauteur : l'adresse canonique de `w` dépasse strictement
celle de `z`. La direction première du passage est respectée par les deux images
canoniques ; aucune contradiction. -/
theorem thm_sameHeight_canonicalAddress_gt {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (h : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ)) :
    canonicalAddress z < canonicalAddress w := by
  apply thm_sameHeight_occurrence_above_passageEvent hc hH
  rw [← thm_canonicalState_def]
  exact (thm_countedPlace_eq_index_succ_iff (canonicalState z)).mpr
    ⟨(thm_canonicalState_contains_occurrence z).2,
      by rw [← thm_passage_occurrence_succ hc]; exact h⟩

/-- **Compatibilité sur l'objet arithmétique.** À même hauteur, tout ce qui est
compilé tient ensemble : direction canonique (`occ(z) < occ(w)`, rang `+1`),
lecture OFF au barreau canonique de `z` (place de `w` ≤ place de `z`, aucune
progression), et image canonique de `w` strictement au-dessus dès que l'occurrence de
`w` est au-delà de `C⁺(canonique z)`. -/
theorem thm_sameHeight_canonical_compatible {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    memberMZOccurrence z < memberMZOccurrence w ∧
      (passageEvent hc).next = memberGrammarRightEvent w ∧
      countedPlace (syncState (canonicalState z) w) ≤ countedPlace (canonicalState z) ∧
      ¬ PGrammaticalProgression (canonicalState z) (syncState (canonicalState z) w) ∧
      ((canonicalState z).contactPlus < (memberMZOccurrence w : ℝ) →
        canonicalAddress z < canonicalAddress w ∧
          PGrammaticalProgression (canonicalState z) (canonicalState w)) :=
  ⟨thm_passage_occurrence_lt hc, thm_passageEvent_next hc,
    thm_sameHeight_sync_countedPlace_le _ hc.1 hH,
    thm_sameHeight_sync_noProgression _ hc.1 hH,
    fun h => ⟨thm_sameHeight_canonicalAddress_gt hc hH h,
      thm_canonical_progression_of_singleton hc h⟩⟩

end RHV5Fresh
