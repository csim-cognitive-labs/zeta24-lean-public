/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Core.ConsecutiveTriple
import RHV5Fresh.Prime.GapEvent
import RHV5Fresh.Global.M9Port

/-!
# RHV4 L3--L5: M^Z=M avec fibre et progression zéro-source

Le rang est l'index zéro-source du membre gauche. Il n'entre jamais dans une
Tour. Les deux événements sont complets et le second est calculé comme le
successeur du premier. Les preuves relient ensuite ces événements aux deux
passages authentiques du même triplet. Ce module ne prétend pas encore
localiser ces occurrences dans les cellules issues des contacts propres.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Événement canonique porté par un passage supérieur authentique. -/
noncomputable def passagePrimeEvent
    (P : TZeroPassage) : TPrimeGapEvent :=
  ⟨nZeroSourceIndex P.zEarlierMember⟩

/-- Deux faits produits, sans surinterprétation : `M^Z=M` sur l'occurrence du
membre, et appartenance du membre à sa fibre propre. Ce type ne prétend pas
encore transporter la fibre à travers la localisation Tour/contact. -/
theorem thm_rhv4_MZ_eq_M_and_mem_ownFiber
    (z : TUpperNonTrivialZetaZero) :
    nMemberMZOccurrence z = nMemberCanonicalAnchor z ∧
      z.1 ∈ sZeroHeightFiber (rZeroHeight z.1) :=
  ⟨thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z, rfl⟩

theorem thm_rhv4_MZOccurrence_injective :
    Function.Injective nMemberMZOccurrence := by
  intro z₁ z₂ hOccurrence
  apply thm_zeroSourceIndex_injective
  apply thm_primeAtRank_injective
  simpa [nMemberCanonicalAnchor] using
    (calc
      nMemberCanonicalAnchor z₁ = nMemberMZOccurrence z₁ :=
        (thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z₁).symm
      _ = nMemberMZOccurrence z₂ := hOccurrence
      _ = nMemberCanonicalAnchor z₂ :=
        thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z₂)

theorem thm_rhv4_passageEvent_leftOccurrence
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember) :
    nMemberMZOccurrence ⟨P.zEarlierMember, hEarlierUpper⟩ =
      (passagePrimeEvent P).leftPrime := by
  exact (thm_memberMZOccurrence_eq_canonicalAnchor_unconditional
    ⟨P.zEarlierMember, hEarlierUpper⟩).trans rfl

theorem thm_rhv4_passageEvent_rightOccurrence
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    nMemberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
      (passagePrimeEvent P).rightPrime := by
  exact thm_memberMZOccurrence_succ_of_passage_unconditional
    P hEarlierUpper hLaterUpper

/-- Progression zéro-source minimale : son rang est produit depuis le membre
gauche. Elle n'est pas la correspondance locale Tour/contact encore requise. -/
structure TZeroSourceTwoEventProgression
    (Q : TAuthenticConsecutiveTriple) where
  rank : ℕ
  rank_eq_zeroSource : rank = nZeroSourceIndex Q.zMinus.1

noncomputable def zeroSourceTwoEventProgression
    (Q : TAuthenticConsecutiveTriple) :
    TZeroSourceTwoEventProgression Q :=
  ⟨nZeroSourceIndex Q.zMinus.1, rfl⟩

/-- `SAME_MEMBER`: les extrémités des deux passages sont exactement les trois
membres du triplet, sans substitution ni reconstruction. -/
theorem thm_rhv4_sameMember
    (Q : TAuthenticConsecutiveTriple) :
    Q.leftPassage.zEarlierMember = Q.zMinus.1 ∧
      Q.leftPassage.zLaterMember = Q.zMiddle.1 ∧
      Q.rightPassage.zEarlierMember = Q.zMiddle.1 ∧
      Q.rightPassage.zLaterMember = Q.zPlus.1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `SAME_FIBER`: chaque membre reste dans sa fibre propre. Il ne s'agit pas
d'une identification des fibres ou des occurrences de membres distincts. -/
theorem thm_rhv4_sameFiber
    (Q : TAuthenticConsecutiveTriple) :
    Q.zMinus.1 ∈ sZeroHeightFiber (rZeroHeight Q.zMinus.1) ∧
      Q.zMiddle.1 ∈ sZeroHeightFiber (rZeroHeight Q.zMiddle.1) ∧
      Q.zPlus.1 ∈ sZeroHeightFiber (rZeroHeight Q.zPlus.1) :=
  ⟨rfl, rfl, rfl⟩

def TZeroSourceTwoEventProgression.leftEvent
    {Q : TAuthenticConsecutiveTriple}
    (C : TZeroSourceTwoEventProgression Q) : TPrimeGapEvent :=
  ⟨C.rank⟩

def TZeroSourceTwoEventProgression.rightEvent
    {Q : TAuthenticConsecutiveTriple}
    (C : TZeroSourceTwoEventProgression Q) : TPrimeGapEvent :=
  C.leftEvent.next

theorem thm_zeroSource_twoPassages_twoAdjacentPrimeEvents
    (Q : TAuthenticConsecutiveTriple) :
    ∃ C : TZeroSourceTwoEventProgression Q,
      C.rightEvent = C.leftEvent.next := by
  exact ⟨zeroSourceTwoEventProgression Q, rfl⟩

theorem thm_rhv4_samePassage_left
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    C.leftEvent = passagePrimeEvent Q.leftPassage := by
  apply TPrimeGapEvent.ext
  exact C.rank_eq_zeroSource

theorem thm_rhv4_samePassage_right
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    C.rightEvent = passagePrimeEvent Q.rightPassage := by
  apply TPrimeGapEvent.ext
  change C.rank + 1 = nZeroSourceIndex Q.zMiddle.1
  rw [C.rank_eq_zeroSource]
  exact (thm_zeroSourceIndex_succ_of_passage
    Q.leftPassage Q.zMinus.2).symm

theorem thm_rhv4_sameMiddle_occurrence
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    nMemberMZOccurrence Q.zMiddle = C.leftEvent.rightPrime ∧
      nMemberMZOccurrence Q.zMiddle = C.rightEvent.leftPrime := by
  have hLeft := thm_rhv4_passageEvent_rightOccurrence
    Q.leftPassage Q.zMinus.2 Q.zMiddle.2
  rw [← thm_rhv4_samePassage_left Q C] at hLeft
  exact ⟨hLeft, hLeft.trans (thm_gapEvent_next_left_eq_current_right _).symm⟩

theorem thm_rhv4_sameHistory
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    C.leftEvent.rightPrime = C.rightEvent.leftPrime :=
  (thm_gapEvent_next_left_eq_current_right C.leftEvent).symm

theorem thm_rhv4_order
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    C.leftEvent.rank < C.rightEvent.rank := by
  simp [TZeroSourceTwoEventProgression.leftEvent,
    TZeroSourceTwoEventProgression.rightEvent, TPrimeGapEvent.next]

theorem thm_rhv4_neighborhood
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    C.rightEvent = C.leftEvent.next :=
  rfl

theorem thm_rhv4_twoGaps_positive
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    0 < C.leftEvent.rightPrime - C.leftEvent.leftPrime ∧
      0 < C.rightEvent.rightPrime - C.rightEvent.leftPrime :=
  ⟨thm_gapEvent_gap_positive _, thm_gapEvent_gap_positive _⟩

theorem thm_rhv4_twoEvents_noPrimeBetween
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    (∀ {p : ℕ}, Nat.Prime p →
      C.leftEvent.leftPrime < p → p < C.leftEvent.rightPrime → False) ∧
    (∀ {p : ℕ}, Nat.Prime p →
      C.rightEvent.leftPrime < p → p < C.rightEvent.rightPrime → False) :=
  ⟨fun hp hl hr => thm_gapEvent_noPrimeBetween C.leftEvent hp hl hr,
    fun hp hl hr => thm_gapEvent_noPrimeBetween C.rightEvent hp hl hr⟩

/-- La progression membre-sensible réellement produite par `M^Z=M`: chaque
membre du triplet garde sa propre occurrence. Les deux occurrences du milieu
coïncident uniquement parce que les deux passages partagent le même membre
`Q.zMiddle`; aucun membre de remplacement n'apparaît dans cet énoncé. -/
theorem thm_rhv4_twoPassages_memberSensitiveProgression
    (Q : TAuthenticConsecutiveTriple)
    (C : TZeroSourceTwoEventProgression Q) :
    nMemberMZOccurrence Q.zMinus = C.leftEvent.leftPrime ∧
      nMemberMZOccurrence Q.zMiddle = C.leftEvent.rightPrime ∧
      nMemberMZOccurrence Q.zMiddle = C.rightEvent.leftPrime ∧
      nMemberMZOccurrence Q.zPlus = C.rightEvent.rightPrime := by
  have hMinus := thm_rhv4_passageEvent_leftOccurrence
    Q.leftPassage Q.zMinus.2
  have hMiddleLeft := thm_rhv4_passageEvent_rightOccurrence
    Q.leftPassage Q.zMinus.2 Q.zMiddle.2
  have hMiddleRight := thm_rhv4_passageEvent_leftOccurrence
    Q.rightPassage Q.zMiddle.2
  have hPlus := thm_rhv4_passageEvent_rightOccurrence
    Q.rightPassage Q.zMiddle.2 Q.zPlus.2
  rw [← thm_rhv4_samePassage_left Q C] at hMinus hMiddleLeft
  rw [← thm_rhv4_samePassage_right Q C] at hMiddleRight hPlus
  exact ⟨hMinus, hMiddleLeft, hMiddleRight, hPlus⟩

/-- Deux membres distincts conservent des occurrences `M^Z` distinctes. Ce
théorème interdit explicitement de confondre "même histoire" avec "même
occurrence membre-sensible". -/
theorem thm_rhv4_distinctMembers_distinctMZOccurrences
    {z₁ z₂ : TUpperNonTrivialZetaZero} (hDistinct : z₁ ≠ z₂) :
    nMemberMZOccurrence z₁ ≠ nMemberMZOccurrence z₂ := by
  intro hOccurrence
  exact hDistinct (thm_rhv4_MZOccurrence_injective hOccurrence)

end RHV5Fresh
