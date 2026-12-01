/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Prime.TwoSidedCorrespondence
import RHV5Fresh.Tower.AuthenticContactLocalization

/-!
# RHV4 — progression grammaticale déjà forcée par M9 sur les passages authentiques

Ce module ne prétend PAS que CONTACT-GRAMMAR est déjà produit sur les contacts de
Tour. Il matérialise la partie aval qui, elle, est déjà une conséquence kernel de
M9 et de la consécutivité authentique des zéros : le rang canonique du membre de
sortie est le successeur du rang canonique du membre d'entrée, et l'événement
droit du premier membre est exactement l'événement gauche du membre suivant.

Dès que CONTACT-GRAMMAR identifiera le rang localisé des contacts avec ce rang
zéro-source, ces théorèmes fermeront CONTACT-PROGRESSION et SAME-EVENT sans
nouvelle prémisse scientifique.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Rang grammatical canonique déjà porté par M9 pour un vrai membre supérieur. -/
noncomputable def memberGrammarRank
    (z : TUpperNonTrivialZetaZero) : ℕ :=
  nZeroSourceIndex z.1

/-- Événement droit associé au rang canonique du membre. -/
noncomputable def memberGrammarRightEvent
    (z : TUpperNonTrivialZetaZero) : TPrimeGapEvent :=
  ⟨memberGrammarRank z⟩

/-- Événement gauche associé au rang canonique du membre. -/
noncomputable def memberGrammarLeftEvent
    (z : TUpperNonTrivialZetaZero) : TPrimeGapEvent :=
  ⟨memberGrammarRank z - 1⟩

/-- Sur un passage authentique supérieur, M9 force déjà la succession exacte
    des rangs canoniques. Aucun contact, premier cible ou adresse de Tour n'est
    reçu en entrée. -/
theorem thm_memberGrammarRank_succ_of_passage
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    memberGrammarRank ⟨P.zLaterMember, hLaterUpper⟩ =
      memberGrammarRank ⟨P.zEarlierMember, hEarlierUpper⟩ + 1 := by
  exact thm_zeroSourceIndex_succ_of_passage P hEarlierUpper

/-- Lower bound version: M9 guarantees at least +1 in rank progression. -/
theorem thm_memberGrammarRank_succ_of_passage_lower_bound
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    memberGrammarRank ⟨P.zEarlierMember, hEarlierUpper⟩ + 1 ≤
      memberGrammarRank ⟨P.zLaterMember, hLaterUpper⟩ := by
  have h := thm_memberGrammarRank_succ_of_passage P hEarlierUpper hLaterUpper
  omega

/-- SAME-EVENT au niveau de l'histoire première canonique : l'événement droit
    du membre d'entrée est exactement l'événement gauche du membre de sortie. -/
theorem thm_memberGrammar_sameEvent_of_passage
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    memberGrammarRightEvent ⟨P.zEarlierMember, hEarlierUpper⟩ =
      memberGrammarLeftEvent ⟨P.zLaterMember, hLaterUpper⟩ := by
  apply TPrimeGapEvent.ext
  change nZeroSourceIndex P.zEarlierMember =
    nZeroSourceIndex P.zLaterMember - 1
  rw [thm_zeroSourceIndex_succ_of_passage P hEarlierUpper]
  omega

/-- La frontière droite du membre d'entrée est donc la frontière gauche du
    prochain événement complet de la même histoire première. -/
theorem thm_memberGrammar_sameEvent_boundary
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    (memberGrammarRightEvent ⟨P.zEarlierMember, hEarlierUpper⟩).rightPrime =
      (memberGrammarLeftEvent ⟨P.zLaterMember, hLaterUpper⟩).rightPrime := by
  rw [thm_memberGrammar_sameEvent_of_passage P hEarlierUpper hLaterUpper]

/-- Le même événement complet conserve aussi son premier gauche. -/
theorem thm_memberGrammar_sameEvent_leftBoundary
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    (memberGrammarRightEvent ⟨P.zEarlierMember, hEarlierUpper⟩).leftPrime =
      (memberGrammarLeftEvent ⟨P.zLaterMember, hLaterUpper⟩).leftPrime := by
  rw [thm_memberGrammar_sameEvent_of_passage P hEarlierUpper hLaterUpper]

end RHV5Fresh
