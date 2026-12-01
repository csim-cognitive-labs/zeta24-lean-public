/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.MemberSensitiveMZCorrespondence

/-!
# RHV4 — port de surface M9 membre-sensible

M9 est déjà démontré dans la chaîne historique autorisée :
* le canal zéro-source aux entiers est prouvé identique à `Chebyshev.psi` ;
* la grammaire reconstruite a les mêmes composantes que la grammaire première
  canonique (`Nat.Prime`, `fnPrimeAtRank`, `Nat.primeCounting`, gaps et
  successeur) ;
* l'occurrence d'un membre dans `M^Z` est son ancre canonique ;
* un passage authentique transporte cette occurrence au successeur premier.

Ce module crée la surface RHV4 unique consommée en aval. Il ne localise PAS les
contacts et n'identifie PAS une cellule de Tour à une occurrence M9.

NOTE DE PORTAGE : les corps scientifiques restent ceux du M9 historique autorisé
par le maître. Cette surface sera le seul point d'import historique pour M9 ; les
modules RHV4 aval ne doivent plus importer directement les objets M9 RHV3.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Occurrence membre-sensible reconstruite depuis la source des zéros. -/
noncomputable def memberMZOccurrence
    (z : TUpperNonTrivialZetaZero) : ℕ :=
  nMemberMZOccurrence z

/-- Occurrence canonique du même membre dans l'unique histoire première. -/
noncomputable def memberCanonicalAnchor
    (z : TUpperNonTrivialZetaZero) : ℕ :=
  nMemberCanonicalAnchor z

/-- M9, forme membre-sensible inconditionnelle. -/
theorem thm_M9_memberOccurrence_eq_canonicalAnchor
    (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = memberCanonicalAnchor z := by
  exact thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z

/-- L'ancre M9 est exactement le premier au rang zéro-source du même membre. -/
theorem thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex
    (z : TUpperNonTrivialZetaZero) :
    memberCanonicalAnchor z = fnPrimeAtRank (nZeroSourceIndex z.1) := by
  rfl

/-- L'ancre membre-sensible est un vrai premier. -/
theorem thm_M9_canonicalAnchor_isPrime
    (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (memberCanonicalAnchor z) := by
  exact thm_memberCanonicalAnchor_isPrime z

/-- Les composantes globales reconstruites par M9 sont les composantes de
l'unique grammaire première canonique. -/
theorem thm_M9_canonicalGrammar_components :
    (fnReconstructGrammar rPsiZeroChannel).isPrime = Nat.Prime ∧
      (fnReconstructGrammar rPsiZeroChannel).primeAt = fnPrimeAtRank ∧
      (fnReconstructGrammar rPsiZeroChannel).counting = Nat.primeCounting ∧
      (∀ nRank : ℕ,
        (fnReconstructGrammar rPsiZeroChannel).gapAt nRank = nPrimeGap nRank) ∧
      (∀ nRank : ℕ,
        (fnReconstructGrammar rPsiZeroChannel).primeAt (nRank + 1) =
          fnPrimeSuccessor nRank) := by
  exact thm_M9a_M9b_components_unconditional

/-- Sur un passage authentique supérieur, l'occurrence du membre de sortie est
le premier successeur de l'index zéro-source du membre d'entrée. -/
theorem thm_M9_memberOccurrence_succ_of_passage
    (P : TZeroPassage)
    (hEarlierUpper : 0 < rZeroHeight P.zEarlierMember)
    (hLaterUpper : 0 < rZeroHeight P.zLaterMember) :
    memberMZOccurrence ⟨P.zLaterMember, hLaterUpper⟩ =
      fnPrimeSuccessor (nZeroSourceIndex P.zEarlierMember) := by
  exact thm_memberMZOccurrence_succ_of_passage_unconditional
    P hEarlierUpper hLaterUpper

/-- Les occurrences M9 sont injectives sur les membres supérieurs. -/
theorem thm_M9_memberOccurrence_injective :
    Function.Injective memberMZOccurrence := by
  intro z₁ z₂ h
  apply thm_zeroSourceIndex_injective
  apply thm_primeAtRank_injective
  change nMemberCanonicalAnchor z₁ = nMemberCanonicalAnchor z₂
  calc
    nMemberCanonicalAnchor z₁ = nMemberMZOccurrence z₁ :=
      (thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z₁).symm
    _ = nMemberMZOccurrence z₂ := h
    _ = nMemberCanonicalAnchor z₂ :=
      thm_memberMZOccurrence_eq_canonicalAnchor_unconditional z₂

end RHV5Fresh
