/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.MirrorOrientation
import RHV5Fresh.Off.SameRungCounting

/-!
# Frontière exacte de la soudure des adresses de chaîne

Ce module teste uniquement la soudure proposée pour la paire OFF extraite :
`chainAddress b = chainAddress a`.

La définition récursive de `chainAddress` sélectionne pour le membre suivant
l'état de réception de la sortie du membre précédent. À même hauteur, cette
adresse avance strictement. La soudure demandée est donc incompatible avec la
chaîne déjà construite ; elle ne peut pas servir à fermer RH.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Deux membres consécutifs de même hauteur ne peuvent avoir la même adresse
de chaîne. Cette forme expose directement la contradiction attendue par
`thm_sameHeight_sameRung_contradicts_chain`. -/
theorem thm_sameHeight_chainAddress_ne {a b : TUpperNonTrivialZetaZero}
    (hab : PZeroMembersConsecutive a.1 b.1)
    (hH : rZeroHeight b.1 = rZeroHeight a.1) :
    chainAddress b ≠ chainAddress a := by
  intro hEq
  exact thm_sameHeight_sameRung_contradicts_chain hab hH hEq

/-- Forme globale : aucune paire consécutive de même hauteur ne réalise la
soudure proposée. -/
theorem thm_no_sameHeight_consecutive_chainAddress_weld :
    ¬ ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      chainAddress b = chainAddress a := by
  rintro ⟨a, b, hab, hH, hEq⟩
  exact thm_sameHeight_chainAddress_ne hab hH hEq

/-- La paire fournie par OFF possède bien l'orientation miroir à tout étage,
mais ses adresses de chaîne avancent strictement et sont distinctes. Cette
conjonction utilise directement `thm_offPair_reversed_sense`; la distinction
est certifiée par `thm_sameHeight_sameRung_contradicts_chain`. -/
theorem thm_offPair_chainAddress_weld_boundary
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧
      rZeroHeight b.1 = rZeroHeight a.1 ∧
      (∀ k : ℤ,
        contactMinusAt b k < contactMinusAt a k ∧
        contactPlusAt b k < contactPlusAt a k) ∧
      chainAddress a < chainAddress b ∧
      chainAddress b ≠ chainAddress a := by
  obtain ⟨a, b, hab, hH, _, hContacts, _, _, _⟩ :=
    thm_offPair_reversed_sense z hOff
  have hAdvance : chainAddress a < chainAddress b :=
    thm_sameHeight_chain_addressAdvance hab hH
  have hNe : chainAddress b ≠ chainAddress a :=
    thm_sameHeight_chainAddress_ne hab hH
  exact ⟨a, b, hab, hH, hContacts, hAdvance, hNe⟩

#print axioms thm_sameHeight_chainAddress_ne
#print axioms thm_no_sameHeight_consecutive_chainAddress_weld
#print axioms thm_offPair_chainAddress_weld_boundary

end RHV5Fresh
