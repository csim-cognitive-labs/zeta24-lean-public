/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.AuthenticContacts
import RHV5Fresh.Global.M9Port

/-!
# RHV4 — adresse interne comme coordonnée d'un état propre

Correction de fidélité : l'adresse entière n'est PAS le producteur des vrais
contacts. Le maître sémantique donne d'abord au membre son état propre de Tour,
et cet état porte ses deux contacts. L'adresse est une coordonnée interne utile
pour relire cet état dans la famille d'incidences et pour exprimer M3/OFF.

Ce module fournit donc uniquement la géométrie à adresse explicite. Il ne crée
aucun sélecteur de branche depuis les premiers, M9, un rang ou un pivot.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Paire de contacts de Tour à une adresse explicite. Ce n'est pas, par elle-
même, une revendication d'authenticité du membre. -/
structure TAddressedContacts (z : TUpperNonTrivialZetaZero) where
  address : ℤ
  contactMinus : ℝ := contactMinusAt z address
  contactPlus : ℝ := contactPlusAt z address

noncomputable def addressedContacts
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : TAddressedContacts z where
  address := k

@[simp]
theorem thm_addressedContacts_minus
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (addressedContacts z k).contactMinus = contactMinusAt z k := rfl

@[simp]
theorem thm_addressedContacts_plus
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (addressedContacts z k).contactPlus = contactPlusAt z k := rfl

/-- Toute paire adressée est strictement ordonnée. -/
theorem thm_addressedContacts_ordered
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    (addressedContacts z k).contactMinus <
      (addressedContacts z k).contactPlus := by
  exact thm_contactAt_ordered z k

/-- Toute paire adressée conserve la largeur logarithmique `pi/T`. -/
theorem thm_addressedContacts_logWidth
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (addressedContacts z k).contactPlus -
        Real.log (addressedContacts z k).contactMinus =
      Real.pi / rZeroHeight z.1 := by
  exact thm_contactAt_consecutive_logWidth z k

/-- Adresse suivante DANS LA MÊME TOUR. C'est la lecture correcte de la
coordonnée `k -> k+1`; elle ne compare pas les adresses de deux Tours de deux
membres différents. -/
def nextTowerAddress (k : ℤ) : ℤ := k + 1

@[simp]
theorem thm_nextTowerAddress_eq (k : ℤ) :
    nextTowerAddress k = k + 1 := rfl

/-- Le déplacement interne entre deux incidences consécutives de la même Tour
est déjà produit et vaut `pi/T`. -/
theorem thm_addressedContacts_next_logDisplacement
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactMinusAt z (nextTowerAddress k)) -
        Real.log (contactMinusAt z k) =
      Real.pi / rZeroHeight z.1 := by
  simpa [nextTowerAddress, contactMinusAt] using
    thm_trueTower_consecutive_width z k

/-- M9 reste un contrôle séparé de l'histoire première ; il ne choisit aucune
coordonnée de Tour. -/
theorem thm_M9_anchor_independent_surface
    (z : TUpperNonTrivialZetaZero) :
    memberCanonicalAnchor z = fnPrimeAtRank (nZeroSourceIndex z.1) :=
  thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex z

/-!
La tâche de la couche de raccord n'est donc pas « trouver une adresse puis
fabriquer les contacts ». Elle est :

1. consommer l'état propre authentique déjà porté par le membre ;
2. prouver sa représentation dans la Tour complète par une coordonnée interne ;
3. utiliser cette coordonnée uniquement pour la prochaine incidence et les
   formules de déplacement.

CONTACT-GRAMMAR travaille sur les contacts de l'état propre, avant cette lecture
discrète. M3 relie ensuite le prochain événement grammatical à la prochaine
incidence de LA MÊME Tour.
-/

end RHV5Fresh
