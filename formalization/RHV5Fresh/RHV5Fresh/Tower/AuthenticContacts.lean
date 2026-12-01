/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.TowerOfTrueZero

/-!
# RHV4 L2 — contacts de Tour : contrôle analytique et état propre authentique

Correction de fidélité : les vrais contacts ne sont PAS produits en choisissant
d'abord une adresse entière.  Le maître sémantique O21--O31 donne d'abord au
membre son état propre de Tour, et cet état porte ses deux vrais contacts.
L'adresse interne n'est qu'une coordonnée de cet état lorsqu'on veut relire les
contacts dans la famille entière des incidences.

Ce fichier conserve deux surfaces distinctes :

* `baseContacts z` : contrôle analytique explicite sur les incidences `0,1` ;
  il vérifie T1/T2 mais n'est PAS l'état authentique du membre ;
* `contactMinusAt/contactPlusAt z k` : lecture de la Tour complète à une adresse
  explicite, utile pour les formules internes et le déplacement miroir.

La couche scientifique suivante doit travailler sur un
`TTrueHarmonicTowerState z` réellement porté par le membre, jamais sur
`baseContacts z` par défaut.  Aucun premier/rang/M9 n'est utilisé pour produire
cet état.
-/

namespace RHV5Fresh

open RHV3Lean

/-- État analytique de contrôle, correspondant aux incidences `0` et `1`. -/
abbrev TBaseContacts (z : TUpperNonTrivialZetaZero) :=
  TTrueHarmonicTowerState z

/-- La paire de contrôle `k=0`, indépendante de toute arithmétique première. -/
noncomputable def baseContacts
    (z : TUpperNonTrivialZetaZero) : TBaseContacts z :=
  betaTContactState z

@[simp]
theorem thm_baseContacts_eq_betaTContactState
    (z : TUpperNonTrivialZetaZero) :
    baseContacts z = betaTContactState z := rfl

/-- Contact gauche à une adresse entière explicite de la Tour complète. -/
noncomputable def contactMinusAt
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  (trueTowerOf z).incidence k

/-- Contact droit consécutif à la même adresse explicite. -/
noncomputable def contactPlusAt
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  (trueTowerOf z).incidence (k + 1)

/-- La paire de base est exactement la paire aux adresses `0` et `1`. -/
theorem thm_baseContactMinus_eq_incidence_zero
    (z : TUpperNonTrivialZetaZero) :
    (baseContacts z).contactMinus = contactMinusAt z 0 := by
  change (betaTContactState z).contactMinus = (trueTowerOf z).incidence 0
  simp [trueTowerOf, betaTContactState, rTowerIncidence,
    rTowerLogIncidence, rTowerPhase, rTowerHeight, rTowerRadialPosition]

/-- La paire de base est exactement la paire aux adresses `0` et `1`. -/
theorem thm_baseContactPlus_eq_incidence_one
    (z : TUpperNonTrivialZetaZero) :
    (baseContacts z).contactPlus = contactPlusAt z 0 := by
  change (betaTContactState z).contactPlus = (trueTowerOf z).incidence (0 + 1)
  simp [trueTowerOf, betaTContactState, rTowerIncidence,
    rTowerLogIncidence, rTowerPhase, rTowerHeight, rTowerRadialPosition]

/-- Toute paire explicite `k,k+1` a la largeur logarithmique interne `pi/T`. -/
theorem thm_contactAt_consecutive_logWidth
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) =
      Real.pi / rZeroHeight z.1 := by
  exact thm_trueTower_consecutive_width z k

/-- Les contacts explicites sont strictement ordonnés pour toute adresse. -/
theorem thm_contactAt_ordered
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    contactMinusAt z k < contactPlusAt z k := by
  exact thm_trueTower_incidence_strictOrder z (by omega)

/-- Les contacts explicites sont positifs. -/
theorem thm_contactMinusAt_positive
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    0 < contactMinusAt z k :=
  thm_trueTower_incidence_positive z k

/-- Les contacts explicites sont positifs. -/
theorem thm_contactPlusAt_positive
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    0 < contactPlusAt z k :=
  thm_trueTower_incidence_positive z (k + 1)

/-- Projection uniforme des deux vrais contacts d'un état propre déjà porté par
le membre.  C'est cette surface, et non une branche choisie depuis un entier,
qui correspond directement aux objets O29--O31 du maître sémantique. -/
noncomputable def stateContactMinus
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) : ℝ :=
  S.contactMinus

noncomputable def stateContactPlus
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) : ℝ :=
  S.contactPlus

/-- T1 vaut sur tout véritable état de Tour fourni à cette couche. -/
theorem thm_stateContacts_logWidth
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    Real.log (stateContactPlus S) - Real.log (stateContactMinus S) =
      Real.pi / rZeroHeight z.1 :=
  S.consecutive_width

/-- T2 vaut sur le même état, sans sélection de branche arithmétique. -/
theorem thm_stateContacts_tangentLaw
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    rZeroRadialPosition z.1 *
        Real.tan (rZeroHeight z.1 * Real.log (stateContactMinus S)) =
      rZeroHeight z.1 :=
  S.tangent_law

/-- L'état propre décode exactement son membre source. -/
theorem thm_stateContacts_decode_same_member
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    Complex.mk S.rDecodedRadialPosition S.rDecodedHeight = cZeroSupport z.1 :=
  S.thm_contacts_decode_same_member

/-!
## Coordonnée interne, pas producteur des contacts

Le maître mathématique utilise une adresse `k` pour écrire les incidences et
les déplacements. Cette adresse doit être comprise comme coordonnée de l'état
authentique déjà porté par le membre. Elle ne doit pas devenir un mécanisme de
sélection des contacts.

La formalisation doit donc établir, pour l'état authentique utilisé dans la
route terminale, son raccord aux incidences de `trueTowerOf z`. Cette obligation
est distincte de CONTACT-GRAMMAR et ne change pas la causalité :

    vrai membre -> état propre -> contacts -> comptage/grammaire

puis seulement, pour M3/OFF :

    même état propre -> coordonnée interne k -> incidence suivante k+1.
-/

/-! ## Compatibilité temporaire

Les anciens noms sont conservés comme aliases DÉPRÉCIÉS. Ils désignent la paire
de contrôle `k=0` et ne doivent apparaître dans aucun nouveau théorème de
localisation grammaticale ou terminale.
-/

@[deprecated baseContacts (since := "2026-09-14")]
abbrev TAuthenticContacts (z : TUpperNonTrivialZetaZero) := TBaseContacts z

@[deprecated baseContacts (since := "2026-09-14")]
noncomputable def authenticContacts
    (z : TUpperNonTrivialZetaZero) : TAuthenticContacts z :=
  baseContacts z

@[deprecated thm_baseContacts_eq_betaTContactState (since := "2026-09-14")]
theorem thm_authenticContacts_eq_betaTContactState
    (z : TUpperNonTrivialZetaZero) :
    authenticContacts z = betaTContactState z := rfl

theorem thm_authenticContactMinus_formula
    (z : TUpperNonTrivialZetaZero) :
    (authenticContacts z).contactMinus =
      Real.exp
        (Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) /
          rZeroHeight z.1) := rfl

theorem thm_authenticContactPlus_formula
    (z : TUpperNonTrivialZetaZero) :
    (authenticContacts z).contactPlus =
      Real.exp
        ((Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1) + Real.pi) /
          rZeroHeight z.1) := rfl

theorem thm_decodedHeight_eq_zeroHeight
    (z : TUpperNonTrivialZetaZero) :
    (authenticContacts z).rDecodedHeight = rZeroHeight z.1 :=
  TTrueHarmonicTowerState.thm_decodedHeight_eq_zeroHeight (authenticContacts z)

theorem thm_decodedRadialPosition_eq_zeroRadialPosition
    (z : TUpperNonTrivialZetaZero) :
    (authenticContacts z).rDecodedRadialPosition =
      rZeroRadialPosition z.1 :=
  TTrueHarmonicTowerState.thm_decodedRadialPosition_eq_zeroRadialPosition
    (authenticContacts z)

theorem thm_contacts_decode_same_member
    (z : TUpperNonTrivialZetaZero) :
    Complex.mk (authenticContacts z).rDecodedRadialPosition
        (authenticContacts z).rDecodedHeight =
      cZeroSupport z.1 :=
  TTrueHarmonicTowerState.thm_contacts_decode_same_member (authenticContacts z)

theorem thm_same_true_contacts_same_member
    {zLeft zRight : TUpperNonTrivialZetaZero}
    (hMinus : (authenticContacts zLeft).contactMinus =
      (authenticContacts zRight).contactMinus)
    (hPlus : (authenticContacts zLeft).contactPlus =
      (authenticContacts zRight).contactPlus) :
    zLeft = zRight :=
  TTrueHarmonicTowerState.thm_same_true_contacts_same_member
    (authenticContacts zLeft) (authenticContacts zRight) hMinus hPlus

end RHV5Fresh
