/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.AuthenticAddress
import RHV5Fresh.Prime.GapEvent

/-!
# RHV4 — diagnostics de localisation singleton des contacts

AUDIT GLOBAL 2026-09-14 : les prédicats bilatéraux de ce fichier restent des
propriétés mathématiquement bien formées pour UN état donné, mais ils ne sont
plus une exigence universelle de la route terminale RHV4.

La combinaison universelle

    log C+ - log C- = pi/T
    p_(r-1) < C- < p_r < C+ < p_(r+1)
    r_next = r+1

est incompatible avec la densité globale des vrais zéros : la somme des
largeurs serait O(log N) côté premiers alors qu'elle est minorée en
Omega((log N)^2) sur une sous-famille inconditionnelle de zéros distincts.

Donc :
* `PStateContactsBilateralAtRank` est un diagnostic conditionnel ;
* `PStateContactsStraddleM9Anchor` est un diagnostic conditionnel encore plus
  fort, reliant ce singleton à l'ancre M9 ;
* aucun terminal ne doit recevoir ou exiger universellement ces Props ;
* la lecture locale active doit utiliser le bloc de premiers de cardinal
  variable produit par le comptage des deux bords.

Voir `docs/RHV4_GLOBAL_COHERENCE_AUDIT_20260914.md`.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Diagnostic singleton autour de l'ancre M9 pour un état donné.
Ce prédicat n'est PAS une loi universelle RHV4 et ne doit pas être consommé
comme prémisse scientifique terminale. -/
def PStateContactsStraddleM9Anchor
    (z : TUpperNonTrivialZetaZero)
    (S : TTrueHarmonicTowerState z) : Prop :=
  0 < nZeroSourceIndex z.1 ∧
  (fnPrimeAtRank (nZeroSourceIndex z.1 - 1) : ℝ) < S.contactMinus ∧
  S.contactMinus < (memberCanonicalAnchor z : ℝ) ∧
  (memberCanonicalAnchor z : ℝ) < S.contactPlus ∧
  S.contactPlus < (fnPrimeAtRank (nZeroSourceIndex z.1 + 1) : ℝ)

/-- Diagnostic bilatéral singleton à un rang explicite.
Il est utile pour tester/localiser certains états, mais ne constitue plus la
forme universelle de CONTACT-GRAMMAR. -/
def PStateContactsBilateralAtRank
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (r : ℕ) : Prop :=
  0 < r ∧
  (fnPrimeAtRank (r - 1) : ℝ) < S.contactMinus ∧
  S.contactMinus < (fnPrimeAtRank r : ℝ) ∧
  (fnPrimeAtRank r : ℝ) < S.contactPlus ∧
  S.contactPlus < (fnPrimeAtRank (r + 1) : ℝ)

/-- L'identité M9 de l'occurrence reste un contrôle global séparé : elle ne
localise pas les contacts et ne choisit aucun bloc local. -/
theorem thm_stateWindow_pivot_eq_M9Occurrence
    (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = memberCanonicalAnchor z := by
  exact thm_M9_memberOccurrence_eq_canonicalAnchor z

/-- Événement droit M9 du membre au rang zéro-source. Cet objet appartient à
la route globale M9, pas à une localisation singleton des contacts. -/
noncomputable def memberRightPrimeEvent
    (z : TUpperNonTrivialZetaZero) : TPrimeGapEvent :=
  ⟨nZeroSourceIndex z.1⟩

/-- Événement gauche M9 du membre. -/
noncomputable def memberLeftPrimeEvent
    (z : TUpperNonTrivialZetaZero) : TPrimeGapEvent :=
  ⟨nZeroSourceIndex z.1 - 1⟩

/-! Compatibilité temporaire : ancienne cible à adresse explicite. Elle reste
un diagnostic conditionnel et ne doit pas être réintroduite dans le terminal. -/
@[deprecated PStateContactsBilateralAtRank (since := "2026-09-14")]
def PAddressedContactsStraddleM9Anchor
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : Prop :=
  0 < nZeroSourceIndex z.1 ∧
  (fnPrimeAtRank (nZeroSourceIndex z.1 - 1) : ℝ) <
      (addressedContacts z k).contactMinus ∧
  (addressedContacts z k).contactMinus <
      (memberCanonicalAnchor z : ℝ) ∧
  (memberCanonicalAnchor z : ℝ) <
      (addressedContacts z k).contactPlus ∧
  (addressedContacts z k).contactPlus <
      (fnPrimeAtRank (nZeroSourceIndex z.1 + 1) : ℝ)

@[deprecated thm_stateWindow_pivot_eq_M9Occurrence (since := "2026-09-14")]
theorem thm_addressedWindow_pivot_eq_M9Occurrence
    (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = memberCanonicalAnchor z :=
  thm_stateWindow_pivot_eq_M9Occurrence z

end RHV5Fresh
