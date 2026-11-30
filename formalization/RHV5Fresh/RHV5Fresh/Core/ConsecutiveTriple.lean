/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.AuthenticContacts
import RHV3Lean.Objects.Triple

/-!
# RHV4 L0--L2: triplet supérieur authentique et géométrie propre

Le triplet conserve trois vrais membres supérieurs. Les deux passages sont
construits depuis le même champ médian, ce qui exclut par type tout passage
réflexif et rend `SAME_MIDDLE` définitionnel.

Correction de fidélité : ce module ne fabrique plus de « ownContacts » ou de
« authenticCell » depuis la paire analytique `k=0`. Les contacts authentiques
appartiennent à l'état propre de Tour du membre et sont consommés par la couche
de localisation lorsqu'un tel état est effectivement porté.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Trois vrais zéros supérieurs consécutifs dans l'ordre membre-sensible. -/
structure TAuthenticConsecutiveTriple where
  zMinus : TUpperNonTrivialZetaZero
  zMiddle : TUpperNonTrivialZetaZero
  zPlus : TUpperNonTrivialZetaZero
  minus_middle_consecutive :
    PZeroMembersConsecutive zMinus.1 zMiddle.1
  middle_plus_consecutive :
    PZeroMembersConsecutive zMiddle.1 zPlus.1

/-- Le passage gauche authentique du triplet. -/
def TAuthenticConsecutiveTriple.leftPassage
    (Q : TAuthenticConsecutiveTriple) : TZeroPassage :=
  ⟨Q.zMinus.1, Q.zMiddle.1, Q.minus_middle_consecutive⟩

/-- Le passage droit authentique du triplet. -/
def TAuthenticConsecutiveTriple.rightPassage
    (Q : TAuthenticConsecutiveTriple) : TZeroPassage :=
  ⟨Q.zMiddle.1, Q.zPlus.1, Q.middle_plus_consecutive⟩

/-- `SAME_MIDDLE`: les deux passages exposent littéralement le même membre. -/
theorem thm_rhv4_triple_sameMiddle (Q : TAuthenticConsecutiveTriple) :
    Q.leftPassage.zLaterMember = Q.rightPassage.zEarlierMember :=
  rfl

theorem thm_rhv4_triple_left_members_distinct
    (Q : TAuthenticConsecutiveTriple) : Q.zMinus ≠ Q.zMiddle := by
  intro h
  exact (thm_consecutive_members_distinct Q.minus_middle_consecutive)
    (congrArg Subtype.val h)

theorem thm_rhv4_triple_right_members_distinct
    (Q : TAuthenticConsecutiveTriple) : Q.zMiddle ≠ Q.zPlus := by
  intro h
  exact (thm_consecutive_members_distinct Q.middle_plus_consecutive)
    (congrArg Subtype.val h)

/-- Tour analytique complète du membre, sans sélection de l'état de contacts. -/
noncomputable def ownTower
    (z : TUpperNonTrivialZetaZero) : TRHV4TrueTower z :=
  trueTowerOf z

/-- `SAME_FIBER`: un membre appartient définitionnellement à sa fibre propre. -/
theorem thm_rhv4_member_mem_ownFiber
    (z : TUpperNonTrivialZetaZero) :
    z.1 ∈ sZeroHeightFiber (rZeroHeight z.1) :=
  rfl

/-- Les trois Tours analytiques complètes sont attachées exactement aux trois
membres du triplet. Aucun état de contact particulier n'est sélectionné ici. -/
noncomputable def TAuthenticConsecutiveTriple.ownGeometry
    (Q : TAuthenticConsecutiveTriple) :
    TRHV4TrueTower Q.zMinus ×
      TRHV4TrueTower Q.zMiddle × TRHV4TrueTower Q.zPlus :=
  ⟨trueTowerOf Q.zMinus, trueTowerOf Q.zMiddle, trueTowerOf Q.zPlus⟩

/-! Contrôle analytique uniquement : la paire `k=0` reste disponible sous un
nom qui interdit toute confusion avec les vrais contacts. -/
noncomputable def baseDiagnosticContacts
    (z : TUpperNonTrivialZetaZero) : TBaseContacts z :=
  baseContacts z

end RHV5Fresh
