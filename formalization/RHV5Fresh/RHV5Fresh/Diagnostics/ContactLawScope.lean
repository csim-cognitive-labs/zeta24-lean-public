/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.TrueTowerState

/-!
# Portée des certificats de contacts

Contrôle seulement, jamais producteur de contacts authentiques.
Les champs actuels de `TTrueHarmonicTowerState` n'expriment pas l'appartenance
au véritable événement de Tour. On le vérifie sans aucune adresse discrète :
à partir de toute paire satisfaisant ces champs, on construit une autre paire
du même membre avec un contact inférieur strictement plus grand.

Cela ne réfute pas l'existence d'une paire authentique. Cela prouve que
l'unicité de cette paire ne découle pas des seuls champs actuellement encodés.
-/

namespace RHV5Fresh.Diagnostics
open RHV3Lean

/-- Transformation d'un certificat analytique ; aucun statut canonique. -/
noncomputable def nextContactLawState
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    TTrueHarmonicTowerState z where
  contactMinus := S.contactPlus
  contactPlus := Real.exp (Real.log S.contactPlus + Real.pi / rZeroHeight z.1)
  contactMinus_pos := S.contactPlus_pos
  contactPlus_pos := Real.exp_pos _
  ordered := by
    calc
      S.contactPlus = Real.exp (Real.log S.contactPlus) :=
        (Real.exp_log S.contactPlus_pos).symm
      _ < Real.exp (Real.log S.contactPlus + Real.pi / rZeroHeight z.1) :=
        Real.exp_lt_exp.mpr (lt_add_of_pos_right _ (div_pos Real.pi_pos z.2))
  consecutive_width := by rw [Real.log_exp]; ring
  tangent_law := by
    have hWidth := S.consecutive_width
    have hT : rZeroHeight z.1 ≠ 0 := ne_of_gt z.2
    have hAngle : rZeroHeight z.1 * Real.log S.contactPlus =
        rZeroHeight z.1 * Real.log S.contactMinus + Real.pi := by
      have h := (eq_div_iff hT).mp hWidth
      nlinarith
    rw [hAngle, Real.tan_add_pi]
    exact S.tangent_law

theorem thm_contactLaws_do_not_determine_state
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    ∃ W : TTrueHarmonicTowerState z, S.contactMinus < W.contactMinus :=
  ⟨nextContactLawState S, S.ordered⟩

theorem thm_contactLawState_not_subsingleton
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    ¬ Subsingleton (TTrueHarmonicTowerState z) := by
  intro h
  have heq : S = nextContactLawState S := h.elim _ _
  have hContact := congrArg TTrueHarmonicTowerState.contactMinus heq
  exact (ne_of_lt S.ordered) hContact

end RHV5Fresh.Diagnostics
