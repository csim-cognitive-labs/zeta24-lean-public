/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Tower.Incidences

/-! E370-B. La largeur logarithmique d'une cellule authentique donne la hauteur.
La formule tangentielle pour beta reste une reconstruction sous hypothèses de branche ;
aucun événement premier n'est introduit ici. -/
namespace RHV6Fresh
open RHV3Lean

theorem contact_width_positive (z : TrueZero) (k : ℤ) :
    0 < Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) := by
  rw [contactAt_consecutive_logWidth]
  exact div_pos Real.pi_pos z.2

theorem contact_height_inversion (z : TrueZero) (k : ℤ) :
    rZeroHeight z.1 = Real.pi /
      (Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k)) := by
  have h := contactAt_consecutive_logWidth z k
  have hwpos := contact_width_positive z k
  have hw : Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) ≠ 0 := ne_of_gt hwpos
  apply (eq_div_iff hw).2
  rw [h]
  field_simp [ne_of_gt z.2]
  exact div_self (ne_of_gt z.2)

#print axioms contact_height_inversion
#print axioms contact_width_positive
end RHV6Fresh
