/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Tower.Incidences

/-! E376-B. The contact-height formula is an exact algebraic map.  The
first-order differential estimate is deliberately left numerical unless its
domain bounds are supplied; no unproved error guarantee is introduced. -/
namespace RHV6Fresh
open RHV3Lean

theorem contact_height_from_width (z : TrueZero) (k : ℤ) :
    rZeroHeight z.1 = Real.pi /
      (Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k)) := by
  have h := contactAt_consecutive_logWidth z k
  have hw : Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) ≠ 0 := by
    rw [h]
    exact ne_of_gt (div_pos Real.pi_pos z.2)
  apply (eq_div_iff hw).2
  rw [h]
  field_simp [ne_of_gt z.2]
  exact div_self (ne_of_gt z.2)

theorem contact_width_nonzero (z : TrueZero) (k : ℤ) :
    Real.log (contactPlusAt z k) - Real.log (contactMinusAt z k) ≠ 0 := by
  rw [contactAt_consecutive_logWidth]
  exact ne_of_gt (div_pos Real.pi_pos z.2)

#print axioms contact_height_from_width
#print axioms contact_width_nonzero
end RHV6Fresh
