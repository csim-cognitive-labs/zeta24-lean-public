/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Tower.AuthenticAddress

/-!
# RHV4 — internal Tower step only (NOT a grammar/event bond)

Historical versions of RHV4 used this file as a proposed bridge from the next
prime event to `k -> k+1 -> pi/T`.  That interpretation is withdrawn.

What remains true is purely internal to ONE Tower: consecutive internal
incidences have logarithmic width `pi/T`.  The grammatical bond between two
successive prime events is instead the variable prime gap carried by
`TPrimeGapEvent.gap`.

No theorem in this file may be used to identify a zero-passage event with a
fixed `pi/T` displacement.
-/

namespace RHV4Lean

open RHV3Lean

/-- Internal logarithmic step between two consecutive incidences of the SAME
Tower.  This is a contact/Tower geometry object, not a prime-event bond. -/
noncomputable def internalTowerLogStepAt
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  Real.log (contactMinusAt z (nextTowerAddress k)) -
    Real.log (contactMinusAt z k)

/-- Internal width identity only. -/
theorem thm_internalTowerLogStepAt_eq_width
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    internalTowerLogStepAt z k = Real.pi / rZeroHeight z.1 := by
  exact thm_addressedContacts_next_logDisplacement z k

/-- The next INTERNAL address of one Tour is `k+1`; no relation to the address
of a different zero member is asserted. -/
theorem thm_sameTower_nextAddress
    (k : ℤ) : nextTowerAddress k = k + 1 := rfl

/-! Compatibility names retained for old files.  Their semantic meaning is now
explicitly INTERNAL-TOWER only. -/

@[deprecated internalTowerLogStepAt (since := "2026-09-14")]
noncomputable def requiredTowerLogStepAt
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  internalTowerLogStepAt z k

@[deprecated thm_internalTowerLogStepAt_eq_width (since := "2026-09-14")]
theorem thm_requiredTowerLogStepAt_eq_fullStep
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    requiredTowerLogStepAt z k = Real.pi / rZeroHeight z.1 := by
  exact thm_internalTowerLogStepAt_eq_width z k

end RHV4Lean
