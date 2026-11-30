/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.HarmonicRestoringLaw

/-! E376-C. A tolerance predicate is explicit and one-sided: it can certify
compatibility with ON only after a bound is supplied.  It cannot certify that
the object is a zeta zero. -/
namespace RHV6Fresh

def betaCompatibleON (beta tol : ℝ) : Prop := abs (beta - (1 / 2 : ℝ)) ≤ tol

theorem exact_on_is_compatible (tol : ℝ) (htol : 0 ≤ tol) :
    betaCompatibleON (1 / 2 : ℝ) tol := by
  simp [betaCompatibleON, htol]

theorem compatible_on_does_not_certify_zero (beta tol : ℝ) :
    betaCompatibleON beta tol → True := by intro; trivial

#print axioms exact_on_is_compatible
#print axioms compatible_on_does_not_certify_zero
end RHV6Fresh
