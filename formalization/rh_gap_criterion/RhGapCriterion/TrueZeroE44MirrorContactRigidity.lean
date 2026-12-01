/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.E44VonMangoldtGrammarBridge
import RhGapCriterion.TrueZeroQuartet

/-!
# True-zero E44 mirror contact rigidity

No synthetic OFF coordinate occurs in this module.

The core theorem says that one and the same E44 contact pair cannot satisfy the exact eliminated
contact law simultaneously for a genuine member beta and its mirror coordinate 1-beta unless
beta=1/2.  This is the contact-side rigidity needed by the 2026-08-27 reset.

It does not assert that prime grammar supplies the same contact pair; that is a distinct,
independent side of the proof.
-/

open Complex Real

noncomputable section

namespace RhGap

/-- Pure E44 rigidity: a positive-stage contact pair cannot decode both complementary radial
coordinates unless those coordinates coincide at the center. -/
theorem e44_same_contacts_for_mirror_force_half
    {L R beta : Real} {m : Nat}
    (hm : 1 ≤ m)
    (hbeta : beta ≠ 0)
    (hbetaStar : 1 - beta ≠ 0)
    (hDirect : E44EliminatedLaw L R m beta)
    (hMirror : E44EliminatedLaw L R m (1 - beta)) :
    beta = 1 / 2 := by
  unfold E44EliminatedLaw at hDirect hMirror
  have hEq :
      (m : Real) * Real.pi / beta
        = (m : Real) * Real.pi / (1 - beta) :=
    hDirect.symm.trans hMirror
  have hmpos : 0 < (m : Real) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hscalePos : 0 < (m : Real) * Real.pi :=
    mul_pos hmpos Real.pi_pos
  field_simp [hbeta, hbetaStar] at hEq
  nlinarith

/-- True-zero specialization.  The nonzero denominators are derived from zerohood of the member
and its genuine functional mirror, not injected as assumptions. -/
theorem trueZero_same_E44_contacts_force_critical
    (rho : {z : Complex // IsNontrivialZetaZero z})
    {L R : Real} {m : Nat}
    (hm : 1 ≤ m)
    (hDirect : E44EliminatedLaw L R m (rho : Complex).re)
    (hMirror : E44EliminatedLaw L R m (1 - (rho : Complex).re)) :
    (rho : Complex).re = 1 / 2 := by
  have hbetaPos : 0 < (rho : Complex).re :=
    (isNontrivialZetaZero_re_mem_Ioo rho.property).1
  have hbetaNe : (rho : Complex).re ≠ 0 := ne_of_gt hbetaPos
  have hmirrorPos : 0 < (reflectConjZero rho : Complex).re :=
    (isNontrivialZetaZero_re_mem_Ioo (reflectConjZero rho).property).1
  rw [reflectConjZero_re] at hmirrorPos
  have hmirrorNe : 1 - (rho : Complex).re ≠ 0 := ne_of_gt hmirrorPos
  exact e44_same_contacts_for_mirror_force_half hm hbetaNe hmirrorNe hDirect hMirror

/-- Therefore a genuine true zero assumed OFF cannot share one exact E44 contact pair with its
same-height mirror at the same positive stage. -/
theorem trueOffline_no_common_E44_contact_pair
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hoff : (rho : Complex).re ≠ 1 / 2)
    {L R : Real} {m : Nat}
    (hm : 1 ≤ m) :
    ¬ (E44EliminatedLaw L R m (rho : Complex).re
        ∧ E44EliminatedLaw L R m (1 - (rho : Complex).re)) := by
  rintro ⟨hDirect, hMirror⟩
  exact hoff (trueZero_same_E44_contacts_force_critical rho hm hDirect hMirror)

/-- Equivalent two-sided contact formulation for one true member: if prime/grammar assembly
independently supplies a common E44 contact pair for the member and mirror, criticality follows
immediately. -/
theorem critical_of_independent_common_E44_contact
    (rho : {z : Complex // IsNontrivialZetaZero z})
    {L R : Real} {m : Nat}
    (hm : 1 ≤ m)
    (hCommon : E44EliminatedLaw L R m (rho : Complex).re
      ∧ E44EliminatedLaw L R m (1 - (rho : Complex).re)) :
    (rho : Complex).re = 1 / 2 :=
  trueZero_same_E44_contacts_force_critical rho hm hCommon.1 hCommon.2

#print axioms RhGap.e44_same_contacts_for_mirror_force_half
#print axioms RhGap.trueZero_same_E44_contacts_force_critical
#print axioms RhGap.trueOffline_no_common_E44_contact_pair
#print axioms RhGap.critical_of_independent_common_E44_contact

end RhGap
