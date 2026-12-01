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
import RhGapCriterion.Round26EPTransformedZeroGrammar
import RhGapCriterion.TrueZeroQuartet

/-!
# True-zero tangent-contact geometry

This module puts the tangent formula back on the SAME genuine zeta-zero object used by the
prime/carrier spine.

The primitive coordinates are always

```text
beta  = Re rho
gamma = Im rho
```

and the contact equation is the user's exact formula

```text
beta * tan (gamma * log L) = gamma,
```

equivalently `beta = gamma / tan (gamma * log L)` when the denominator is nonzero.

A crucial type correction is made here. If `L_k` is one tangent contact, the stage-`m` right
endpoint is the contact `m` tangent periods later, `L_{k+m}`. The left endpoint is NOT rescaled
by `m`. Therefore

```text
log (R/L) = m*pi/gamma
```

and eliminating `gamma` gives

```text
Delta * tan (m*pi*log L/Delta) = m*pi/beta.
```

The older `E44EliminatedLaw` has no factor `m` inside `tan`; it is therefore retained only at
stage `m=1`, where the two laws coincide exactly.

No synthetic OFF point occurs below. No prime is assigned to a contact by rank. The final
cocycle theorem merely welds a true tangent contact and a genuine prime scale through the SAME
`towerCharacter(_,rho)`; it introduces no extra zero-prime matching hypothesis.
-/

open Real Complex

noncomputable section

namespace RhGap

noncomputable def tangentPhase (beta gamma : Real) : Real :=
  Real.arctan (gamma / beta)

noncomputable def tangentContact (beta gamma : Real) (k : Int) : Real :=
  Real.exp ((tangentPhase beta gamma + (k : Real) * Real.pi) / gamma)

noncomputable def tangentStageRight
    (beta gamma : Real) (k : Int) (m : Nat) : Real :=
  tangentContact beta gamma (k + (m : Int))

@[simp] theorem tangentContact_pos (beta gamma : Real) (k : Int) :
    0 < tangentContact beta gamma k := by
  unfold tangentContact
  positivity

@[simp] theorem tangentStageRight_pos (beta gamma : Real) (k : Int) (m : Nat) :
    0 < tangentStageRight beta gamma k m := by
  unfold tangentStageRight
  exact tangentContact_pos beta gamma _

theorem tangentContact_phase_exact
    {beta gamma : Real} (hgamma : gamma ≠ 0) (k : Int) :
    gamma * Real.log (tangentContact beta gamma k)
      = tangentPhase beta gamma + (k : Real) * Real.pi := by
  unfold tangentContact
  rw [Real.log_exp]
  field_simp [hgamma]

theorem tangentContact_equation
    {beta gamma : Real}
    (hbeta : beta ≠ 0) (hgamma : gamma ≠ 0) (k : Int) :
    beta * Real.tan (gamma * Real.log (tangentContact beta gamma k)) = gamma := by
  rw [tangentContact_phase_exact hgamma k, tangentPhase,
    Real.tan_add_int_mul_pi, Real.tan_arctan]
  field_simp [hbeta]

theorem beta_eq_gamma_div_tan_tangentContact
    {beta gamma : Real}
    (hbeta : beta ≠ 0) (hgamma : gamma ≠ 0) (k : Int) :
    beta = gamma / Real.tan (gamma * Real.log (tangentContact beta gamma k)) := by
  have hEq := tangentContact_equation hbeta hgamma k
  have htan : Real.tan (gamma * Real.log (tangentContact beta gamma k)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hEq
    exact hgamma hEq.symm
  apply (eq_div_iff htan).2
  exact hEq

theorem e44Delta_tangentStage
    {beta gamma : Real} (hgamma : gamma ≠ 0) (k : Int) (m : Nat) :
    e44Delta (tangentContact beta gamma k) (tangentStageRight beta gamma k m)
      = (m : Real) * Real.pi / gamma := by
  unfold e44Delta tangentStageRight tangentContact
  rw [← Real.exp_sub, Real.log_exp]
  push_cast
  field_simp [hgamma]
  ring

theorem e44RecoveredGamma_tangentStage
    {beta gamma : Real} (hgamma : gamma ≠ 0)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    e44RecoveredGamma
        (tangentContact beta gamma k) (tangentStageRight beta gamma k m) m
      = gamma := by
  rw [e44RecoveredGamma, e44Delta_tangentStage hgamma]
  have hm0Nat : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm0 : (m : Real) ≠ 0 := by exact_mod_cast hm0Nat
  have hpi : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
  have hscale : (m : Real) * Real.pi ≠ 0 := mul_ne_zero hm0 hpi
  field_simp [hscale, hgamma]

def E44TangentEliminatedLaw
    (L R : Real) (m : Nat) (beta : Real) : Prop :=
  e44Delta L R
      * Real.tan (((m : Real) * Real.pi * Real.log L) / e44Delta L R)
    = (m : Real) * Real.pi / beta

noncomputable def e44TangentRecoveredBeta
    (L R : Real) (m : Nat) : Real :=
  (m : Real) * Real.pi /
    (e44Delta L R
      * Real.tan (((m : Real) * Real.pi * Real.log L) / e44Delta L R))

noncomputable def e44TangentCriticalDefect
    (L R : Real) (m : Nat) : Real :=
  e44Delta L R
      * Real.tan (((m : Real) * Real.pi * Real.log L) / e44Delta L R)
    - 2 * (m : Real) * Real.pi

theorem e44TangentEliminatedLaw_of_contact_width
    {L R beta gamma : Real} {m : Nat}
    (hm : 1 ≤ m) (hbeta : beta ≠ 0) (hgamma : gamma ≠ 0)
    (hcontact : beta * Real.tan (gamma * Real.log L) = gamma)
    (hwidth : e44Delta L R = (m : Real) * Real.pi / gamma) :
    E44TangentEliminatedLaw L R m beta := by
  unfold E44TangentEliminatedLaw
  rw [hwidth]
  have hm0Nat : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm0 : (m : Real) ≠ 0 := by exact_mod_cast hm0Nat
  have hpi : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
  have hscale : (m : Real) * Real.pi ≠ 0 := mul_ne_zero hm0 hpi
  have harg :
      ((m : Real) * Real.pi * Real.log L) /
          (((m : Real) * Real.pi) / gamma)
        = gamma * Real.log L := by
    field_simp [hscale, hgamma]
  rw [harg]
  have htan : Real.tan (gamma * Real.log L) = gamma / beta := by
    apply (eq_div_iff hbeta).2
    simpa [mul_comm] using hcontact
  rw [htan]
  field_simp [hbeta, hgamma, hscale]

theorem tangentStage_satisfies_E44TangentEliminatedLaw
    {beta gamma : Real}
    (hbeta : beta ≠ 0) (hgamma : gamma ≠ 0)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    E44TangentEliminatedLaw
      (tangentContact beta gamma k) (tangentStageRight beta gamma k m) m beta := by
  apply e44TangentEliminatedLaw_of_contact_width hm hbeta hgamma
  · exact tangentContact_equation hbeta hgamma k
  · exact e44Delta_tangentStage hgamma k m

theorem e44TangentRecoveredBeta_eq
    {L R beta : Real} {m : Nat}
    (hm : 1 ≤ m) (hbeta : beta ≠ 0)
    (hLaw : E44TangentEliminatedLaw L R m beta) :
    e44TangentRecoveredBeta L R m = beta := by
  unfold e44TangentRecoveredBeta E44TangentEliminatedLaw at *
  rw [hLaw]
  have hm0Nat : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm0 : (m : Real) ≠ 0 := by exact_mod_cast hm0Nat
  have hpi : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
  have hscale : (m : Real) * Real.pi ≠ 0 := mul_ne_zero hm0 hpi
  field_simp [hscale, hbeta]

theorem e44TangentCriticalDefect_eq_radial
    {L R beta : Real} {m : Nat}
    (hLaw : E44TangentEliminatedLaw L R m beta) :
    e44TangentCriticalDefect L R m = e44RadialDefectFromBeta m beta := by
  unfold e44TangentCriticalDefect E44TangentEliminatedLaw at *
  unfold e44RadialDefectFromBeta
  rw [hLaw]
  ring

theorem E44TangentEliminatedLaw_stage_one_iff
    {L R beta : Real} :
    E44TangentEliminatedLaw L R 1 beta ↔ E44EliminatedLaw L R 1 beta := by
  simp [E44TangentEliminatedLaw, E44EliminatedLaw]

theorem e44TangentRecoveredBeta_stage_one
    (L R : Real) :
    e44TangentRecoveredBeta L R 1 = e44RecoveredBeta L R 1 := by
  simp [e44TangentRecoveredBeta, e44RecoveredBeta]

theorem tangentContact_eq_mirror_iff_half
    {beta gamma : Real}
    (hbeta0 : 0 < beta) (hbeta1 : beta < 1) (hgamma : gamma ≠ 0) (k : Int) :
    tangentContact beta gamma k = tangentContact (1 - beta) gamma k
      ↔ beta = 1 / 2 := by
  constructor
  · intro hEq
    have hDirect := tangentContact_equation (ne_of_gt hbeta0) hgamma k
    have hMirror := tangentContact_equation (by linarith : 1 - beta ≠ 0) hgamma k
    rw [← hEq] at hMirror
    have hmul :
        beta * Real.tan (gamma * Real.log (tangentContact beta gamma k))
          = (1 - beta) * Real.tan (gamma * Real.log (tangentContact beta gamma k)) :=
      hDirect.trans hMirror.symm
    have htan : Real.tan (gamma * Real.log (tangentContact beta gamma k)) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hDirect
      exact hgamma hDirect.symm
    have hb : beta = 1 - beta := mul_right_cancel₀ htan hmul
    linarith
  · intro hhalf
    norm_num [hhalf]

noncomputable def trueZeroTangentContact
    (rho : {z : Complex // IsNontrivialZetaZero z}) (k : Int) : Real :=
  tangentContact (rho : Complex).re (rho : Complex).im k

noncomputable def trueZeroTangentStageRight
    (rho : {z : Complex // IsNontrivialZetaZero z}) (k : Int) (m : Nat) : Real :=
  tangentStageRight (rho : Complex).re (rho : Complex).im k m

theorem trueZeroTangentContact_eq_mirror_iff_critical
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : Complex).im) (k : Int) :
    trueZeroTangentContact rho k = trueZeroTangentContact (reflectConjZero rho) k
      ↔ (rho : Complex).re = 1 / 2 := by
  unfold trueZeroTangentContact
  rw [reflectConjZero_re, reflectConjZero_im]
  have hstrip := isNontrivialZetaZero_re_mem_Ioo rho.property
  exact tangentContact_eq_mirror_iff_half hstrip.1 hstrip.2 (ne_of_gt hgamma) k

theorem trueOffline_tangentContact_ne_mirror
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : Complex).im)
    (hoff : (rho : Complex).re ≠ 1 / 2) (k : Int) :
    trueZeroTangentContact rho k ≠ trueZeroTangentContact (reflectConjZero rho) k := by
  intro h
  exact hoff ((trueZeroTangentContact_eq_mirror_iff_critical rho hgamma k).mp h)

theorem trueZero_tangentStage_satisfies_corrected_E44
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : Complex).im)
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    E44TangentEliminatedLaw
      (trueZeroTangentContact rho k) (trueZeroTangentStageRight rho k m) m
      (rho : Complex).re := by
  have hbeta : (rho : Complex).re ≠ 0 :=
    ne_of_gt (isNontrivialZetaZero_re_mem_Ioo rho.property).1
  exact tangentStage_satisfies_E44TangentEliminatedLaw
    hbeta (ne_of_gt hgamma) hm k

theorem trueZero_tangentStage_one_satisfies_legacy_E44
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : Complex).im) (k : Int) :
    E44EliminatedLaw
      (trueZeroTangentContact rho k) (trueZeroTangentStageRight rho k 1) 1
      (rho : Complex).re := by
  rw [← E44TangentEliminatedLaw_stage_one_iff]
  exact trueZero_tangentStage_satisfies_corrected_E44 rho hgamma (by norm_num) k

theorem trueZero_tangentContact_towerCharacter
    (rho : {z : Complex // IsNontrivialZetaZero z})
    (hgamma : (rho : Complex).im ≠ 0) (k : Int) :
    towerCharacter (trueZeroTangentContact rho k) (rho : Complex)
      = (((trueZeroTangentContact rho k) ^
            (-((rho : Complex).re - 1 / 2)) : Real) : Complex)
          * Complex.exp
            (-(tangentPhase (rho : Complex).re (rho : Complex).im
                + (k : Real) * Real.pi) * Complex.I) := by
  unfold trueZeroTangentContact
  rw [towerCharacter_eq_modulus_mul_phase
    (tangentContact_pos (rho : Complex).re (rho : Complex).im k)]
  congr 2
  norm_cast
  simpa using congrArg (fun x : Real => (-(x : Complex)) * Complex.I)
    (tangentContact_phase_exact hgamma k)

theorem trueZero_tangentContact_to_prime_cocycle
    (rho : {z : Complex // IsNontrivialZetaZero z}) (k : Int) (n : Nat) :
    transformedZeroScaleCocycle (rho : Complex)
        (trueZeroTangentContact rho k) (p n : Real)
      = towerCharacter (p n : Real) (rho : Complex)
          / towerCharacter (trueZeroTangentContact rho k) (rho : Complex) := by
  exact transformedZeroScaleCocycle_eq_towerCharacter_ratio
    (rho : Complex)
    (tangentContact_pos (rho : Complex).re (rho : Complex).im k)
    (p_pos_real n)

#print axioms RhGap.tangentContact_equation
#print axioms RhGap.beta_eq_gamma_div_tan_tangentContact
#print axioms RhGap.e44Delta_tangentStage
#print axioms RhGap.e44RecoveredGamma_tangentStage
#print axioms RhGap.tangentStage_satisfies_E44TangentEliminatedLaw
#print axioms RhGap.E44TangentEliminatedLaw_stage_one_iff
#print axioms RhGap.trueZeroTangentContact_eq_mirror_iff_critical
#print axioms RhGap.trueOffline_tangentContact_ne_mirror
#print axioms RhGap.trueZero_tangentStage_satisfies_corrected_E44
#print axioms RhGap.trueZero_tangentStage_one_satisfies_legacy_E44
#print axioms RhGap.trueZero_tangentContact_towerCharacter
#print axioms RhGap.trueZero_tangentContact_to_prime_cocycle

end RhGap
