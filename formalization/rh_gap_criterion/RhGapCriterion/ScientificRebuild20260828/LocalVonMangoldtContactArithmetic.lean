/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyToolFoundation
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar

/-!
# Clean local von-Mangoldt arithmetic on true contact cells

This active module contains cumulative-to-local arithmetic, local zero-height counting and
contact-cell provenance.  It imports no historical closure architecture.

The zero/von-Mangoldt reconstruction is cumulative. Equality at both interval endpoints gives
an exact local equality by subtraction. A genuine contact cell can then be labelled by a
canonical prime lying inside it; the local arithmetic count and DeltaPsi on those exact same
endpoints are fixed by the canonical prime history.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Prime-count increment reconstructed from the complete zero channel. -/
noncomputable def primeCountLocalFromZeros (L R : ℝ) : ℝ :=
  RhGap.zerosPrimeCountReal R - RhGap.zerosPrimeCountReal L

/-- Actual arithmetic prime-count increment on the same endpoints. -/
noncomputable def primeCountLocalArithmetic (L R : ℝ) : ℝ :=
  RhGap.piReal R - RhGap.piReal L

/-- Exact cumulative -> local prime-count theorem. -/
theorem primeCountLocal_exact
    {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    primeCountLocalFromZeros L R = primeCountLocalArithmetic L R := by
  unfold primeCountLocalFromZeros primeCountLocalArithmetic
  rw [RhGap.zerosPrimeCountReal_eq_piReal hR,
    RhGap.zerosPrimeCountReal_eq_piReal hL]

/-- Exact local Chebyshev/von-Mangoldt increment on the same endpoints. -/
theorem deltaPsiLocal_exact
    {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    RhGap.e44RecoveredDeltaPsi L R = (RhGap.e44DeltaPsi L R : ℂ) :=
  vonMangoldt_cell_lock hL hR

/-! ## Local Riemann-von Mangoldt population control -/

noncomputable def riemannVonMangoldtMain (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))
    - T / (2 * Real.pi) + 7 / 8

noncomputable def zeroHeightCountLocal (A B : ℝ) : ℝ :=
  riemannZeta.N B - riemannZeta.N A

noncomputable def riemannVonMangoldtMainLocal (A B : ℝ) : ℝ :=
  riemannVonMangoldtMain B - riemannVonMangoldtMain A

/-- Difference of two cumulative Riemann-von Mangoldt estimates gives a local interval bound.
This theorem is only a population control; it adds no assertion about equality or distinctness
of individual zero heights. -/
theorem riemannVonMangoldtLocal_interval_bound
    {b₁ b₂ b₃ A B : ℝ}
    (hRvM : riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃)
    (hA : 2 ≤ A) (hB : 2 ≤ B) :
    |zeroHeightCountLocal A B - riemannVonMangoldtMainLocal A B|
      ≤ riemannZeta.RvM b₁ b₂ b₃ B + riemannZeta.RvM b₁ b₂ b₃ A := by
  have hBA := hRvM B hB
  have hAA := hRvM A hA
  unfold zeroHeightCountLocal riemannVonMangoldtMainLocal riemannVonMangoldtMain
  have hrearrange :
      (riemannZeta.N B - riemannZeta.N A) -
          ((B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
              - B / (2 * Real.pi) + 7 / 8) -
           (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
              - A / (2 * Real.pi) + 7 / 8))
        =
      (riemannZeta.N B -
          (B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
            - B / (2 * Real.pi) + 7 / 8)) -
      (riemannZeta.N A -
          (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
            - A / (2 * Real.pi) + 7 / 8)) := by
    ring
  rw [hrearrange]
  calc
    |(riemannZeta.N B -
          (B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
            - B / (2 * Real.pi) + 7 / 8)) -
      (riemannZeta.N A -
          (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
            - A / (2 * Real.pi) + 7 / 8))|
        ≤ |riemannZeta.N B -
            (B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
              - B / (2 * Real.pi) + 7 / 8)|
          + |riemannZeta.N A -
            (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
              - A / (2 * Real.pi) + 7 / 8)| := by
              let x : ℝ := riemannZeta.N B -
                (B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
                  - B / (2 * Real.pi) + 7 / 8)
              let y : ℝ := riemannZeta.N A -
                (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
                  - A / (2 * Real.pi) + 7 / 8)
              change |x - y| ≤ |x| + |y|
              simpa only [sub_zero, zero_sub, abs_neg] using
                (abs_sub_le x (0 : ℝ) y)
    _ ≤ riemannZeta.RvM b₁ b₂ b₃ B + riemannZeta.RvM b₁ b₂ b₃ A :=
      add_le_add hBA hAA

/-! ## True contact cells with canonical-prime provenance -/

/-- A true tangent cell with one selected canonical prime lying strictly inside it.
The cell need not contain exactly one prime. -/
structure PrimeLocatedTangentCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) where
  primeIndex : ℕ
  stage_pos : 1 ≤ m
  left_ge_two : 2 ≤ (nontrivialContactSignature k m rho).1
  prime_inside :
    (nontrivialContactSignature k m rho).1 < (RhGap.p primeIndex : ℝ)
      ∧ (RhGap.p primeIndex : ℝ) < (nontrivialContactSignature k m rho).2

namespace PrimeLocatedTangentCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  {k : ℤ} {m : ℕ} (C : PrimeLocatedTangentCell rho k m)

include C

 theorem prime_is_canonical_prime : Nat.Prime (RhGap.p C.primeIndex) :=
  RhGap.p_prime C.primeIndex

 theorem right_ge_two : 2 ≤ (nontrivialContactSignature k m rho).2 := by
  exact le_trans C.left_ge_two
    (le_of_lt (lt_trans C.prime_inside.1 C.prime_inside.2))

 theorem localPrimeCount_exact :
    primeCountLocalFromZeros
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2
      =
    primeCountLocalArithmetic
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2 :=
  primeCountLocal_exact C.left_ge_two C.right_ge_two

 theorem localDeltaPsi_exact :
    RhGap.e44RecoveredDeltaPsi
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2
      =
    (RhGap.e44DeltaPsi
        (nontrivialContactSignature k m rho).1
        (nontrivialContactSignature k m rho).2 : ℂ) :=
  deltaPsiLocal_exact C.left_ge_two C.right_ge_two

 theorem recovers_height :
    RhGap.e44RecoveredGamma
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).im :=
  nontrivialContactSignature_recoversGamma rho k C.stage_pos

 theorem recovers_beta :
    RhGap.e44TangentRecoveredBeta
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 m
      = (rho : ℂ).re :=
  nontrivialContactSignature_recoversBeta rho k C.stage_pos

end PrimeLocatedTangentCell

/-- Optional stronger subcase: the whole true contact interval contains exactly one prime. -/
structure SinglePrimeTangentCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) where
  located : PrimeLocatedTangentCell rho k m
  arithmetic_count_one :
    primeCountLocalArithmetic
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 = 1

namespace SinglePrimeTangentCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  {k : ℤ} {m : ℕ} (C : SinglePrimeTangentCell rho k m)

include C

 theorem zeroChannel_count_one :
    primeCountLocalFromZeros
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 = 1 := by
  rw [C.located.localPrimeCount_exact]
  exact C.arithmetic_count_one

end SinglePrimeTangentCell

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.primeCountLocal_exact
#print axioms RhGap.ScientificRebuild20260828.deltaPsiLocal_exact
#print axioms RhGap.ScientificRebuild20260828.riemannVonMangoldtLocal_interval_bound
#print axioms RhGap.ScientificRebuild20260828.PrimeLocatedTangentCell.localPrimeCount_exact
#print axioms RhGap.ScientificRebuild20260828.PrimeLocatedTangentCell.localDeltaPsi_exact
#print axioms RhGap.ScientificRebuild20260828.PrimeLocatedTangentCell.recovers_beta
