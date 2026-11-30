/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ZeroFamilyCriticalityForcing
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.ScientificRebuild20260828.LocalGapVonMangoldtContactSpine

/-!
# E44 local von-Mangoldt pivot cells

The semantic distinction is explicit:

* arbitrary OFF complex points are allowed to exist;
* the theorem sought is that an OFF point cannot ALSO be a genuine nontrivial zero of zeta;
* global cumulative von-Mangoldt reconstruction localizes exactly by subtraction;
* an E44 cell may carry a SELECTED canonical pivot prime even when the cell contains more than
  one prime at large height;
* "selected pivot" and "the interval contains exactly one prime" are therefore separate types.

The terminal mechanism is also separated into independently meaningful pieces.  If the E44 rule
assigns a selected pivot injectively to genuine nontrivial zeros, and if functional mirrors are
forced to receive the same selected pivot, injectivity identifies the mirror with the original
member and hence forces `Re rho = 1/2`.

No OFF witness is needed to state or prove that forcing theorem.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 1. OFF exists geometrically -/

def IsComplexOffPoint (z : ℂ) : Prop := z.re ≠ 1 / 2

theorem complexOffPoint_exists : ∃ z : ℂ, IsComplexOffPoint z := by
  refine ⟨0, ?_⟩
  norm_num [IsComplexOffPoint]

/-! ## 2. Exact global -> local von-Mangoldt reconstruction -/

noncomputable def localZeroPrimeCountIncrement (L R : ℝ) : ℝ :=
  RhGap.zerosPrimeCountReal R - RhGap.zerosPrimeCountReal L

noncomputable def localArithmeticPrimeCountIncrement (L R : ℝ) : ℝ :=
  RhGap.piReal R - RhGap.piReal L

/-- Equality of cumulative reconstructed prime counts at every threshold gives equality on every
real interval by subtraction.  This is a genuine localization and does not distribute a
collective explicit-formula sum term by term. -/
theorem vonMangoldt_local_prime_count_lock
    {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    localZeroPrimeCountIncrement L R
      = localArithmeticPrimeCountIncrement L R := by
  unfold localZeroPrimeCountIncrement localArithmeticPrimeCountIncrement
  rw [RhGap.zerosPrimeCountReal_eq_piReal hR,
    RhGap.zerosPrimeCountReal_eq_piReal hL]

/-- Exact weighted local channel on the same endpoints. -/
theorem vonMangoldt_local_psi_lock
    {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    RhGap.e44RecoveredDeltaPsi L R = (RhGap.e44DeltaPsi L R : ℂ) :=
  vonMangoldt_cell_lock hL hR

/-! ## 3. Riemann--von Mangoldt cumulative count -> interval count -/

noncomputable def riemannVonMangoldtMain (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi))
    - T / (2 * Real.pi) + 7 / 8

noncomputable def localZeroHeightCount (A B : ℝ) : ℝ :=
  riemannZeta.N B - riemannZeta.N A

noncomputable def localRiemannVonMangoldtMain (A B : ℝ) : ℝ :=
  riemannVonMangoldtMain B - riemannVonMangoldtMain A

/-- Subtraction of two global Riemann--von Mangoldt estimates gives a local interval estimate.
This does NOT assume that distinct nontrivial zeros have distinct heights. -/
theorem riemannVonMangoldt_local_interval_bound
    {b₁ b₂ b₃ A B : ℝ}
    (hRvM : riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃)
    (hA : 2 ≤ A) (hB : 2 ≤ B) :
    |localZeroHeightCount A B - localRiemannVonMangoldtMain A B|
      ≤ riemannZeta.RvM b₁ b₂ b₃ B + riemannZeta.RvM b₁ b₂ b₃ A := by
  have hBA := hRvM B hB
  have hAA := hRvM A hA
  unfold localZeroHeightCount localRiemannVonMangoldtMain riemannVonMangoldtMain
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
              exact abs_sub
                (riemannZeta.N B -
                  (B / (2 * Real.pi) * Real.log (B / (2 * Real.pi))
                    - B / (2 * Real.pi) + 7 / 8))
                (riemannZeta.N A -
                  (A / (2 * Real.pi) * Real.log (A / (2 * Real.pi))
                    - A / (2 * Real.pi) + 7 / 8))
    _ ≤ riemannZeta.RvM b₁ b₂ b₃ B + riemannZeta.RvM b₁ b₂ b₃ A :=
      add_le_add hBA hAA

/-! ## 4. Selected E44 pivot: the relation actually needed -/

/-- One genuine nontrivial zero, one true E44 contact cell, and one SELECTED canonical pivot
prime lying inside that cell.  This does not require the interval to contain no other prime. -/
structure E44SelectedPrimePivotCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) where
  primeIndex : ℕ
  stage_pos : 1 ≤ m
  left_ge_two : 2 ≤ (nontrivialContactSignature k m rho).1
  pivot_inside :
    (nontrivialContactSignature k m rho).1 < (RhGap.p primeIndex : ℝ)
      ∧ (RhGap.p primeIndex : ℝ) < (nontrivialContactSignature k m rho).2

namespace E44SelectedPrimePivotCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  {k : ℤ} {m : ℕ} (C : E44SelectedPrimePivotCell rho k m)

include C

theorem pivot_is_prime : Nat.Prime (RhGap.p C.primeIndex) :=
  RhGap.p_prime C.primeIndex

theorem right_ge_two : 2 ≤ (nontrivialContactSignature k m rho).2 := by
  exact le_trans C.left_ge_two
    (le_of_lt (lt_trans C.pivot_inside.1 C.pivot_inside.2))

/-- The full zero channel reconstructs the EXACT number of arithmetic primes in this contact
cell, whether that number is one or larger. -/
theorem exact_local_prime_count :
    localZeroPrimeCountIncrement
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2
      = localArithmeticPrimeCountIncrement
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 :=
  vonMangoldt_local_prime_count_lock C.left_ge_two C.right_ge_two

theorem exact_local_psi :
    RhGap.e44RecoveredDeltaPsi
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2
      = (RhGap.e44DeltaPsi
          (nontrivialContactSignature k m rho).1
          (nontrivialContactSignature k m rho).2 : ℂ) :=
  vonMangoldt_local_psi_lock C.left_ge_two C.right_ge_two

theorem recovers_gamma :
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

end E44SelectedPrimePivotCell

/-! ## 5. Strong subcase: the whole contact interval contains exactly one prime -/

/-- Stronger than a selected pivot.  This is useful for finite E44 cells where the local prime
count is exactly one, but is intentionally NOT built into the universal pivot relation. -/
structure E44SinglePrimePivotCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (k : ℤ) (m : ℕ) where
  selected : E44SelectedPrimePivotCell rho k m
  arithmetic_count_one :
    localArithmeticPrimeCountIncrement
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 = 1

namespace E44SinglePrimePivotCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  {k : ℤ} {m : ℕ} (C : E44SinglePrimePivotCell rho k m)

include C

theorem zeroChannel_count_one :
    localZeroPrimeCountIncrement
      (nontrivialContactSignature k m rho).1
      (nontrivialContactSignature k m rho).2 = 1 := by
  rw [C.selected.exact_local_prime_count]
  exact C.arithmetic_count_one

end E44SinglePrimePivotCell

/-! ## 6. Universal 1-to-1 selected-pivot law -/

/-- This contains only the TWO parts of "one zero / one selected pivot" itself:

1. every genuine nontrivial zero receives a selected E44 prime-pivot cell;
2. different genuine zero members receive different selected pivot indices.

It deliberately does NOT contain the statement that mirrors receive the same pivot.  That is the
local E44/von-Mangoldt compatibility still to be derived from the arithmetic mechanism. -/
structure E44VonMangoldtPivotInjection (k : ℤ) (m : ℕ) where
  cell : ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
    E44SelectedPrimePivotCell rho k m
  oneToOne : Function.Injective (fun rho => (cell rho).primeIndex)

namespace E44VonMangoldtPivotInjection

variable {k : ℤ} {m : ℕ} (A : E44VonMangoldtPivotInjection k m)

noncomputable def pivotIndex
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℕ :=
  (A.cell rho).primeIndex

theorem pivotIndex_injective : Function.Injective A.pivotIndex :=
  A.oneToOne

/-- Exact bridge needed from the local arithmetic mechanism: the genuine member and its
functional same-height mirror are assigned the same selected pivot. -/
def ReflectionSameE44Pivot : Prop :=
  ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
    A.pivotIndex (RhGap.reflectConjZero rho) = A.pivotIndex rho

/-- A stronger sufficient producer: if the selected-pivot assignment is determined by height,
reflection automatically preserves the selected pivot. -/
theorem reflectionSamePivot_of_heightDetermined
    (hheight : RhGap.HeightDetermined A.pivotIndex) :
    A.ReflectionSameE44Pivot := by
  intro rho
  exact hheight (RhGap.reflectConjZero rho) rho
    (RhGap.reflectConjZero_zeroHeight rho)

/-- The requested terminal geometry: one-to-one selected pivots plus SAME pivot for the
same-height functional mirror forces beta = 1/2 for every genuine nontrivial zeta zero.
No OFF assumption appears in the theorem. -/
theorem allNontrivialZerosCritical_of_reflectionSamePivot
    (hsame : A.ReflectionSameE44Pivot) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 := by
  apply critical_of_reflectionInvariant_injective A.pivotIndex A.pivotIndex_injective
  exact hsame

theorem allNontrivialZerosCritical_of_heightDetermined
    (hheight : RhGap.HeightDetermined A.pivotIndex) :
    ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z},
      (rho : ℂ).re = 1 / 2 :=
  A.allNontrivialZerosCritical_of_reflectionSamePivot
    (A.reflectionSamePivot_of_heightDetermined hheight)

/-- OFF complex points remain legitimate complex entities; what the completed local mechanism
would exclude is their simultaneous classification as genuine nontrivial zeta zeros. -/
theorem complexOffPoint_not_nontrivialZetaZero
    (hsame : A.ReflectionSameE44Pivot)
    {z : ℂ} (hoff : IsComplexOffPoint z) :
    ¬ RhGap.IsNontrivialZetaZero z := by
  intro hz
  exact hoff (A.allNontrivialZerosCritical_of_reflectionSamePivot hsame ⟨z, hz⟩)

end E44VonMangoldtPivotInjection

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.complexOffPoint_exists
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_local_prime_count_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_local_psi_lock
#print axioms RhGap.ScientificRebuild20260828.riemannVonMangoldt_local_interval_bound
#print axioms RhGap.ScientificRebuild20260828.E44SelectedPrimePivotCell.exact_local_prime_count
#print axioms RhGap.ScientificRebuild20260828.E44SelectedPrimePivotCell.recovers_beta
#print axioms RhGap.ScientificRebuild20260828.E44SinglePrimePivotCell.zeroChannel_count_one
#print axioms RhGap.ScientificRebuild20260828.E44VonMangoldtPivotInjection.pivotIndex_injective
#print axioms RhGap.ScientificRebuild20260828.E44VonMangoldtPivotInjection.reflectionSamePivot_of_heightDetermined
#print axioms RhGap.ScientificRebuild20260828.E44VonMangoldtPivotInjection.allNontrivialZerosCritical_of_reflectionSamePivot
#print axioms RhGap.ScientificRebuild20260828.E44VonMangoldtPivotInjection.complexOffPoint_not_nontrivialZetaZero
