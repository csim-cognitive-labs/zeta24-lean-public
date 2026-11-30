/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GlobalPrimeLawLaguerreReduction

namespace RhGapCriterion

noncomputable section

/-!
# Recursive Laguerre kernel state

The state at index `n` stores `(L_n(x), P_{n+1}(x))`.  The update is exactly

`L_{n+1} = L_n - x/(n+1) P_{n+1}`,
`P_{n+2} = P_{n+1} + L_{n+1}`.

Thus the two kernel identities used by the finite reduction are proved from a
single recursive definition, with no analytic hypothesis.
-/

/-- State `(ordinary kernel at n, associated kernel at n+1)`. -/
def recursiveLaguerreState (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
      let previous := recursiveLaguerreState x n
      let nextL := previous.1 - x / ((n + 1 : ℕ) : ℝ) * previous.2
      (nextL, previous.2 + nextL)

/-- Ordinary recursively defined Laguerre kernel. -/
def recursiveLaguerreL (n : ℕ) (x : ℝ) : ℝ :=
  (recursiveLaguerreState x n).1

/-- Associated recursively defined Laguerre kernel, indexed so that `P 1 = 1`. -/
def recursiveLaguerreP : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => (recursiveLaguerreState x n).2

/-- First ordinary kernel. -/
@[simp] theorem recursiveLaguerreL_zero (x : ℝ) : recursiveLaguerreL 0 x = 1 := by
  rfl

/-- First associated kernel. -/
@[simp] theorem recursiveLaguerreP_one (x : ℝ) : recursiveLaguerreP 1 x = 1 := by
  rfl

/-- Exact associated-kernel increment relation. -/
theorem recursiveLaguerreP_succ_sub (n : ℕ) (x : ℝ) :
    recursiveLaguerreP (n + 1) x - recursiveLaguerreP n x
      = recursiveLaguerreL n x := by
  cases n with
  | zero => norm_num [recursiveLaguerreP, recursiveLaguerreL, recursiveLaguerreState]
  | succ n =>
      simp [recursiveLaguerreP, recursiveLaguerreL, recursiveLaguerreState]

/-- Exact ordinary-kernel boundary recurrence. -/
theorem recursiveLaguerreL_succ_sub (n : ℕ) (x : ℝ) :
    recursiveLaguerreL (n + 1) x - recursiveLaguerreL n x
      = -(x / ((n + 1 : ℕ) : ℝ)) * recursiveLaguerreP (n + 1) x := by
  simp [recursiveLaguerreL, recursiveLaguerreP, recursiveLaguerreState]

/-- The next two explicit kernels agree with the standard Laguerre normalization. -/
@[simp] theorem recursiveLaguerreL_one (x : ℝ) : recursiveLaguerreL 1 x = 1 - x := by
  simp [recursiveLaguerreL, recursiveLaguerreState]

@[simp] theorem recursiveLaguerreP_two (x : ℝ) : recursiveLaguerreP 2 x = 2 - x := by
  simp [recursiveLaguerreP, recursiveLaguerreState]
  ring

/-- Exact finite-score recurrence for the recursively defined kernels. -/
theorem recursiveLaguerreScore_succ_sub
    {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (n : ℕ) (X : ℝ) :
    finiteRegularizedScore s w x trend recursiveLaguerreP recursiveLaguerreL (n + 1) X
        - finiteRegularizedScore s w x trend recursiveLaguerreP recursiveLaguerreL n X
      = (trend (n + 1) - trend n)
        - Finset.sum s (fun i => w i * recursiveLaguerreL n (x i))
        + X / ((n + 1 : ℕ) : ℝ) * recursiveLaguerreP (n + 1) X := by
  apply finiteRegularizedScore_succ_sub_of_kernel_relations
  · exact recursiveLaguerreP_succ_sub n
  · exact recursiveLaguerreL_succ_sub n X

/-- The concrete domination inequality sufficient for monotonicity of the recursive score. -/
theorem recursiveLaguerreScore_mono_of_domination
    {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (n : ℕ) (X : ℝ)
    (hdom :
      Finset.sum s (fun i => w i * recursiveLaguerreL n (x i))
        ≤ (trend (n + 1) - trend n)
          + X / ((n + 1 : ℕ) : ℝ) * recursiveLaguerreP (n + 1) X) :
    finiteRegularizedScore s w x trend recursiveLaguerreP recursiveLaguerreL n X
      ≤ finiteRegularizedScore s w x trend recursiveLaguerreP recursiveLaguerreL (n + 1) X := by
  apply finiteRegularizedScore_mono_of_kernel_domination
  · exact recursiveLaguerreP_succ_sub n
  · exact recursiveLaguerreL_succ_sub n X
  · exact hdom

end

end RhGapCriterion
