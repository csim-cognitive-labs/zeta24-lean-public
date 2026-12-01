/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.E44VonMangoldtGrammarBridge
import Mathlib.NumberTheory.Bertrand

/-!
# E44 mirror prime-threshold bridge

This module proves the arithmetic part of the current finite-stage separation route.
It is deliberately independent of the still-unproved E44 mirror-dilation lemmas.

The key fact is a real-valued form of Bertrand's postulate: for every real `x >= 2`,
there is a genuine rational prime `q` with `x < q <= 2*x`. From this we derive a typed
right-tail separation theorem: if one cell has right endpoint `R = lambda * Rstar`,
`lambda >= 2`, and its left endpoint is still below `Rstar`, then a genuine prime is
inside the first cell and strictly to the right of the mirror cell.

No mirror-grammar compatibility law is assumed and no RH conclusion appears here.
-/

open Real

noncomputable section

namespace RhGap

/-- Real-valued Bertrand corollary obtained from the existing Mathlib theorem
`Nat.exists_prime_lt_and_le_two_mul`. -/
theorem exists_prime_gt_real_le_two_mul
    {x : ℝ} (hx : 2 ≤ x) :
    ∃ q : ℕ, Nat.Prime q ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ 2 * x := by
  let N : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hN2 : 2 ≤ N := by
    dsimp [N]
    exact Nat.le_floor hx
  have hN0 : N ≠ 0 := by omega
  obtain ⟨q, hqprime, hNq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul N hN0
  refine ⟨q, hqprime, ?_, ?_⟩
  · have hxlt : x < (N : ℝ) + 1 := by
      dsimp [N]
      exact Nat.lt_floor_add_one x
    have hsucc : N + 1 ≤ q := by omega
    have hsuccR : (N : ℝ) + 1 ≤ (q : ℝ) := by
      exact_mod_cast hsucc
    exact lt_of_lt_of_le hxlt hsuccR
  · have hq2R : (q : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hq2
    have hNle : (N : ℝ) ≤ x := by
      dsimp [N]
      exact Nat.floor_le hx0
    linarith

/-- A genuine prime lies in the first cell but strictly beyond the mirror cell's right edge. -/
def PrimeRightTailSeparation
    (L R Rstar : ℝ) : Prop :=
  ∃ q : ℕ,
    Nat.Prime q
      ∧ L < (q : ℝ)
      ∧ (q : ℝ) ≤ R
      ∧ Rstar < (q : ℝ)

/-- Generic arithmetic separation from a factor-two right dilation and overlap.

`L < Rstar` expresses that the shifted cell still overlaps the mirror cell before its right
edge. `R = lambda * Rstar` and `lambda >= 2` make the first right edge reach at least
`2*Rstar`. Bertrand then supplies an actual prime in the right-only tail. -/
theorem primeRightTailSeparation_of_scale_two
    {L R Rstar lambda : ℝ}
    (hRstar : 2 ≤ Rstar)
    (hoverlap : L < Rstar)
    (hR : R = lambda * Rstar)
    (hlambda : 2 ≤ lambda) :
    PrimeRightTailSeparation L R Rstar := by
  obtain ⟨q, hqprime, hqgt, hqle⟩ :=
    exists_prime_gt_real_le_two_mul hRstar
  refine ⟨q, hqprime, lt_trans hoverlap hqgt, ?_, hqgt⟩
  rw [hR]
  have hRstar0 : 0 ≤ Rstar := le_trans (by norm_num) hRstar
  have h2le : 2 * Rstar ≤ lambda * Rstar :=
    mul_le_mul_of_nonneg_right hlambda hRstar0
  exact le_trans hqle h2le

/-- Swapped presentation useful when the other member of the mirror pair is the right-shifted
cell. -/
theorem primeRightTailSeparation_of_scale_two_swap
    {L R Rstar lambda : ℝ}
    (hRstar : 2 ≤ Rstar)
    (hoverlap : L < Rstar)
    (hR : R = lambda * Rstar)
    (hlambda : 2 ≤ lambda) :
    ∃ q : ℕ,
      Nat.Prime q
        ∧ Rstar < (q : ℝ)
        ∧ L < (q : ℝ)
        ∧ (q : ℝ) ≤ R := by
  obtain ⟨q, hp, hL, hR', hstar⟩ :=
    primeRightTailSeparation_of_scale_two hRstar hoverlap hR hlambda
  exact ⟨q, hp, hstar, hL, hR'⟩

end RhGap

#print axioms RhGap.exists_prime_gt_real_le_two_mul
#print axioms RhGap.primeRightTailSeparation_of_scale_two
#print axioms RhGap.primeRightTailSeparation_of_scale_two_swap
