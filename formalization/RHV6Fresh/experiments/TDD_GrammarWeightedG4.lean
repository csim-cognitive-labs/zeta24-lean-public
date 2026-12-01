/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

/-!
# G4: one-maximum bound for the oriented weighted channel

This file formalizes the exact finite summation identity behind the refinement
called G4.  It is a theorem about a two-state path and arbitrary real weights;
the unimodality hypothesis is represented by the corresponding total-variation
inequality.  No prime sample, zero, RH premise, or spectral parameter occurs.

The theorem deliberately stops at the oriented channel.  It does not bound the
common mass of the four transition sectors.
-/
namespace RHV6Fresh.AstraGrammarG4

theorem weighted_orientation_identity
    {n : ℕ} (hn : 1 ≤ n) (s w : ℕ → ℝ)
    (hs : ∀ i, |s i| = 1) :
    (∑ i ∈ Finset.range n, ((s i - s (i + 1)) / 2) * w i) =
      (s 0 * w 0 - s n * w (n - 1) +
        ∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)) / 2 := by
  revert s w
  induction n with
  | zero =>
      intro s w hs
      omega
  | succ n ih =>
      intro s w hs
      by_cases hzero : n = 0
      · subst n
        simp
        ring
      · have hn' : 1 ≤ n := by omega
        have ih' := ih hn' s w hs
        rw [Finset.sum_range_succ, ih']
        simp only [Nat.succ_sub_one]
        have hsum :
            (∑ i ∈ Finset.range n, s (i + 1) * (w (i + 1) - w i)) =
              (∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)) +
                s n * (w n - w (n - 1)) := by
          rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
          simp only [Nat.sub_add_cancel hn']
        rw [hsum]
        ring

theorem weighted_orientation_variation_bound
    {n : ℕ} (hn : 1 ≤ n) (s w : ℕ → ℝ)
    (hs : ∀ i, |s i| = 1)
    (M : ℝ)
    (hvar : ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i| ≤
      2 * M - |w 0| - |w (n - 1)|) :
    |∑ i ∈ Finset.range n, ((s i - s (i + 1)) / 2) * w i| ≤
      M := by
  have h0 : |s 0 * w 0| = |w 0| := by
    rw [abs_mul, hs 0]
    simp
  have hn' : |s n * w (n - 1)| = |w (n - 1)| := by
    rw [abs_mul, hs n]
    simp
  have hsum :
      |∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)| ≤
        ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i| := by
    calc
      |∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)| ≤
          ∑ i ∈ Finset.range (n - 1), |s (i + 1) * (w (i + 1) - w i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, hs (i + 1)]
        simp
  calc
    |∑ i ∈ Finset.range n, ((s i - s (i + 1)) / 2) * w i| =
        |s 0 * w 0 - s n * w (n - 1) +
          ∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)| / 2 := by
            simpa [abs_div] using
              congrArg abs (weighted_orientation_identity hn s w hs)
    _ ≤ (|s 0 * w 0| + |s n * w (n - 1)| +
          |∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)|) / 2 := by
          have htri := abs_add_le (s 0 * w 0 - s n * w (n - 1))
            (∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i))
          have hsub : |s 0 * w 0 - s n * w (n - 1)| ≤
              |s 0 * w 0| + |s n * w (n - 1)| := by
            calc
              |s 0 * w 0 - s n * w (n - 1)| =
                  |s 0 * w 0 + (-(s n * w (n - 1)))| := by rfl
              _ ≤ |s 0 * w 0| + |-(s n * w (n - 1))| :=
                abs_add_le _ _
              _ = |s 0 * w 0| + |s n * w (n - 1)| := by rw [abs_neg]
          linarith
    _ ≤ (|w 0| + |w (n - 1)| +
          ∑ i ∈ Finset.range (n - 1), |w (i + 1) - w i|) / 2 := by
          rw [h0, hn']
          gcongr
    _ ≤ M := by
          have hv := hvar
          linarith

#print axioms weighted_orientation_identity
#print axioms weighted_orientation_variation_bound

end RHV6Fresh.AstraGrammarG4
