/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

/-!
# Finite complex Abel identity for the oriented channel

This is the finite algebraic component needed by the proposed T1 route.  It
does not assert convergence, holomorphy, or any continuation of a Dirichlet
series.  Those analytic statements remain separate obligations.
-/
namespace RHV6Fresh.AstraGrammarAnalytic

theorem finite_complex_orientation_identity
    {n : ℕ} (hn : 1 ≤ n) (s w : ℕ → ℂ) :
    (∑ i ∈ Finset.range n, ((s i - s (i + 1)) / 2) * w i) =
      (s 0 * w 0 - s n * w (n - 1) +
        ∑ i ∈ Finset.range (n - 1), s (i + 1) * (w (i + 1) - w i)) / 2 := by
  revert s w
  induction n with
  | zero =>
      intro s w
      omega
  | succ n ih =>
      intro s w
      by_cases hzero : n = 0
      · subst n
        simp
        ring
      · have hn' : 1 ≤ n := by omega
        have ih' := ih hn' s w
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

#print axioms finite_complex_orientation_identity

end RHV6Fresh.AstraGrammarAnalytic
