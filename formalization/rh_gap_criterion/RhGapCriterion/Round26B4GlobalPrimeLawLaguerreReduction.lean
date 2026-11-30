/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GlobalPrimeLawConstructiveAudit

namespace RhGapCriterion

noncomputable section

/-!
# Finite Laguerre reduction chain

This module isolates the exact finite algebra needed by the observed global
prime-side candidate. It is conditional only on explicit kernel identities
and an explicit domination inequality. It contains no RH hypothesis.
-/

/-- Specialize the generic finite-score increment when the two kernel relations
`P_{n+1} - P_n = L_n` and
`L_{n+1}(X) - L_n(X) = -X/(n+1) P_{n+1}(X)` are available. -/
theorem finiteRegularizedScore_succ_sub_of_kernel_relations
    {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (P L : ℕ → ℝ → ℝ) (n : ℕ) (X : ℝ)
    (hP : ∀ y, P (n + 1) y - P n y = L n y)
    (hL : L (n + 1) X - L n X =
      -(X / ((n + 1 : ℕ) : ℝ)) * P (n + 1) X) :
    finiteRegularizedScore s w x trend P L (n + 1) X
        - finiteRegularizedScore s w x trend P L n X
      = (trend (n + 1) - trend n)
        - Finset.sum s (fun i => w i * L n (x i))
        + X / ((n + 1 : ℕ) : ℝ) * P (n + 1) X := by
  rw [finiteRegularizedScore_succ_sub]
  have hsum :
      Finset.sum s (fun i => w i * (P (n + 1) (x i) - P n (x i)))
        = Finset.sum s (fun i => w i * L n (x i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hP]
  rw [hsum, hL]
  ring

/-- The exact prime-side domination inequality sufficient for one monotonicity step. -/
theorem finiteRegularizedScore_mono_of_kernel_domination
    {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (P L : ℕ → ℝ → ℝ) (n : ℕ) (X : ℝ)
    (hP : ∀ y, P (n + 1) y - P n y = L n y)
    (hL : L (n + 1) X - L n X =
      -(X / ((n + 1 : ℕ) : ℝ)) * P (n + 1) X)
    (hdom :
      Finset.sum s (fun i => w i * L n (x i))
        ≤ (trend (n + 1) - trend n)
          + X / ((n + 1 : ℕ) : ℝ) * P (n + 1) X) :
    finiteRegularizedScore s w x trend P L n X
      ≤ finiteRegularizedScore s w x trend P L (n + 1) X := by
  apply sub_nonneg.mp
  rw [finiteRegularizedScore_succ_sub_of_kernel_relations
    s w x trend P L n X hP hL]
  linarith

/-- A pointwise nonnegative finite approximation has a nonnegative real limit. -/
theorem nonneg_limit_of_finite_nonneg (u : ℕ → ℝ) (a : ℝ)
    (hu : ∀ N, 0 ≤ u N)
    (hlim : Filter.Tendsto u Filter.atTop (nhds a)) : 0 ≤ a := by
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hu)

/-- Eventual nonnegativity is sufficient for nonnegativity of the limit. -/
theorem nonneg_limit_of_eventually_nonneg (u : ℕ → ℝ) (a : ℝ)
    (hu : ∀ᶠ N in Filter.atTop, 0 ≤ u N)
    (hlim : Filter.Tendsto u Filter.atTop (nhds a)) : 0 ≤ a := by
  exact ge_of_tendsto hlim hu

/-- A nonnegative base at index four and monotonicity from index four imply
nonnegativity at every later index. -/
theorem nonneg_from_four_of_mono (u : ℕ → ℝ)
    (hfour : 0 ≤ u 4)
    (hmono : ∀ n, 4 ≤ n → u n ≤ u (n + 1)) :
    ∀ n, 4 ≤ n → 0 ≤ u n := by
  intro n hn
  exact Nat.le_induction hfour
    (fun k hk ih => le_trans ih (hmono k hk)) n hn

/-- Complete abstract closure of the finite route for all indices at least four:
finite base, finite monotonicity, and fixed-index convergence suffice. -/
theorem limit_nonneg_from_finite_four_and_mono
    (F : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hfour : ∀ N, 0 ≤ F 4 N)
    (hmono : ∀ N n, 4 ≤ n → F n N ≤ F (n + 1) N)
    (hlim : ∀ n, Filter.Tendsto (fun N => F n N) Filter.atTop (nhds (a n))) :
    ∀ n, 4 ≤ n → 0 ≤ a n := by
  intro n hn
  apply nonneg_limit_of_finite_nonneg (fun N => F n N) (a n)
  · intro N
    exact nonneg_from_four_of_mono (fun k => F k N)
      (hfour N) (fun k hk => hmono N k hk) n hn
  · exact hlim n

/-- The same closure with hypotheses required only eventually in the cutoff. -/
theorem limit_nonneg_from_eventual_finite_four_and_mono
    (F : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hfour : ∀ᶠ N in Filter.atTop, 0 ≤ F 4 N)
    (hmono : ∀ᶠ N in Filter.atTop, ∀ n, 4 ≤ n → F n N ≤ F (n + 1) N)
    (hlim : ∀ n, Filter.Tendsto (fun N => F n N) Filter.atTop (nhds (a n))) :
    ∀ n, 4 ≤ n → 0 ≤ a n := by
  intro n hn
  apply nonneg_limit_of_eventually_nonneg (fun N => F n N) (a n)
  · filter_upwards [hfour, hmono] with N hfourN hmonoN
    exact nonneg_from_four_of_mono (fun k => F k N)
      hfourN (fun k hk => hmonoN k hk) n hn
  · exact hlim n

/-- Add the first four independently verified base values to close every natural index. -/
theorem all_nonneg_of_first_four_and_tail
    (a : ℕ → ℝ)
    (hzero : 0 ≤ a 0) (hone : 0 ≤ a 1) (htwo : 0 ≤ a 2) (hthree : 0 ≤ a 3)
    (htail : ∀ n, 4 ≤ n → 0 ≤ a n) :
    ∀ n, 0 ≤ a n := by
  intro n
  by_cases hn : n < 4
  · interval_cases n <;> assumption
  · exact htail n (by omega)

end

end RhGapCriterion
