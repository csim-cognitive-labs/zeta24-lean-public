/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CPPrimeChannelPoleIsolation

/-!
# Tour 10CV / Round 26-CQ — theta/prime Dirichlet bridge

This file starts the exact theta/prime Dirichlet bridge without adding a new semantic
observable.  The compiled facts are pointwise finite-support rewrites and the canonical
`Nat.nth Nat.Prime` infinite reindexing.  The Mellin exchange remains separated as the next
exact missing nonterminal lemma; no placeholder theorem is introduced for it here.
-/

open MeasureTheory Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-- Value-indexed layer-cake term for the total prime theta channel.  This is not a new
semantic observable: it is the total-prime analogue of the already compiled sector term
`grammarSectorMellinValueTerm`. -/
noncomputable def primeThetaMellinValueTerm
    (s : ℂ) (q : ℕ) (x : ℝ) : ℂ :=
  if (q : ℝ) ≤ x then
    ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
      * (x : ℂ) ^ (-s - 1)
  else 0

/-- Pointwise finite-support layer-cake identity for the total theta channel.  Nonterminal
exact rewrite; it uses only the compiled finite identity for `Chebyshev.theta`. -/
theorem hasSum_primeThetaMellinValueTerm
    (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun q : ℕ => primeThetaMellinValueTerm s q x)
      ((Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
  have htheta : (Chebyshev.theta x : ℂ)
      =
    ∑ q ∈ Finset.Icc 0 ⌊x⌋₊,
      (if (q : ℝ) ≤ x then
        ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
      else 0) := by
    rw [← chebyshevθ_floor_eq_theta x, ← sum_Icc_log_mul_primeIndicator_eq_chebyshevθ ⌊x⌋₊,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mem_Icc] at hq
    have hqx : (q : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hq.2
    simp [hqx]
  have hbase :
      HasSum
        (fun q : ℕ =>
          if (q : ℝ) ≤ x then
            ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
          else 0)
        (Chebyshev.theta x : ℂ) := by
    rw [htheta]
    have hzero : ∀ q ∉ Finset.Icc 0 ⌊x⌋₊,
        (if (q : ℝ) ≤ x then
          ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        else 0) = 0 := by
      intro q hq
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hq
      have hxq : x < (q : ℝ) := (Nat.floor_lt hx).mp hq
      simp [not_le.mpr hxq]
    exact (hasSum_sum_of_ne_finset_zero hzero :
      HasSum _ _ (SummationFilter.unconditional ℕ))
  have hscaled := hbase.mul_right ((x : ℂ) ^ (-s - 1))
  have hfun_eq :
      (fun q : ℕ => primeThetaMellinValueTerm s q x)
        =
      fun q : ℕ =>
        (if (q : ℝ) ≤ x then
          ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        else 0) * (x : ℂ) ^ (-s - 1) := by
    funext q
    unfold primeThetaMellinValueTerm
    by_cases h : (q : ℝ) ≤ x <;> simp [h]
  rw [hfun_eq]
  exact hscaled

/-- Nonterminal exact rewrite: the value-indexed prime Dirichlet term at a canonical prime
equals the canonical prime-sequence weight.  This is not circular; it only unfolds
`primeIndicator`, `p`, and `primeDirichletWeight`. -/
theorem prime_indicator_dirichlet_term_at_p
    (s : ℂ) (n : ℕ) :
    ((Real.log ((p n : ℕ) : ℝ) * primeIndicator (p n) : ℝ) : ℂ)
        * ((p n : ℕ) : ℂ) ^ (-s)
      =
    primeDirichletWeight s n := by
  simp [primeIndicator, p_prime n, primeDirichletWeight]

/-- Nonterminal exact rewrite: a nonprime value contributes zero to the value-indexed
prime Dirichlet channel.  This is a local support fact, not a convergence assertion. -/
theorem prime_indicator_dirichlet_term_of_not_prime
    {s : ℂ} {q : ℕ} (hq : ¬ q.Prime) :
    ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        * (q : ℂ) ^ (-s)
      =
    0 := by
  simp [primeIndicator, hq]

/-- Nonterminal exact bridge: the value-indexed prime support Dirichlet series is exactly
the canonical `Nat.nth Nat.Prime` prime sequence series.  This is a pure reindexing through
Mathlib's `Nat.Subtype.orderIsoOfNat`; it assumes no analytic continuation and no zero
statement. -/
theorem prime_enumeration_dirichlet_reindexing
    {s : ℂ} (_hs : 1 < s.re) :
    (∑' q : ℕ,
      ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        * (q : ℂ) ^ (-s))
      =
    ∑' n : ℕ, primeDirichletWeight s n := by
  let primeSet : Set ℕ := {q : ℕ | q.Prime}
  let F : ℕ → ℂ := fun q => (Real.log (q : ℝ) : ℂ) * (q : ℂ) ^ (-s)
  have hleft :
      (∑' q : ℕ,
        ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
          * (q : ℂ) ^ (-s))
        = ∑' q : ℕ, primeSet.indicator F q := by
    apply tsum_congr
    intro q
    by_cases hq : q.Prime
    · simp [primeSet, F, primeIndicator, hq]
    · simp [primeSet, F, primeIndicator, hq]
  rw [hleft]
  rw [← tsum_subtype primeSet F]
  haveI : Infinite primeSet := Set.Infinite.to_subtype Nat.infinite_setOf_prime
  let e : ℕ ≃ primeSet := (Nat.Subtype.orderIsoOfNat primeSet).toEquiv
  have heq : (∑' x : primeSet, F x) = ∑' n : ℕ, F (e n) := by
    exact (Equiv.tsum_eq e (fun x : primeSet => F x)).symm
  rw [heq]
  apply tsum_congr
  intro n
  have hp : ((e n : primeSet) : ℕ) = p n := by
    change ((Nat.Subtype.orderIsoOfNat primeSet) n : ℕ) = p n
    rw [← Nat.nth_apply_eq_orderIsoOfNat
      (p := Nat.Prime) Nat.infinite_setOf_prime n]
    rfl
  change F (e n) = primeDirichletWeight s n
  rw [show F (e n) = F (p n) from congrArg F hp]
  simp [F, primeDirichletWeight]

end RhGap
