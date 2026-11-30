/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26B4GrammarSpectralSectors

/-!
# Tour 26-CY — the oriented coboundary direction of the four-sector grammar is logarithmic

`Round26B4GrammarSpectralSectors.lean` proves the exact pointwise identity

  `grammarTransformIndicator Transform6.tau15 n - grammarTransformIndicator Transform6.tau51 n
     = grammarPotentialV2 (p (n+1) % 6) - grammarPotentialV2 (p n % 6)`

i.e. the `tau15`/`tau51` difference is an exact coboundary of the bounded potential
`grammarPotentialV2 (p n % 6) ∈ {0,1}`. This module weights that coboundary by
`Real.log (p n)` (the natural weight coming from the prime-Dirichlet carrier) and proves,
by an explicit finite summation-by-parts (Abel) identity, that the resulting weighted partial
sum is bounded by `2 * Real.log (p N)`.

## What this shows and does not show

1. (Logarithmic direction, unconditional.) The oriented `tau15`/`tau51` coboundary direction
   of the four-sector prime grammar, weighted by `log p`, grows at most like `log (p N)` —
   TARGET 2 / TARGET 3 below. Meanwhile the ambient prime-Dirichlet carrier this weighted sum
   sits inside is of order `sqrt x`. A direction bounded by `log x` inside a carrier of order
   `sqrt x` is extinct at every useful order: it can never by itself supply the size needed to
   move `N'(1/2,T)`. Numerically (measured independently of this file, NOT formalized here)
   the actual weighted partial sum is of size roughly `0.6 * log x` up to `x = 10^6`, well
   inside the proved bound `2 * log x`.

2. (Fully unconditional, elementary.) The proof uses only: `grammarPotentialV2 s ∈ {0,1}`
   (an immediate case split on its `if`-definition), and monotonicity + nonnegativity of
   `Real.log (p ·)` (from `p_strictMono` and `two_le_p` in `Basic.lean`). It assumes nothing
   about `RH`, no zero-freeness, no boundary-vanishing statement, and no bound on `W`, on
   `N'(1/2,T)`, or on any energy functional. It does not touch, weaken, or reuse the LOCK-H
   gate at all.

3. (Scope: this is the coboundary direction only.) By the already-compiled
   `RhGap.cross_not_coboundary` (Tour 26-CW, `Round26CWTowerContactRigidity.lean`) the
   *cross* channel `tau15 + tau51` is not itself a coboundary of any potential, so this bound
   says nothing about the cross direction, and nothing about any global/total direction that
   mixes cross and coboundary parts. LOCK-H remains OPEN; RH is NOT proved.
-/

noncomputable section

open Finset

namespace RhGap

/-! ## TARGET 0 — helper facts about `grammarPotentialV2 (p n % 6)` and `Real.log (p ·)` -/

/-- `grammarPotentialV2 (p n % 6)`, cast to `ℝ`, is always `0` or `1`. This needs no
hypothesis on `n`: `grammarPotentialV2` is defined by an unconditional `if`. This is the
disjunction form of the already-compiled `[0,1]`-membership fact
`RhGap.grammarPotentialV2_prime_mem_zero_one` (`Round26B2B3ATCoboundary.lean`); it is stated
here under a distinct name (`_eq_zero_or_one`) to avoid re-declaring that existing lemma. -/
theorem grammarPotentialV2_prime_eq_zero_or_one (n : ℕ) :
    (grammarPotentialV2 (p n % 6) : ℝ) = 0 ∨ (grammarPotentialV2 (p n % 6) : ℝ) = 1 := by
  unfold grammarPotentialV2
  split
  · right; norm_num
  · left; norm_num

/-- `Real.log (p ·)` is monotone: uses `p_strictMono.monotone` for `p m ≤ p n` and
`two_le_p` for positivity of `p m`. -/
theorem log_p_monotone {m n : ℕ} (h : m ≤ n) :
    Real.log (p m) ≤ Real.log (p n) := by
  have hpos : (0 : ℝ) < (p m : ℝ) := by
    have := two_le_p m
    exact_mod_cast (by omega : 0 < p m)
  have hle : (p m : ℝ) ≤ (p n : ℝ) := by exact_mod_cast p_strictMono.monotone h
  exact Real.log_le_log hpos hle

/-- `Real.log (p n) ≥ 0` since `p n ≥ 2 ≥ 1`. -/
theorem log_p_nonneg (n : ℕ) : 0 ≤ Real.log (p n) := by
  have h2 : (2 : ℕ) ≤ p n := two_le_p n
  have h1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast (by omega : 1 ≤ p n)
  exact Real.log_nonneg h1

/-! ## Telescoping helper -/

private theorem telescope_log_p (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Ico 3 N, (Real.log (p k) - Real.log (p (k - 1)))
      = Real.log (p (N - 1)) - Real.log (p 2) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hrw : ∀ k : ℕ, Real.log (p (3 + k)) - Real.log (p (3 + k - 1))
      = Real.log (p (2 + (k + 1))) - Real.log (p (2 + k)) := by
    intro k
    have e1 : 3 + k = 2 + (k + 1) := by omega
    have e2 : 3 + k - 1 = 2 + k := by omega
    rw [e2, e1]
  simp only [hrw]
  rw [Finset.sum_range_sub (fun j => Real.log (p (2 + j))) (N - 3)]
  have e3 : 2 + (N - 3) = N - 1 := by omega
  have e4 : 2 + 0 = 2 := by omega
  rw [e3, e4]

/-! ## TARGET 1 — the summation-by-parts (Abel) identity -/

theorem weighted_grammar_coboundary_sum_by_parts (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Ico 2 N,
        ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
          * Real.log (p n))
      = (grammarPotentialV2 (p N % 6) : ℝ) * Real.log (p (N - 1))
        - (grammarPotentialV2 (p 2 % 6) : ℝ) * Real.log (p 2)
        + ∑ k ∈ Finset.Ico 3 N,
            (grammarPotentialV2 (p k % 6) : ℝ)
              * (Real.log (p (k - 1)) - Real.log (p k)) := by
  induction N, hN using Nat.le_induction with
  | base =>
      simp only [Finset.sum_Ico_succ_top (show (2:ℕ) ≤ 2 by omega), Finset.Ico_self,
        Finset.sum_empty, zero_add]
      ring
  | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ N), ih,
          Finset.sum_Ico_succ_top (by omega : 3 ≤ N)]
      have e1 : N + 1 - 1 = N := by omega
      rw [e1]
      ring

/-! ## TARGET 2 — the headline logarithmic bound -/

theorem abs_weighted_grammar_coboundary_le_two_log_p (N : ℕ) (hN : 3 ≤ N) :
    |∑ n ∈ Finset.Ico 2 N,
        ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
          * Real.log (p n)|
      ≤ 2 * Real.log (p N) := by
  rw [weighted_grammar_coboundary_sum_by_parts N hN]
  set a : ℕ → ℝ := fun n => Real.log (p n) with ha
  set phi : ℕ → ℝ := fun n => (grammarPotentialV2 (p n % 6) : ℝ) with hphi
  have hphi01 : ∀ n, phi n = 0 ∨ phi n = 1 := fun n =>
    grammarPotentialV2_prime_eq_zero_or_one n
  have hphi_nonneg : ∀ n, 0 ≤ phi n := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have hphi_le_one : ∀ n, phi n ≤ 1 := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => log_p_nonneg n
  have ha_mono : ∀ {m n : ℕ}, m ≤ n → a m ≤ a n := fun {m n} h => log_p_monotone h
  -- bound each of the three pieces
  have hN1 : 2 ≤ N - 1 := by omega
  have hb1 : |phi N * a (N - 1)| ≤ a (N - 1) := by
    rw [abs_mul, abs_of_nonneg (ha_nonneg (N - 1))]
    calc |phi N| * a (N - 1) ≤ 1 * a (N - 1) := by
          apply mul_le_mul_of_nonneg_right _ (ha_nonneg (N - 1))
          rcases hphi01 N with h | h <;> rw [h] <;> norm_num
      _ = a (N - 1) := by ring
  have hb2 : |phi 2 * a 2| ≤ a 2 := by
    rw [abs_mul, abs_of_nonneg (ha_nonneg 2)]
    calc |phi 2| * a 2 ≤ 1 * a 2 := by
          apply mul_le_mul_of_nonneg_right _ (ha_nonneg 2)
          rcases hphi01 2 with h | h <;> rw [h] <;> norm_num
      _ = a 2 := by ring
  have hterm_le : ∀ k, |phi k * (a (k - 1) - a k)| ≤ a k - a (k - 1) := by
    intro k
    rw [abs_mul]
    have hdiff_le : a (k - 1) ≤ a k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0]
      · exact ha_mono (by omega)
    have habs : |a (k - 1) - a k| = a k - a (k - 1) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    calc |phi k| * (a k - a (k - 1)) ≤ 1 * (a k - a (k - 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rcases hphi01 k with h | h <;> rw [h] <;> norm_num
      _ = a k - a (k - 1) := by ring
  have hT : |∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)|
      ≤ ∑ k ∈ Finset.Ico 3 N, (a k - a (k - 1)) := by
    calc |∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)|
        ≤ ∑ k ∈ Finset.Ico 3 N, |phi k * (a (k - 1) - a k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 3 N, (a k - a (k - 1)) :=
          Finset.sum_le_sum (fun k _ => hterm_le k)
  have hTel : ∑ k ∈ Finset.Ico 3 N, (a k - a (k - 1)) = a (N - 1) - a 2 := by
    have := telescope_log_p N hN
    simpa [ha] using this
  have hT' : |∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)| ≤ a (N - 1) - a 2 := by
    rw [hTel] at hT; exact hT
  have haN1_le_aN : a (N - 1) ≤ a N := ha_mono (by omega)
  calc |phi N * a (N - 1) - phi 2 * a 2
          + ∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)|
      ≤ |phi N * a (N - 1) - phi 2 * a 2|
          + |∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)| := abs_add_le _ _
    _ ≤ (|phi N * a (N - 1)| + |phi 2 * a 2|)
          + |∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k)| := by
          have := abs_sub (phi N * a (N - 1)) (phi 2 * a 2)
          linarith
    _ ≤ (a (N - 1) + a 2) + (a (N - 1) - a 2) := by
          gcongr
    _ = 2 * a (N - 1) := by ring
    _ ≤ 2 * a N := by linarith

/-! ## TARGET 3 — the same bound stated on the `Transform6` grammar indicators -/

theorem abs_tau15_sub_tau51_weighted_le_two_log_p (N : ℕ) (hN : 3 ≤ N) :
    |∑ n ∈ Finset.Ico 2 N,
        (grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n) * Real.log (p n)|
      ≤ 2 * Real.log (p N) := by
  have hcongr :
      (∑ n ∈ Finset.Ico 2 N,
          (grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n) * Real.log (p n))
        =
      ∑ n ∈ Finset.Ico 2 N,
          ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
            * Real.log (p n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    rw [grammar_tau15_sub_tau51_eq_potential_coboundary hn2]
  rw [hcongr]
  exact abs_weighted_grammar_coboundary_le_two_log_p N hN

end RhGap

#check RhGap.grammarPotentialV2_prime_eq_zero_or_one
#check RhGap.log_p_monotone
#check RhGap.log_p_nonneg
#check RhGap.weighted_grammar_coboundary_sum_by_parts
#check RhGap.abs_weighted_grammar_coboundary_le_two_log_p
#check RhGap.abs_tau15_sub_tau51_weighted_le_two_log_p

#print axioms RhGap.grammarPotentialV2_prime_eq_zero_or_one
#print axioms RhGap.log_p_monotone
#print axioms RhGap.log_p_nonneg
#print axioms RhGap.weighted_grammar_coboundary_sum_by_parts
#print axioms RhGap.abs_weighted_grammar_coboundary_le_two_log_p
#print axioms RhGap.abs_tau15_sub_tau51_weighted_le_two_log_p
