/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CUPrimeChannelCompletion

/-!
# Tour 10CV / Round 26-CV — Möbius tower no-go

This file proves that no finite weighting of the "Möbius tower" floors `m ≥ 2`
(i.e. finite sums `∑ m ∈ F, w m * negLogDerivRiemannZeta (m * z)`, of which the classical
Möbius-weighted tower `∑ μ(m) * (-ζ'/ζ)(m·s)` is a special case) can remove the simple pole
carried by the `m = 1` floor `negLogDerivRiemannZeta` at a hypothetical zeta zero `ρ` with
`Re(ρ) > 1/2`.

The mechanism is elementary: for `Re(z) > 1/2` and `m ≥ 2` we have `Re(m·z) = m · Re(z) > 1`,
so `ζ(m·z) ≠ 0` (Euler product) and `m·z ≠ 1`, hence `-ζ'/ζ` is analytic at `m·z`, hence
`z ↦ negLogDerivRiemannZeta (m·z)` is analytic at every such `z`. A finite weighted sum of
analytic functions is analytic, and an analytic summand can only raise, never lower, the
meromorphic order of a sum against a strictly more negative pole
(`meromorphicOrderAt_add_eq_left_of_lt`). Consequently the `m = 1` floor's simple pole
(`meromorphicOrderAt_neg_logDeriv_riemannZeta_zero`) survives untouched, whether the tower
weights `w` are the Möbius function or any other finite weighting.

This is a NO-GO result about the Möbius tower as a route to cancelling the `m = 1` pole. It
assumes NO Riemann hypothesis, NO zero-freeness of `ζ` in the strip `1/2 < Re(s) < 1`, and NO
boundary-vanishing hypothesis: the hypothesis `hρ : riemannZeta ρ = 0` together with
`hre : 1/2 < ρ.re` is exactly the same hypothetical right-half zero already used throughout the
CP/CU prime-channel layer, carried here without any change in strength.
-/

open Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-- For `m ≥ 2` and `Re(z) > 1/2`, the rescaled floor `z ↦ negLogDerivRiemannZeta (m * z)` is
analytic at `z`: `Re(m*z) = m * Re(z) > 1`, so `ζ` is nonvanishing and analytic there, and
`-ζ'/ζ` is analytic at a point of nonvanishing analyticity away from the pole at `1`. -/
theorem analyticAt_negLogDerivRiemannZeta_scaled
    (m : ℕ) (hm : 2 ≤ m) {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ (fun z : ℂ => negLogDerivRiemannZeta ((m : ℂ) * z)) s := by
  have hmul : AnalyticAt ℂ (fun z : ℂ => (m : ℂ) * z) s :=
    analyticAt_const.mul analyticAt_id
  have hre_eq : ((m : ℂ) * s).re = (m : ℝ) * s.re := by
    simp [Complex.mul_re]
  have hmge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hre_gt : 1 < ((m : ℂ) * s).re := by
    rw [hre_eq]
    nlinarith
  have hre_ne_one : (m : ℂ) * s ≠ 1 := by
    intro hcontra
    have : ((m : ℂ) * s).re = (1 : ℂ).re := by rw [hcontra]
    simp only [Complex.one_re] at this
    rw [this] at hre_gt
    norm_num at hre_gt
  have hz_ne_zero : riemannZeta ((m : ℂ) * s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re hre_gt
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) ((m : ℂ) * s) :=
    analyticAt_logDeriv_riemannZeta hre_ne_one hz_ne_zero
  have hneg : AnalyticAt ℂ (fun z : ℂ => -logDeriv riemannZeta z) ((m : ℂ) * s) :=
    hlog.neg
  have hcomp :
      AnalyticAt ℂ ((fun z : ℂ => -logDeriv riemannZeta z) ∘ (fun z : ℂ => (m : ℂ) * z)) s :=
    hneg.comp hmul
  have hfun_eq :
      ((fun z : ℂ => -logDeriv riemannZeta z) ∘ (fun z : ℂ => (m : ℂ) * z))
        = (fun z : ℂ => negLogDerivRiemannZeta ((m : ℂ) * z)) := by
    funext z
    simp [Function.comp, negLogDerivRiemannZeta]
  rwa [hfun_eq] at hcomp

/-- A finite weighted sum over any finite index set `F` of floors `m ≥ 2` is analytic at every
`s` with `Re(s) > 1/2`. -/
theorem analyticAt_moebiusTowerFiniteTail
    (w : ℕ → ℂ) (F : Finset ℕ) (hF : ∀ m ∈ F, 2 ≤ m) {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ
      (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) s := by
  classical
  induction F using Finset.induction with
  | empty => simpa using analyticAt_const
  | insert a T haT ih =>
    have hFa : ∀ m ∈ T, 2 ≤ m := fun m hm => hF m (Finset.mem_insert_of_mem hm)
    have ihT := ih hFa
    have haF : 2 ≤ a := hF a (Finset.mem_insert_self a T)
    have hAna :
        AnalyticAt ℂ (fun z : ℂ => w a * negLogDerivRiemannZeta ((a : ℂ) * z)) s :=
      analyticAt_const.mul (analyticAt_negLogDerivRiemannZeta_scaled a haF hs)
    have hSum := hAna.add ihT
    have heq :
        (fun z : ℂ => ∑ m ∈ insert a T, w m * negLogDerivRiemannZeta ((m : ℂ) * z))
          = (fun z : ℂ => w a * negLogDerivRiemannZeta ((a : ℂ) * z)
              + ∑ m ∈ T, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) := by
      funext z
      rw [Finset.sum_insert haT]
    rw [heq]
    exact hSum

/-- **Möbius tower no-go.** At a hypothetical zeta zero `ρ` with `Re(ρ) > 1/2`, no finite
weighted combination of floors `m ≥ 2` can remove the simple pole carried by the `m = 1` floor:
the sum still has meromorphic order `-1` at `ρ`. -/
theorem meromorphicOrderAt_moebiusTower_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re)
    (w : ℕ → ℂ) (F : Finset ℕ) (hF : ∀ m ∈ F, 2 ≤ m) :
    meromorphicOrderAt
      (fun z : ℂ => negLogDerivRiemannZeta z
        + ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ
      = ((-1 : ℤ) : WithTop ℤ) := by
  have hTailAna :
      AnalyticAt ℂ
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    analyticAt_moebiusTowerFiniteTail w F hF hre
  have hTailMero :
      MeromorphicAt
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    hTailAna.meromorphicAt
  have hTailNonneg :
      0 ≤ meromorphicOrderAt
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    hTailAna.meromorphicOrderAt_nonneg
  have hnegOneLtZero : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hMainOrder :
      meromorphicOrderAt negLogDerivRiemannZeta ρ = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_neg_logDeriv_riemannZeta_zero hρ
  have hlt :
      meromorphicOrderAt negLogDerivRiemannZeta ρ
        < meromorphicOrderAt
            (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ := by
    rw [hMainOrder]
    exact lt_of_lt_of_le hnegOneLtZero hTailNonneg
  have horder :=
    meromorphicOrderAt_add_eq_left_of_lt
      (f₁ := negLogDerivRiemannZeta)
      (f₂ := fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z))
      hTailMero hlt
  rwa [hMainOrder] at horder

/-- **Möbius tower no-go, prime-channel form.** The same statement with the `m = 1` floor
replaced by the already compiled exact prime-channel continuation
`primeGrammarChannelContinuation`, which itself carries order `-1` at any hypothetical right-half
zero (`meromorphicOrderAt_primeGrammarChannelContinuation_zero`). No finite Möbius-tower
weighting of floors `m ≥ 2` can cancel this pole either. -/
theorem meromorphicOrderAt_moebiusTower_sub_primePowerCorrection_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re)
    (w : ℕ → ℂ) (F : Finset ℕ) (hF : ∀ m ∈ F, 2 ≤ m) :
    meromorphicOrderAt
      (fun z : ℂ => primeGrammarChannelContinuation z
        + ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ
      = ((-1 : ℤ) : WithTop ℤ) := by
  have hTailAna :
      AnalyticAt ℂ
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    analyticAt_moebiusTowerFiniteTail w F hF hre
  have hTailMero :
      MeromorphicAt
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    hTailAna.meromorphicAt
  have hTailNonneg :
      0 ≤ meromorphicOrderAt
        (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ :=
    hTailAna.meromorphicOrderAt_nonneg
  have hnegOneLtZero : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hMainOrder :
      meromorphicOrderAt primeGrammarChannelContinuation ρ = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_primeGrammarChannelContinuation_zero hρ hre
  have hlt :
      meromorphicOrderAt primeGrammarChannelContinuation ρ
        < meromorphicOrderAt
            (fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z)) ρ := by
    rw [hMainOrder]
    exact lt_of_lt_of_le hnegOneLtZero hTailNonneg
  have horder :=
    meromorphicOrderAt_add_eq_left_of_lt
      (f₁ := primeGrammarChannelContinuation)
      (f₂ := fun z : ℂ => ∑ m ∈ F, w m * negLogDerivRiemannZeta ((m : ℂ) * z))
      hTailMero hlt
  rwa [hMainOrder] at horder

end RhGap

#check RhGap.analyticAt_negLogDerivRiemannZeta_scaled
#check RhGap.analyticAt_moebiusTowerFiniteTail
#check RhGap.meromorphicOrderAt_moebiusTower_zero
#check RhGap.meromorphicOrderAt_moebiusTower_sub_primePowerCorrection_zero

#print axioms RhGap.analyticAt_negLogDerivRiemannZeta_scaled
#print axioms RhGap.analyticAt_moebiusTowerFiniteTail
#print axioms RhGap.meromorphicOrderAt_moebiusTower_zero
#print axioms RhGap.meromorphicOrderAt_moebiusTower_sub_primePowerCorrection_zero
