/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DCCoboundaryContinuation
import RhGapCriterion.Round26COPrimeHarmonicBoundaryReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tour 26-DD — the coboundary channel's real majorant series converges

`Round26DCCoboundaryContinuation.lean` (`Round26DC`) proved the exact Abel identity for the
coboundary channel's block partial sums (`coboundaryChannel_sum_by_parts`) and the pointwise
`cpow` mean-value bound (`norm_cpow_neg_sub_le`), but reported honestly that TARGET 3 — a genuine
`CauchySeq` statement for the channel's partial sums on `0 < Re s` — was **not reached**, because
turning those two ingredients into an actual tail-smallness estimate needs a summability
statement for the REAL majorant series

    ∑ n, (p n : ℝ) ^ (-sigma - 1) * ((p (n+1) : ℝ) - p n) * Real.log (p n)

on `0 < sigma`. This module supplies exactly that missing analytic estimate, and nothing else.

## What is proved

* `majorant_term_le_integral` — each term of the majorant series is bounded by (a constant times)
  the integral of a nearby comparison function `t ↦ t ^ (-sigma-1) * log t` over the prime gap
  `[p n, p (n+1)]`. The route is Bertrand's postulate transported to the prime sequence
  (`RhGap.p_succ_le_two_mul`, already compiled unconditionally in `Basic.lean` — **not** carried
  as a hypothesis here): on `t ∈ [p n, p (n+1)]` Bertrand gives `t ≤ p (n+1) ≤ 2 * p n`, hence
  `p n ≥ t / 2`, hence (since `-sigma-1 < 0`) `(p n) ^ (-sigma-1) ≤ (t/2) ^ (-sigma-1)
  = 2 ^ (sigma+1) * t ^ (-sigma-1)`, and `log (p n) ≤ log t` since `p n ≤ t`; both factors are
  nonnegative so the two one-sided bounds multiply.
* `integrableOn_log_mul_rpow` — the comparison function `t ↦ t ^ (-sigma-1) * log t` is
  integrable on `Ioi 1` for every `sigma > 0`. This is UNCONDITIONAL, independent of Bertrand: the
  exact idiom already used in `Round26COPrimeHarmonicBoundaryReduction.lean`
  (`primePowerCorrectionMellin_integrableOn_re_gt_half`) to absorb a `log` factor into a strictly
  smaller power via `Real.log_le_rpow_div`, landing a majorant power with exponent `< -1` handled
  by `integrableOn_Ioi_rpow_of_lt`.
* `summable_coboundary_majorant` — the real majorant series itself is `Summable` on every
  `sigma > 0`. Route: the prime-gap intervals `[p n, p (n+1)]` for `n ≥ 1` are pairwise interior-
  disjoint and contained in `Ioi 1` (since `p 1 = 3 > 1` and `p` is strictly increasing), so by
  `majorant_term_le_integral` the partial sums of the majorant series, from index `1`, are bounded
  above by `2 ^ (sigma+1)` times the total integral of the (nonnegative) comparison function over
  `Ioi 1`, which is finite by `integrableOn_log_mul_rpow`. Every term of the majorant series is
  nonnegative, so `summable_of_sum_range_le` closes it.

## What is explicitly NOT done here

Assembling this into the actual missing TARGET 3 of `Round26DC` (a `CauchySeq` statement for the
coboundary channel's complex partial sums `F N s`) is a FURTHER step not attempted in this module:
it additionally needs (a) the index reconciliation between `Round26DAContactDefectWelding.lean`'s
`Ico 2`-based partial sums `C N` and `Round26DC`'s `range`-based `daCumulativeC`, and (b) folding
this real majorant bound together with `norm_cpow_neg_sub_le` and
`coboundaryChannel_sum_by_parts` into an actual Cauchy-criterion argument on the block sums. Both
are left open.

Even a hypothetical full closure of that further step (genuine analytic continuation of the
coboundary channel to all of `Re(s) > 0`) would only eliminate ONE of the four sector coordinates
as a carrier of the Round26CP right-half pole
(`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero`). It says nothing about the
cross channel (`RhGap.cross_not_coboundary`, `Round26CWTowerContactRigidity.lean`) or the global
channel (`Round26CUPrimeChannelCompletion.lean`), and does not close LOCK-H. LOCK-H remains OPEN
and `RIEMANN_HYPOTHESIS_PROVED` remains `false`.

## Scope discipline

No hypothesis is assumed anywhere in this file about `RH`, zero-freeness, boundary vanishing,
`W`, `N`, `N'(1/2,T)`, or any energy quantity. Bertrand's postulate for the prime sequence
(`p (n+1) ≤ 2 * p n`) is used, but it is `RhGap.p_succ_le_two_mul`, an already-compiled
UNCONDITIONAL theorem in this repository (`Basic.lean`, itself from
`Nat.exists_prime_lt_and_le_two_mul`), not a new hypothesis introduced here.
-/

noncomputable section

open Finset MeasureTheory Set

namespace RhGap

/-! ## TARGET 1 — the pointwise integral comparison -/

/-- **Each majorant term is dominated by a comparison integral over the prime gap.** For
`sigma > 0` and `n ≥ 1`, using Bertrand's postulate `p (n+1) ≤ 2 * p n`
(`RhGap.p_succ_le_two_mul`, already compiled unconditionally). -/
theorem majorant_term_le_integral {sigma : ℝ} (hsig : 0 < sigma) {n : ℕ} (hn : 1 ≤ n) :
    (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - p n) * Real.log (p n)
      ≤ 2 ^ (sigma + 1) * ∫ t in (p n : ℝ)..(p (n + 1) : ℝ), t ^ (-sigma - 1) * Real.log t := by
  set a : ℝ := (p n : ℝ) with ha
  set b : ℝ := (p (n + 1) : ℝ) with hb
  have hpnpos : (0 : ℝ) < a := by
    rw [ha]; exact_mod_cast (p_prime n).pos
  have hle : a ≤ b := by
    rw [ha, hb]; exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
  have hbertR : b ≤ 2 * a := by
    rw [ha, hb]; exact_mod_cast p_succ_le_two_mul n
  -- the constant comparator
  set C : ℝ := a ^ (-sigma - 1) * Real.log a with hCdef
  -- the ceiling function
  set G : ℝ → ℝ := fun t => 2 ^ (sigma + 1) * (t ^ (-sigma - 1) * Real.log t) with hGdef
  have hpoint : ∀ t ∈ Set.Icc a b, C ≤ G t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hpnpos ht1
    have ht2a : t ≤ 2 * a := le_trans ht2 hbertR
    have hhalf : t / 2 ≤ a := by linarith
    have hhalfpos : (0 : ℝ) < t / 2 := by linarith
    have hzle : (-sigma - 1 : ℝ) ≤ 0 := by linarith
    have hstep : a ^ (-sigma - 1) ≤ (t / 2) ^ (-sigma - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalfpos hhalf hzle
    have hdiv : (t / 2) ^ (-sigma - 1) = t ^ (-sigma - 1) / (2 : ℝ) ^ (-sigma - 1) :=
      Real.div_rpow htpos.le (by norm_num) (-sigma - 1)
    have hinv : (2 : ℝ) ^ (-sigma - 1) = ((2 : ℝ) ^ (sigma + 1))⁻¹ := by
      rw [show (-sigma - 1 : ℝ) = -(sigma + 1) by ring]
      exact Real.rpow_neg (by norm_num) _
    have heq : (t / 2) ^ (-sigma - 1) = 2 ^ (sigma + 1) * t ^ (-sigma - 1) := by
      rw [hdiv, hinv, div_eq_mul_inv, inv_inv]
      ring
    have hCle : a ^ (-sigma - 1) ≤ 2 ^ (sigma + 1) * t ^ (-sigma - 1) := heq ▸ hstep
    have hloga_le : Real.log a ≤ Real.log t := Real.log_le_log hpnpos (ht1)
    have hloga_nonneg : (0 : ℝ) ≤ Real.log a := by
      rw [ha]
      have : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast two_le_p n
      have hlog2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact le_trans hlog2 (Real.log_le_log (by norm_num) this)
    have haC_nonneg : (0 : ℝ) ≤ a ^ (-sigma - 1) := (Real.rpow_pos_of_pos hpnpos _).le
    have hRHS_nonneg : (0 : ℝ) ≤ 2 ^ (sigma + 1) * t ^ (-sigma - 1) :=
      mul_nonneg (by positivity) (Real.rpow_pos_of_pos htpos _).le
    calc C = a ^ (-sigma - 1) * Real.log a := hCdef
      _ ≤ (2 ^ (sigma + 1) * t ^ (-sigma - 1)) * Real.log t :=
          mul_le_mul hCle hloga_le hloga_nonneg hRHS_nonneg
      _ = G t := by rw [hGdef]; ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-sigma - 1) * Real.log t) (Set.Icc a b) := by
    have hcont1 : ContinuousOn (fun t : ℝ => t ^ (-sigma - 1)) (Set.Icc a b) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact (lt_of_lt_of_le hpnpos ht.1).ne'
    have hcont2 : ContinuousOn Real.log (Set.Icc a b) := by
      apply Real.continuousOn_log.mono
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (lt_of_lt_of_le hpnpos ht.1).ne'
    exact hcont1.mul hcont2
  have hgint : IntervalIntegrable (fun t : ℝ => t ^ (-sigma - 1) * Real.log t) volume a b :=
    hcont.intervalIntegrable_of_Icc hle
  have hGint : IntervalIntegrable G volume a b := by
    have := hgint.const_mul (2 ^ (sigma + 1) : ℝ)
    simpa [hGdef, mul_assoc] using this
  have hCint : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hle hCint hGint hpoint
  have hCval : (∫ _ in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const]; ring
  have hGval : (∫ t in a..b, G t)
      = 2 ^ (sigma + 1) * ∫ t in a..b, t ^ (-sigma - 1) * Real.log t := by
    rw [hGdef]
    exact intervalIntegral.integral_const_mul _ _
  rw [hCval, hGval] at hmono
  have : C * (b - a) = a ^ (-sigma - 1) * (b - a) * Real.log a := by rw [hCdef]; ring
  rw [this] at hmono
  linarith [hmono]

/-! ## TARGET 2 — integrability of the majorant comparison function on `Ioi 1` -/

/-- **The comparison function `t ↦ t ^ (-sigma-1) * log t` is integrable on `Ioi 1`,
unconditionally, for every `sigma > 0`.** Same idiom as
`primePowerCorrectionMellin_integrableOn_re_gt_half` (`Round26COPrimeHarmonicBoundaryReduction`):
absorb `log t` into a strictly smaller power `t ^ delta` (`Real.log_le_rpow_div`), landing a
majorant power with exponent `< -1`, handled by `integrableOn_Ioi_rpow_of_lt`. -/
theorem integrableOn_log_mul_rpow {sigma : ℝ} (hsig : 0 < sigma) :
    IntegrableOn (fun t : ℝ => t ^ (-sigma - 1) * Real.log t) (Set.Ioi (1 : ℝ)) volume := by
  set delta : ℝ := sigma / 2 with hdeltadef
  have hdeltapos : 0 < delta := by rw [hdeltadef]; linarith
  set A : ℝ := 1 / delta with hAdef
  have hAnonneg : 0 ≤ A := by rw [hAdef]; positivity
  have hexp_lt : -sigma - 1 + delta < -1 := by rw [hdeltadef]; linarith
  have hmaj_int : IntegrableOn (fun t : ℝ => A * t ^ (-sigma - 1 + delta))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp_lt one_pos).const_mul A
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (-sigma - 1) * Real.log t)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-sigma - 1) * Real.log t) (Set.Ioi (1 : ℝ)) := by
      have hcont1 : ContinuousOn (fun t : ℝ => t ^ (-sigma - 1)) (Set.Ioi (1 : ℝ)) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro t ht
        left
        exact (lt_trans zero_lt_one ht).ne'
      have hcont2 : ContinuousOn Real.log (Set.Ioi (1 : ℝ)) := by
        apply Real.continuousOn_log.mono
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_trans zero_lt_one ht).ne'
      exact hcont1.mul hcont2
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine MeasureTheory.Integrable.mono' hmaj_int hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have ht1 : (1 : ℝ) ≤ t := ht.le
  have hlog_le : Real.log t ≤ A * t ^ delta := by
    have h := Real.log_le_rpow_div htpos.le hdeltapos
    rw [hAdef]
    calc Real.log t ≤ t ^ delta / delta := h
      _ = (1 / delta) * t ^ delta := by ring
  have hlog_nonneg : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht1
  have hpow_nonneg : (0 : ℝ) ≤ t ^ (-sigma - 1) := (Real.rpow_pos_of_pos htpos _).le
  have hstep : t ^ (-sigma - 1) * Real.log t ≤ t ^ (-sigma - 1) * (A * t ^ delta) :=
    mul_le_mul_of_nonneg_left hlog_le hpow_nonneg
  have heq : t ^ (-sigma - 1) * (A * t ^ delta) = A * t ^ (-sigma - 1 + delta) := by
    rw [Real.rpow_add htpos]
    ring
  have habs : ‖t ^ (-sigma - 1) * Real.log t‖ = t ^ (-sigma - 1) * Real.log t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow_nonneg hlog_nonneg)]
  rw [habs]
  calc t ^ (-sigma - 1) * Real.log t ≤ t ^ (-sigma - 1) * (A * t ^ delta) := hstep
    _ = A * t ^ (-sigma - 1 + delta) := heq

/-! ## TARGET 3 — summability of the coboundary majorant series -/

/-- **The real majorant series for the coboundary channel converges, for every `sigma > 0`.**
This is the analytic estimate `Round26DC`'s TARGET 3 identified as missing. Route: every term is
nonnegative; the prime-gap intervals `[p n, p (n+1)]` for `n ≥ 1` are pairwise interior-disjoint
and contained in `Ioi 1`; `majorant_term_le_integral` bounds each term by (a fixed constant times)
the integral of the comparison function over its own interval; the disjoint intervals' integrals
telescope (`intervalIntegral.sum_integral_adjacent_intervals_Ico`) into the integral over
`[p 1, p N]`, which is bounded by the total (finite, by `integrableOn_log_mul_rpow`) integral over
`Ioi 1`. Bounded nonnegative partial sums give `Summable` (`summable_of_sum_range_le`). -/
theorem summable_coboundary_majorant {sigma : ℝ} (hsig : 0 < sigma) :
    Summable (fun n : ℕ =>
      (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * Real.log (p n)) := by
  set f : ℕ → ℝ := fun n =>
    (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * Real.log (p n) with hfdef
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    have h1 : (0 : ℝ) ≤ (p n : ℝ) ^ (-sigma - 1) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime n).pos) _).le
    have h2 : (0 : ℝ) ≤ (p (n + 1) : ℝ) - (p n : ℝ) := by
      have hmono : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
      linarith
    have h3 : (0 : ℝ) ≤ Real.log (p n) := by
      have hpn1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast (two_le_p n).trans' (by norm_num)
      exact Real.log_nonneg hpn1
    rw [hfdef]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  set G : ℝ → ℝ := fun t => t ^ (-sigma - 1) * Real.log t with hGdef
  have hGint : IntegrableOn G (Set.Ioi (1 : ℝ)) volume := integrableOn_log_mul_rpow hsig
  have hG_nonneg_on : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ G t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_trans zero_lt_one ht
    exact mul_nonneg (Real.rpow_pos_of_pos htpos _).le (Real.log_nonneg ht.le)
  set I : ℝ := ∫ t in Set.Ioi (1 : ℝ), G t with hIdef
  have hI_nonneg : 0 ≤ I := by
    rw [hIdef]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi hG_nonneg_on
  set c : ℝ := f 0 + 2 ^ (sigma + 1) * I with hcdef
  have hc_nonneg : 0 ≤ c := by
    rw [hcdef]
    have hf0 := hf_nonneg 0
    have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ (sigma + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have : 0 ≤ 2 ^ (sigma + 1) * I := mul_nonneg h2s hI_nonneg
    linarith
  refine summable_of_sum_range_le (c := c) hf_nonneg (fun N => ?_)
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simpa using hc_nonneg
  · rw [Finset.sum_range_eq_add_Ico f hNpos]
    have hstep1 : ∑ n ∈ Finset.Ico 1 N, f n
        ≤ 2 ^ (sigma + 1) * ∑ n ∈ Finset.Ico 1 N, ∫ t in (p n : ℝ)..(p (n + 1) : ℝ), G t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      exact majorant_term_le_integral hsig hn1
    have hcont : ∀ n, ContinuousOn G (Set.Icc (p n : ℝ) (p (n + 1) : ℝ)) := by
      intro n
      have hpnpos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (p_prime n).pos
      have hcont1 :
          ContinuousOn (fun t : ℝ => t ^ (-sigma - 1)) (Set.Icc (p n : ℝ) (p (n + 1) : ℝ)) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro t ht
        left
        exact (lt_of_lt_of_le hpnpos ht.1).ne'
      have hcont2 : ContinuousOn Real.log (Set.Icc (p n : ℝ) (p (n + 1) : ℝ)) := by
        apply Real.continuousOn_log.mono
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hpnpos ht.1).ne'
      rw [hGdef]
      exact hcont1.mul hcont2
    have hintegrable : ∀ n, IntervalIntegrable G volume (p n : ℝ) (p (n + 1) : ℝ) := by
      intro n
      have hle : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
      exact (hcont n).intervalIntegrable_of_Icc hle
    have htelescope : ∑ n ∈ Finset.Ico 1 N, ∫ t in (p n : ℝ)..(p (n + 1) : ℝ), G t
        = ∫ t in (p 1 : ℝ)..(p N : ℝ), G t := by
      exact intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n => (p n : ℝ))
        (μ := volume) (f := G) hNpos (fun k _ => hintegrable k)
    rw [htelescope] at hstep1
    have hle1N : (p 1 : ℝ) ≤ (p N : ℝ) := by
      exact_mod_cast (p_strictMono.monotone (Nat.one_le_iff_ne_zero.mpr hNpos.ne'))
    have hp1 : (1 : ℝ) < (p 1 : ℝ) := by
      have h2p0 : (2 : ℕ) ≤ p 0 := two_le_p 0
      have hp01 : p 0 < p 1 := p_strictMono (Nat.lt_succ_self 0)
      have : (1 : ℕ) < p 1 := by omega
      exact_mod_cast this
    have hsub : Set.Ioc (p 1 : ℝ) (p N : ℝ) ⊆ Set.Ioi (1 : ℝ) := by
      intro t ht
      exact lt_trans hp1 ht.1
    have hsubset : Set.Ioc (p 1 : ℝ) (p N : ℝ) ≤ᵐ[volume] Set.Ioi (1 : ℝ) := hsub.eventuallyLE
    have hG_ae_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] G := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hG_nonneg_on t ht
    have hintsub : (∫ t in (p 1 : ℝ)..(p N : ℝ), G t) ≤ I := by
      rw [intervalIntegral.integral_of_le hle1N, hIdef]
      exact MeasureTheory.setIntegral_mono_set hGint hG_ae_nonneg hsubset
    have : ∑ n ∈ Finset.Ico 1 N, f n ≤ 2 ^ (sigma + 1) * I := by
      calc ∑ n ∈ Finset.Ico 1 N, f n
          ≤ 2 ^ (sigma + 1) * ∫ t in (p 1 : ℝ)..(p N : ℝ), G t := hstep1
        _ ≤ 2 ^ (sigma + 1) * I := by
            apply mul_le_mul_of_nonneg_left hintsub
            exact (Real.rpow_pos_of_pos (by norm_num) _).le
    calc f 0 + ∑ n ∈ Finset.Ico 1 N, f n ≤ f 0 + 2 ^ (sigma + 1) * I := by linarith
      _ = c := by rw [hcdef]

end RhGap

#check RhGap.majorant_term_le_integral
#check RhGap.integrableOn_log_mul_rpow
#check RhGap.summable_coboundary_majorant

#print axioms RhGap.majorant_term_le_integral
#print axioms RhGap.integrableOn_log_mul_rpow
#print axioms RhGap.summable_coboundary_majorant
