/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DDCoboundaryConvergence

/-!
# Tour 26-DE — the coboundary channel's Dirichlet partial sums are Cauchy on `Re s > 0`

`Round26DCCoboundaryContinuation.lean` (`Round26DC`) proved the exact Abel identity
`coboundaryChannel_sum_by_parts` for the coboundary channel's block sums and the `cpow`
mean-value bound `norm_cpow_neg_sub_le`, but reported that assembling these into an actual
`CauchySeq` statement needed two further ingredients: (a) an index reconciliation between the
`Finset.Ico 2`-based DA bound `abs_tau15_sub_tau51_weighted_le_log_p` and the `Finset.range`-based
`daCumulativeC`, and (b) a summability statement for the real majorant series, which
`Round26DDCoboundaryConvergence.lean` (`Round26DD`) supplied as `summable_coboundary_majorant`.

This module supplies the remaining assembly.

## What is proved

* TARGET 1 (`daCumulativeC_eq_initial_add_Ico`, `daCumulativeC_two_eq`,
  `norm_daCumulativeC_two_le`, `norm_daCumulativeC_le`) — the index reconciliation.
  `daCumulativeC m` (sum over `Finset.range m`, from `Round26DC`) is split into its `n = 0, 1`
  initial block plus the `Finset.Ico 2 m` tail that `abs_tau15_sub_tau51_weighted_le_log_p`
  (`Round26DA`) bounds. The initial block is bounded explicitly, using
  `grammarTransformIndicator_abs_le_one` (bound `1` on each indicator, hence `1` on their
  difference by a direct `if`-split) and `p_zero`/`p_one` (`p 0 = 2`, `p 1 = 3`), by the EXPLICIT
  constant `K := Real.log 2 + Real.log 3`. This gives, for `m ≥ 3`,
  `‖daCumulativeC m‖ ≤ Real.log (p (m - 1)) + K`.

* A companion real majorant summability, `summable_coboundary_companion_majorant`, proved by the
  same Bertrand-postulate integral-comparison route as `Round26DD`'s
  `summable_coboundary_majorant`, but for the plain power `t ↦ t ^ (-sigma-1)` (no `log` factor),
  using `integrableOn_Ioi_rpow_of_lt` directly (exponent `< -1` since `sigma > 0`) instead of the
  `log`-absorption trick. Combined with the DD majorant (via `summable_coboundary_combined_majorant`)
  this gives summability of the exact quantity the block estimate below needs:
  `(p n)^(-sigma-1) * (p(n+1) - p n) * (Real.log (p n) + K)`.

* TARGET 2 (`coboundaryChannel_cauchySeq`) — the actual Cauchy-sequence statement for the
  channel's `Finset.range`-indexed complex partial sums, on every `s` with `0 < Re s`. The route,
  via `Metric.cauchySeq_iff'` (bounding `dist (F n) (F N)` for a chosen anchor `N` and all
  `n ≥ N`, rather than the symmetric two-index form, so that only EVENTUAL smallness — not
  monotonicity — of the boundary majorant is ever needed):
  - `F n - F N = ∑_{j ∈ Ico N n} (coefficient) j` (finite range-difference telescoping).
  - Apply `coboundaryChannel_sum_by_parts` to rewrite this block sum via the Abel identity.
  - Bound the two boundary terms by `norm_cpow_eq_rpow_re_of_pos`, `norm_daCumulativeC_le`, and
    monotonicity of `x ↦ x ^ (-sigma)` in `x > 0` for `sigma > 0`
    (`Real.rpow_le_rpow_of_nonpos`), landing both boundary terms inside
    `g (p (N-1))` and `g (p (n-1))` where `g t := t ^ (-sigma) * (Real.log t + K)`.
  - `g t → 0` as `t → atTop`: `isLittleO_log_rpow_atTop` gives `log =o[atTop] (·^sigma)` (hence
    `t^(-sigma) * log t → 0`), and `t^(-sigma) → 0` via `tendsto_inv_atTop_zero` composed with
    `tendsto_rpow_atTop`. Composed with `tendsto_prime_cast_atTop`
    (`Round26B4ConstellationCollisionRigidity`, already compiled) this gives
    `g (p (n - 1)) → 0` as `n → atTop`.
  - Bound the interior Abel sum by `norm_cpow_neg_sub_le` and `norm_daCumulativeC_le`, landing it
    inside `‖s‖ * ∑_{j ∈ Ico N (n-1)} h j` with `h j := (p j)^(-sigma-1) * (p(j+1) - p j) *
    (Real.log (p j) + K)`, `h ≥ 0`, `Summable h`. The interior partial sum is bounded by the tail
    `∑' k, h (k + N)` (`Summable.sum_le_tsum` after `Finset.sum_Ico_eq_sum_range` reindexing),
    which tends to `0` as `N → atTop` by `tendsto_sum_nat_add` (an UNCONDITIONAL Mathlib fact
    about tails of any sequence into a Hausdorff topological group — it needs no summability
    hypothesis at all, though the finite-sum-vs-tail comparison step does use `Summable h`).
  - Combine the three vanishing pieces with a standard `ε/4 + ε/4 + ε/2 < ε` split.

* TARGET 3 (`exists_coboundaryChannel_limit`) — immediate consequence of `CauchySeq` and
  completeness of `ℂ` (`cauchySeq_tendsto_of_complete`): the channel's partial sums converge to
  SOME limit, for every `s` with `0 < Re s`.

## What this does NOT show

`exists_coboundaryChannel_limit` is POINTWISE convergence in `N` at a FIXED `s`. It is **not**
local uniform convergence in `s`, hence it is **not** analyticity of the limit function on
`{s : 0 < Re s}`. Turning this into an analytic continuation of the coboundary channel (and hence
into any statement about `meromorphicOrderAt` at the Round26CP pole,
`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero`) is a FURTHER step (Weierstrass /
locally-uniform-limit machinery) not attempted here. No consequence about meromorphic order,
poles, or residues is stated in this file.

Even a hypothetical full closure of that further analyticity step would only eliminate ONE of the
four sector coordinates as a carrier of the Round26CP right-half pole. It says nothing about the
cross channel (`RhGap.cross_not_coboundary`, `Round26CWTowerContactRigidity.lean`) or the global
channel (`Round26CUPrimeChannelCompletion.lean`), and does not close LOCK-H. LOCK-H remains OPEN
and `RIEMANN_HYPOTHESIS_PROVED` remains `false`.

## Scope discipline

No hypothesis is assumed anywhere in this file about `RH`, zero-freeness, boundary vanishing,
`W`, `N`, `N'(1/2,T)`, or any energy quantity. Every ingredient (Bertrand's postulate via
`p_succ_le_two_mul`, the DA/DD majorant bounds, `tendsto_prime_cast_atTop`) is an
already-compiled UNCONDITIONAL theorem of this repository. The complex Dirichlet series itself is
NEVER treated via `tsum`/`Summable` (it is not absolutely convergent for `Re s ≤ 1`); only
`Finset.range`/`Finset.Ico` finite sums and `CauchySeq` of the resulting sequence are used for the
complex channel. `Summable`/`tsum` are used only for the auxiliary REAL majorant sequences, which
genuinely are absolutely convergent.
-/

noncomputable section

open Finset MeasureTheory Set Filter Topology Complex

namespace RhGap

/-! ## TARGET 1 — index reconciliation between `daCumulativeC` and the DA `Ico 2` bound -/

/-- **Splitting `daCumulativeC` at `2`.** `daCumulativeC m` (sum over `Finset.range m`) equals its
value at `m = 2` (the `n = 0, 1` initial block) plus the `Finset.Ico 2 m` tail. -/
theorem daCumulativeC_eq_initial_add_Ico (m : ℕ) (hm : 2 ≤ m) :
    daCumulativeC m
      = daCumulativeC 2
        + ∑ n ∈ Finset.Ico 2 m,
            ((grammarTransformIndicator Transform6.tau15 n
                - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
              * (Real.log (p n : ℝ) : ℂ) := by
  unfold daCumulativeC
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact (Finset.sum_Ico_consecutive _ (Nat.zero_le 2) hm).symm

/-- **The initial block, explicitly.** `daCumulativeC 2` is exactly the `n = 0` term plus the
`n = 1` term. -/
theorem daCumulativeC_two_eq :
    daCumulativeC 2
      = ((grammarTransformIndicator Transform6.tau15 0
            - grammarTransformIndicator Transform6.tau51 0 : ℝ) : ℂ) * (Real.log (p 0 : ℝ) : ℂ)
        + ((grammarTransformIndicator Transform6.tau15 1
              - grammarTransformIndicator Transform6.tau51 1 : ℝ) : ℂ)
            * (Real.log (p 1 : ℝ) : ℂ) := by
  unfold daCumulativeC
  rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

/-- The `Transform6.tau15`/`Transform6.tau51` indicator difference is bounded by `1` in absolute
value at every index: both indicators lie in `{0, 1}` and cannot simultaneously equal `1` (a
single `n` has a single `transformOf` value, and `tau15 ≠ tau51`). -/
private theorem tau15_sub_tau51_abs_le_one (n : ℕ) :
    |grammarTransformIndicator Transform6.tau15 n
      - grammarTransformIndicator Transform6.tau51 n| ≤ 1 := by
  unfold grammarTransformIndicator
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (by decide)
  · norm_num
  · norm_num
  · norm_num

/-- **The explicit initial-block constant.** `‖daCumulativeC 2‖` is bounded by the sum of the two
exceptional weights `Real.log (p 0) = Real.log 2` and `Real.log (p 1) = Real.log 3`. -/
theorem norm_daCumulativeC_two_le :
    ‖daCumulativeC 2‖ ≤ Real.log 2 + Real.log 3 := by
  rw [daCumulativeC_two_eq]
  have hp0 : (Real.log (p 0 : ℝ) : ℝ) = Real.log 2 := by rw [p_zero]; norm_num
  have hp1 : (Real.log (p 1 : ℝ) : ℝ) = Real.log 3 := by rw [p_one]; norm_num
  have hlog0_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1_nonneg : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hc0 := tau15_sub_tau51_abs_le_one 0
  have hc1 := tau15_sub_tau51_abs_le_one 1
  have hterm0 : ‖((grammarTransformIndicator Transform6.tau15 0
      - grammarTransformIndicator Transform6.tau51 0 : ℝ) : ℂ) * (Real.log (p 0 : ℝ) : ℂ)‖
      ≤ Real.log 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hp0,
      abs_of_nonneg hlog0_nonneg]
    calc |grammarTransformIndicator Transform6.tau15 0
            - grammarTransformIndicator Transform6.tau51 0| * Real.log 2
        ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hc0 hlog0_nonneg
      _ = Real.log 2 := by ring
  have hterm1 : ‖((grammarTransformIndicator Transform6.tau15 1
      - grammarTransformIndicator Transform6.tau51 1 : ℝ) : ℂ) * (Real.log (p 1 : ℝ) : ℂ)‖
      ≤ Real.log 3 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hp1,
      abs_of_nonneg hlog1_nonneg]
    calc |grammarTransformIndicator Transform6.tau15 1
            - grammarTransformIndicator Transform6.tau51 1| * Real.log 3
        ≤ 1 * Real.log 3 := mul_le_mul_of_nonneg_right hc1 hlog1_nonneg
      _ = Real.log 3 := by ring
  calc ‖((grammarTransformIndicator Transform6.tau15 0
          - grammarTransformIndicator Transform6.tau51 0 : ℝ) : ℂ) * (Real.log (p 0 : ℝ) : ℂ)
        + ((grammarTransformIndicator Transform6.tau15 1
              - grammarTransformIndicator Transform6.tau51 1 : ℝ) : ℂ)
            * (Real.log (p 1 : ℝ) : ℂ)‖
      ≤ ‖((grammarTransformIndicator Transform6.tau15 0
            - grammarTransformIndicator Transform6.tau51 0 : ℝ) : ℂ) * (Real.log (p 0 : ℝ) : ℂ)‖
        + ‖((grammarTransformIndicator Transform6.tau15 1
              - grammarTransformIndicator Transform6.tau51 1 : ℝ) : ℂ)
            * (Real.log (p 1 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.log 2 + Real.log 3 := add_le_add hterm0 hterm1

/-- **The index-reconciled bound.** For `m ≥ 3`, `‖daCumulativeC m‖ ≤ Real.log (p (m-1)) + K`
with the EXPLICIT constant `K = Real.log 2 + Real.log 3`. -/
theorem norm_daCumulativeC_le (m : ℕ) (hm : 3 ≤ m) :
    ‖daCumulativeC m‖ ≤ Real.log (p (m - 1) : ℝ) + (Real.log 2 + Real.log 3) := by
  rw [daCumulativeC_eq_initial_add_Ico m (by omega)]
  have h1 := norm_daCumulativeC_two_le
  have hcast : (∑ n ∈ Finset.Ico 2 m,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ))
      = ((∑ n ∈ Finset.Ico 2 m,
            (grammarTransformIndicator Transform6.tau15 n
              - grammarTransformIndicator Transform6.tau51 n) * Real.log (p n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun n _ => (Complex.ofReal_mul _ _).symm)
  have h2 : ‖∑ n ∈ Finset.Ico 2 m,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)‖
      ≤ Real.log (p (m - 1) : ℝ) := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact abs_tau15_sub_tau51_weighted_le_log_p m hm
  calc ‖daCumulativeC 2 + ∑ n ∈ Finset.Ico 2 m,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)‖
      ≤ ‖daCumulativeC 2‖ + ‖∑ n ∈ Finset.Ico 2 m,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (Real.log 2 + Real.log 3) + Real.log (p (m - 1) : ℝ) := add_le_add h1 h2
    _ = Real.log (p (m - 1) : ℝ) + (Real.log 2 + Real.log 3) := by ring

/-! ## The companion real majorant (no `log` factor) -/

/-- Analogue of `Round26DD.majorant_term_le_integral`, without the `Real.log` factor. -/
theorem companion_term_le_integral {sigma : ℝ} (hsig : 0 < sigma) {n : ℕ} (hn : 1 ≤ n) :
    (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - p n)
      ≤ 2 ^ (sigma + 1) * ∫ t in (p n : ℝ)..(p (n + 1) : ℝ), t ^ (-sigma - 1) := by
  set a : ℝ := (p n : ℝ) with ha
  set b : ℝ := (p (n + 1) : ℝ) with hb
  have hpnpos : (0 : ℝ) < a := by rw [ha]; exact_mod_cast (p_prime n).pos
  have hle : a ≤ b := by rw [ha, hb]; exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
  have hbertR : b ≤ 2 * a := by rw [ha, hb]; exact_mod_cast p_succ_le_two_mul n
  set C : ℝ := a ^ (-sigma - 1) with hCdef
  set G : ℝ → ℝ := fun t => 2 ^ (sigma + 1) * t ^ (-sigma - 1) with hGdef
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
    rw [hCdef, hGdef]
    exact hCle
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-sigma - 1)) (Set.Icc a b) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    left
    exact (lt_of_lt_of_le hpnpos ht.1).ne'
  have hgint : IntervalIntegrable (fun t : ℝ => t ^ (-sigma - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hle
  have hGint : IntervalIntegrable G volume a b := by
    have := hgint.const_mul (2 ^ (sigma + 1) : ℝ)
    simpa [hGdef, mul_assoc] using this
  have hCint : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hle hCint hGint hpoint
  have hCval : (∫ _ in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const]; ring
  have hGval : (∫ t in a..b, G t) = 2 ^ (sigma + 1) * ∫ t in a..b, t ^ (-sigma - 1) := by
    rw [hGdef]
    exact intervalIntegral.integral_const_mul _ _
  rw [hCval, hGval] at hmono
  have heqC : C * (b - a) = a ^ (-sigma - 1) * (b - a) := by rw [hCdef]
  rw [heqC] at hmono
  linarith [hmono]

/-- **Companion summability.** Analogue of `Round26DD.summable_coboundary_majorant`, without the
`Real.log` factor, using `integrableOn_Ioi_rpow_of_lt` directly. -/
theorem summable_coboundary_companion_majorant {sigma : ℝ} (hsig : 0 < sigma) :
    Summable (fun n : ℕ => (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ))) := by
  set f : ℕ → ℝ := fun n => (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) with hfdef
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    have h1 : (0 : ℝ) ≤ (p n : ℝ) ^ (-sigma - 1) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime n).pos) _).le
    have h2 : (0 : ℝ) ≤ (p (n + 1) : ℝ) - (p n : ℝ) := by
      have hmono : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
      linarith
    rw [hfdef]
    exact mul_nonneg h1 h2
  set G : ℝ → ℝ := fun t => t ^ (-sigma - 1) with hGdef
  have hGint : IntegrableOn G (Set.Ioi (1 : ℝ)) volume := by
    rw [hGdef]
    exact integrableOn_Ioi_rpow_of_lt (by linarith : (-sigma - 1 : ℝ) < -1) one_pos
  have hG_nonneg_on : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ G t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_trans zero_lt_one ht
    exact (Real.rpow_pos_of_pos htpos _).le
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
      exact companion_term_le_integral hsig hn1
    have hcont : ∀ n, ContinuousOn G (Set.Icc (p n : ℝ) (p (n + 1) : ℝ)) := by
      intro n
      have hpnpos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (p_prime n).pos
      rw [hGdef]
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact (lt_of_lt_of_le hpnpos ht.1).ne'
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
    have hfin : ∑ n ∈ Finset.Ico 1 N, f n ≤ 2 ^ (sigma + 1) * I := by
      calc ∑ n ∈ Finset.Ico 1 N, f n
          ≤ 2 ^ (sigma + 1) * ∫ t in (p 1 : ℝ)..(p N : ℝ), G t := hstep1
        _ ≤ 2 ^ (sigma + 1) * I := by
            apply mul_le_mul_of_nonneg_left hintsub
            exact (Real.rpow_pos_of_pos (by norm_num) _).le
    calc f 0 + ∑ n ∈ Finset.Ico 1 N, f n ≤ f 0 + 2 ^ (sigma + 1) * I := by linarith
      _ = c := by rw [hcdef]

/-- The combined majorant (DD's `log`-weighted majorant plus `K` times the companion) is
summable, for any explicit constant `K`. -/
theorem summable_coboundary_combined_majorant {sigma : ℝ} (hsig : 0 < sigma) (K : ℝ) :
    Summable (fun n : ℕ =>
      (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * (Real.log (p n : ℝ) + K)) := by
  have hDD := summable_coboundary_majorant hsig
  have hComp := (summable_coboundary_companion_majorant hsig).mul_right K
  have heq : (fun n : ℕ =>
        (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * (Real.log (p n : ℝ) + K))
      = (fun n : ℕ =>
          (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * Real.log (p n : ℝ)
            + (p n : ℝ) ^ (-sigma - 1) * ((p (n + 1) : ℝ) - (p n : ℝ)) * K) := by
    funext n; ring
  rw [heq]
  exact hDD.add hComp

/-! ## The boundary majorant tends to `0` -/

/-- `g t = t^(-sigma) * (Real.log t + K) → 0` as `t → atTop`, for any `sigma > 0` and any
constant `K`. -/
theorem tendsto_coboundaryBoundaryMajorant_zero {sigma : ℝ} (hsig : 0 < sigma) (K : ℝ) :
    Tendsto (fun t : ℝ => t ^ (-sigma) * (Real.log t + K)) atTop (𝓝 0) := by
  have hσt : Tendsto (fun t : ℝ => t ^ sigma) atTop atTop := tendsto_rpow_atTop hsig
  have hterm2 : Tendsto (fun t : ℝ => t ^ (-sigma)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (t ^ sigma)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hσt
    have heq : (fun t : ℝ => t ^ (-sigma)) =ᶠ[atTop] (fun t : ℝ => (t ^ sigma)⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_neg ht.le]
    exact hinv.congr' heq.symm
  have hlo := isLittleO_log_rpow_atTop hsig
  have hdiv : Tendsto (fun t : ℝ => Real.log t / t ^ sigma) atTop (𝓝 0) := hlo.tendsto_div_nhds_zero
  have hterm1 : Tendsto (fun t : ℝ => t ^ (-sigma) * Real.log t) atTop (𝓝 0) := by
    have heq : (fun t : ℝ => t ^ (-sigma) * Real.log t)
        =ᶠ[atTop] (fun t : ℝ => Real.log t / t ^ sigma) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_neg ht.le, div_eq_mul_inv]
      ring
    exact hdiv.congr' heq.symm
  have hterm2K : Tendsto (fun t : ℝ => t ^ (-sigma) * K) atTop (𝓝 0) := by
    have := hterm2.mul_const K
    simpa using this
  have hsum := hterm1.add hterm2K
  have heqfinal : (fun t : ℝ => t ^ (-sigma) * (Real.log t + K))
      = (fun t : ℝ => t ^ (-sigma) * Real.log t + t ^ (-sigma) * K) := by
    funext t; ring
  rw [heqfinal]
  simpa using hsum

/-! ## TARGET 2 — the Cauchy criterion -/

set_option maxHeartbeats 4000000 in
-- The Abel-identity block estimate below combines many nested `calc`/`Finset.sum` bounds in a
-- single proof; the default heartbeat budget is not enough for the elaborator to finish checking
-- it, though every step is a finite, terminating computation.
/-- **The coboundary channel's Dirichlet partial sums form a Cauchy sequence, for every `s` with
`0 < Re s`.** -/
theorem coboundaryChannel_cauchySeq {s : ℂ} (hs : 0 < s.re) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N,
      ((grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)) := by
  set F : ℕ → ℂ := fun N => ∑ n ∈ Finset.range N,
      ((grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s) with hFdef
  set σ : ℝ := s.re with hσdef
  have hσ : 0 < σ := hs
  set K : ℝ := Real.log 2 + Real.log 3 with hKdef
  have hKnn : (0 : ℝ) ≤ K := by
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [hKdef]; linarith
  set g : ℝ → ℝ := fun t => t ^ (-σ) * (Real.log t + K) with hgdef
  set h : ℕ → ℝ := fun n => (p n : ℝ) ^ (-σ - 1) * ((p (n + 1) : ℝ) - (p n : ℝ))
      * (Real.log (p n : ℝ) + K) with hhdef
  have hh_summable : Summable h := by
    rw [hhdef]; exact summable_coboundary_combined_majorant hσ K
  have hh_nonneg : ∀ n, 0 ≤ h n := by
    intro n
    have h1 : (0 : ℝ) ≤ (p n : ℝ) ^ (-σ - 1) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime n).pos) _).le
    have h2 : (0 : ℝ) ≤ (p (n + 1) : ℝ) - (p n : ℝ) := by
      have : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
      linarith
    have h3 : (0 : ℝ) ≤ Real.log (p n : ℝ) + K := by
      have hl : (0 : ℝ) ≤ Real.log (p n : ℝ) := log_p_nonneg n
      linarith
    rw [hhdef]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hg0 : Tendsto g atTop (𝓝 0) := by
    rw [hgdef]; exact tendsto_coboundaryBoundaryMajorant_zero hσ K
  have hpred_tendsto : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b + 1, fun n hn => by omega⟩)
  have hp_pred_tendsto : Tendsto (fun n : ℕ => (p (n - 1) : ℝ)) atTop atTop :=
    tendsto_prime_cast_atTop.comp hpred_tendsto
  have hg_p_pred : Tendsto (fun n : ℕ => g (p (n - 1) : ℝ)) atTop (𝓝 0) :=
    hg0.comp hp_pred_tendsto
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  have hεs : (0 : ℝ) < ε / 2 / (‖s‖ + 1) := by positivity
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hg_p_pred.eventually (gt_mem_nhds hε4))
  have htail0 : Tendsto (fun N : ℕ => ∑' k : ℕ, h (k + N)) atTop (𝓝 0) := tendsto_sum_nat_add h
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (htail0.eventually (gt_mem_nhds hεs))
  set N : ℕ := max (max N0 N1) 3 with hNdef
  refine ⟨N, fun n hn => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) (le_refl N)
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N1 : N1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hn.lt_or_eq with hlt | heq
  · have hNn : N < n := hlt
    have hn3 : 3 ≤ n := by omega
    rw [dist_eq_norm]
    have hFdiff : F n - F N = ∑ j ∈ Finset.Ico N n,
        ((grammarTransformIndicator Transform6.tau15 j
          - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
          * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
      have hsplit := Finset.sum_Ico_consecutive
        (fun j => ((grammarTransformIndicator Transform6.tau15 j
            - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
            * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s))
        (Nat.zero_le N) hNn.le
      have hFN : F N = ∑ j ∈ Finset.Ico 0 N,
          ((grammarTransformIndicator Transform6.tau15 j
            - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
            * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
        rw [hFdef]; simp only [Finset.range_eq_Ico]
      have hFn : F n = ∑ j ∈ Finset.Ico 0 n,
          ((grammarTransformIndicator Transform6.tau15 j
            - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
            * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
        rw [hFdef]; simp only [Finset.range_eq_Ico]
      rw [hFn, hFN, ← hsplit]
      ring
    rw [hFdiff, coboundaryChannel_sum_by_parts N n hNn s]
    have hnpos : (0 : ℝ) < (p (n - 1) : ℝ) := by exact_mod_cast (p_prime (n - 1)).pos
    have hNpos : (0 : ℝ) < (p N : ℝ) := by exact_mod_cast (p_prime N).pos
    have hNm1pos : (0 : ℝ) < (p (N - 1) : ℝ) := by exact_mod_cast (p_prime (N - 1)).pos
    -- boundary term at the far index n
    have hboundaryFar : ‖(p (n - 1) : ℂ) ^ (-s) * daCumulativeC n‖ < ε / 4 := by
      have hnpos_nat : 0 < p (n - 1) := (p_prime (n - 1)).pos
      have heq1 : ‖(p (n - 1) : ℂ) ^ (-s) * daCumulativeC n‖
          = (p (n - 1) : ℝ) ^ (-σ) * ‖daCumulativeC n‖ := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos_nat, Complex.neg_re, ← hσdef]
      rw [heq1]
      have hbound := norm_daCumulativeC_le n hn3
      have hle : (p (n - 1) : ℝ) ^ (-σ) * ‖daCumulativeC n‖
          ≤ (p (n - 1) : ℝ) ^ (-σ) * (Real.log (p (n - 1) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_pos_of_pos hnpos _).le
      calc (p (n - 1) : ℝ) ^ (-σ) * ‖daCumulativeC n‖
          ≤ (p (n - 1) : ℝ) ^ (-σ) * (Real.log (p (n - 1) : ℝ) + K) := hle
        _ = g (p (n - 1) : ℝ) := by rw [hgdef]
        _ < ε / 4 := hN0 n (le_trans hN_ge_N0 hNn.le)
    -- boundary term at the anchor N
    have hboundaryNear : ‖(p N : ℂ) ^ (-s) * daCumulativeC N‖ < ε / 4 := by
      have hNpos_nat : 0 < p N := (p_prime N).pos
      have heq1 : ‖(p N : ℂ) ^ (-s) * daCumulativeC N‖
          = (p N : ℝ) ^ (-σ) * ‖daCumulativeC N‖ := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos_nat, Complex.neg_re, ← hσdef]
      rw [heq1]
      have hboundDA := norm_daCumulativeC_le N hN3
      have hmono : (p N : ℝ) ^ (-σ) ≤ (p (N - 1) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hNm1pos
          (by exact_mod_cast (p_strictMono.monotone (show N - 1 ≤ N by omega))) (by linarith)
      have hlogK_nonneg : (0 : ℝ) ≤ Real.log (p (N - 1) : ℝ) + K := by
        have := log_p_nonneg (N - 1); linarith
      calc (p N : ℝ) ^ (-σ) * ‖daCumulativeC N‖
          ≤ (p N : ℝ) ^ (-σ) * (Real.log (p (N - 1) : ℝ) + K) :=
            mul_le_mul_of_nonneg_left hboundDA (Real.rpow_pos_of_pos hNpos _).le
        _ ≤ (p (N - 1) : ℝ) ^ (-σ) * (Real.log (p (N - 1) : ℝ) + K) :=
            mul_le_mul_of_nonneg_right hmono hlogK_nonneg
        _ = g (p (N - 1) : ℝ) := by rw [hgdef]
        _ < ε / 4 := hN0 N hN_ge_N0
    -- interior Abel sum
    have hinterior_raw : ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), h j := by
      calc ‖∑ j ∈ Finset.Ico N (n - 1),
            (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
          ≤ ∑ j ∈ Finset.Ico N (n - 1),
              ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico N (n - 1), ‖s‖ * h j := by
            apply Finset.sum_le_sum
            intro j hj
            have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
            have hj3 : 3 ≤ j + 1 := by omega
            have hpjpos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (p_prime j).pos
            have hpjle : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
              exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
            have hbound1 : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              rw [show (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s))
                  = -(((p j : ℂ)) ^ (-s) - ((p (j + 1) : ℂ)) ^ (-s)) by ring, norm_neg]
              exact norm_cpow_neg_sub_le hpjpos hpjle hs
            have hbound2 : ‖daCumulativeC (j + 1)‖ ≤ Real.log (p j : ℝ) + K := by
              have hnd := norm_daCumulativeC_le (j + 1) hj3
              simpa using hnd
            have hb_nonneg : (0 : ℝ) ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-σ - 1) := (Real.rpow_pos_of_pos hpjpos _).le
              have h2 : (0 : ℝ) ≤ (p (j + 1) : ℝ) - p j := by linarith
              have := mul_nonneg (mul_nonneg (norm_nonneg s) h1) h2
              linarith
            calc ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
                = ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖ * ‖daCumulativeC (j + 1)‖ :=
                  norm_mul _ _
              _ ≤ (‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j))
                  * (Real.log (p j : ℝ) + K) :=
                  mul_le_mul hbound1 hbound2 (norm_nonneg _) hb_nonneg
              _ = ‖s‖ * h j := by rw [hhdef]; ring
        _ = ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), h j := by rw [Finset.mul_sum]
    have hpartial_le_tail : ∑ j ∈ Finset.Ico N (n - 1), h j ≤ ∑' k : ℕ, h (k + N) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hreindex : ∀ i, h (N + i) = h (i + N) := fun i => by rw [add_comm]
      rw [show (∑ i ∈ Finset.range ((n - 1) - N), h (N + i))
          = ∑ i ∈ Finset.range ((n - 1) - N), h (i + N) from
            Finset.sum_congr rfl (fun i _ => hreindex i)]
      exact ((summable_nat_add_iff N).2 hh_summable).sum_le_tsum _ (fun i _ => hh_nonneg (i + N))
    have hinterior_tail_lt : ∑ j ∈ Finset.Ico N (n - 1), h j < ε / 2 / (‖s‖ + 1) :=
      lt_of_le_of_lt hpartial_le_tail (hN1 N hN_ge_N1)
    have hinterior_le_half : ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), h j ≤ ε / 2 := by
      have hstepA : ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), h j ≤ ‖s‖ * (ε / 2 / (‖s‖ + 1)) :=
        mul_le_mul_of_nonneg_left hinterior_tail_lt.le (norm_nonneg s)
      have hsplus : (0 : ℝ) < ‖s‖ + 1 := by positivity
      have hstepB : ‖s‖ * (ε / 2 / (‖s‖ + 1)) ≤ ε / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hsplus]
        nlinarith [norm_nonneg s]
      linarith
    have hinterior : ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
        ≤ ε / 2 := le_trans hinterior_raw hinterior_le_half
    have h1 := norm_sub_le ((p (n - 1) : ℂ) ^ (-s) * daCumulativeC n)
      ((p N : ℂ) ^ (-s) * daCumulativeC N)
    have h2 := norm_sub_le
      ((p (n - 1) : ℂ) ^ (-s) * daCumulativeC n - (p N : ℂ) ^ (-s) * daCumulativeC N)
      (∑ j ∈ Finset.Ico N (n - 1),
        (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1))
    linarith [hboundaryFar, hboundaryNear, hinterior]
  · rw [heq, dist_self]
    exact hε

/-! ## TARGET 3 — pointwise convergence -/

/-- **The coboundary channel's Dirichlet partial sums converge, for every `s` with `0 < Re s`.**
This is POINTWISE convergence in `N` at a fixed `s`, immediate from `CauchySeq` and completeness
of `ℂ`. It is **not** local uniform convergence in `s`, hence **not** analyticity of the limit on
`{s : 0 < Re s}`; no consequence about meromorphic order, poles, or residues is drawn here. -/
theorem exists_coboundaryChannel_limit {s : ℂ} (hs : 0 < s.re) :
    ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        ((grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)) Filter.atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (coboundaryChannel_cauchySeq hs)

end RhGap

#check RhGap.daCumulativeC_eq_initial_add_Ico
#check RhGap.daCumulativeC_two_eq
#check RhGap.norm_daCumulativeC_two_le
#check RhGap.norm_daCumulativeC_le
#check RhGap.companion_term_le_integral
#check RhGap.summable_coboundary_companion_majorant
#check RhGap.summable_coboundary_combined_majorant
#check RhGap.tendsto_coboundaryBoundaryMajorant_zero
#check RhGap.coboundaryChannel_cauchySeq
#check RhGap.exists_coboundaryChannel_limit

#print axioms RhGap.daCumulativeC_eq_initial_add_Ico
#print axioms RhGap.daCumulativeC_two_eq
#print axioms RhGap.norm_daCumulativeC_two_le
#print axioms RhGap.norm_daCumulativeC_le
#print axioms RhGap.companion_term_le_integral
#print axioms RhGap.summable_coboundary_companion_majorant
#print axioms RhGap.summable_coboundary_combined_majorant
#print axioms RhGap.tendsto_coboundaryBoundaryMajorant_zero
#print axioms RhGap.coboundaryChannel_cauchySeq
#print axioms RhGap.exists_coboundaryChannel_limit
