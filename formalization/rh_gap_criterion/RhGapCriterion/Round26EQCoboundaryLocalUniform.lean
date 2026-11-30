/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26EPTransformedZeroGrammar
import RhGapCriterion.Round26EPTerminalFidelityComposition

/-!
# Tour 26-EQ — the coboundary channel converges LOCALLY UNIFORMLY on `Re s > 0`, hence is
holomorphic there

`Round26DECoboundaryCauchy.lean` (`Round26DE`) proved that the coboundary channel's Dirichlet
partial sums `coboundaryPartial N s` form a `CauchySeq` in `N`, for every FIXED `s` with
`0 < Re s`. That is pointwise convergence only; it does not by itself give analyticity of the
limit function.

This module upgrades DE's fixed-`s` estimates to a UNIFORM statement on compact-type boxes
`coboundaryBox sigma0 M = {s | sigma0 ≤ Re s ∧ ‖s‖ ≤ M}`, and assembles the standard
locally-uniform-limit-of-holomorphic-functions machinery
(`TendstoLocallyUniformlyOn.differentiableOn`, `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`)
to conclude that the coboundary channel's limit function `coboundaryChannelLimit` is
`DifferentiableOn ℂ` on all of `coboundaryDomain = {s | 0 < Re s}`.

The two upgrades needed on top of DE's fixed-`s` estimates are purely monotonicity steps:

* `(p k : ℝ) ^ (-σ) ≤ (p k : ℝ) ^ (-sigma0)` whenever `sigma0 ≤ σ` (since `1 ≤ p k`), and
  likewise for the exponent `-σ-1 ≤ -sigma0-1`;
* `‖s‖ * Σ ≤ M * Σ` whenever `‖s‖ ≤ M` and `Σ ≥ 0`.

Both replace `σ`/`‖s‖`-dependent bounds by `s`-INDEPENDENT majorants, which is exactly what
`UniformCauchySeqOn` needs.

## What is proved

* TARGET 1 (`coboundary_block_bound_on_box`) — the block estimate, uniform on a box.
* TARGET 2 (`coboundaryPartial_uniformCauchySeqOn_box`) — `UniformCauchySeqOn` on every box.
* TARGET 3 (`coboundaryChannelLimit`, `coboundaryChannelLimit_tendsto`) — the (well-defined)
  pointwise limit function on `coboundaryDomain`.
* TARGET 4 (`coboundaryPartial_tendstoLocallyUniformlyOn`) — locally uniform convergence of the
  partial sums to `coboundaryChannelLimit` on `coboundaryDomain`.
* TARGET 5 (`coboundaryPartial_differentiableOn`, `coboundaryChannelLimit_differentiableOn`) —
  each finite partial sum is holomorphic on `coboundaryDomain` (elementary, finite sum of
  `cpow`s), and hence so is the locally-uniform limit.
* TARGET 6 (`coboundaryChannelLimit_eq_sector_difference`) — on `Re s > 1`, the limit agrees with
  the difference of the two already-compiled sector Dirichlet series
  (`Round26DBCoboundaryDirichletAnalytic.lean`).
* TARGET 7 (`coboundaryChannelLimit_differentiableAt_generic`,
  `coboundaryChannelLimit_differentiableAt_zeta_zero`) — the coboundary channel's limit is
  differentiable at EVERY point of `Re s > 0`, in particular at every nontrivial zeta zero. The
  zeta-zero corollary uses ONLY `0 < Re ρ` (from `isNontrivialZetaZero_re_mem_Ioo`); it carries NO
  information about the zero beyond membership in the open right half-plane. This is the formal
  statement that the coboundary channel is BLIND to zeros: nothing about `IsNontrivialZetaZero`
  beyond the ambient half-plane membership is or could be used.

## Scope discipline

This module is PURELY analytic. No hypothesis is assumed anywhere about `RiemannHypothesis`,
`Re ρ = 1/2`, operator normality, boundedness, or `orientedFidelitySurface`. The zeta-zero
corollary in TARGET 7 uses only the half-plane membership fact already compiled elsewhere
(`isNontrivialZetaZero_re_mem_Ioo`), not any zero-specific structure. `RIEMANN_HYPOTHESIS_PROVED`
remains `false`; LOCK-H remains open. This module says nothing about the cross channel or the
global channel, and draws no consequence about meromorphic order, poles, or residues.
-/

noncomputable section

open Finset MeasureTheory Set Filter Topology Complex

namespace RhGap

/-! ## Definitions -/

/-- The coboundary channel's Dirichlet partial sum, `Finset.range`-indexed, as a function of both
`N` and `s` (matches `Round26DE`'s `coboundaryChannel_cauchySeq` summand exactly). -/
noncomputable def coboundaryPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N,
    ((grammarTransformIndicator Transform6.tau15 n
      - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
      * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)

/-- The open right half-plane. -/
def coboundaryDomain : Set ℂ := {s : ℂ | 0 < s.re}

/-- The box `{s | sigma0 ≤ Re s ∧ ‖s‖ ≤ M}` on which we upgrade DE's fixed-`s` estimates to
uniform ones. -/
def coboundaryBox (sigma0 M : ℝ) : Set ℂ := {s : ℂ | sigma0 ≤ s.re ∧ ‖s‖ ≤ M}

/-- `s`-independent boundary majorant: `t^(-sigma0) * (log t + K)` with `K = log 2 + log 3`. -/
noncomputable def coboundaryBoundaryMajorant (sigma0 t : ℝ) : ℝ :=
  t ^ (-sigma0) * (Real.log t + (Real.log 2 + Real.log 3))

/-- `s`-independent interior majorant term. -/
noncomputable def coboundaryInteriorMajorant (sigma0 : ℝ) (j : ℕ) : ℝ :=
  (p j : ℝ) ^ (-sigma0 - 1) * ((p (j+1) : ℝ) - (p j : ℝ))
    * (Real.log (p j : ℝ) + (Real.log 2 + Real.log 3))

theorem isOpen_coboundaryDomain : IsOpen coboundaryDomain :=
  isOpen_lt continuous_const Complex.continuous_re

/-! ## TARGET 1 — the block bound, uniform on a box -/

set_option maxHeartbeats 4000000 in
/-- **The coboundary channel's block-sum estimate, uniform over a box `coboundaryBox sigma0 M`.**
Exactly `Round26DE`'s block estimate (the body of `coboundaryChannel_cauchySeq`, unrolled to a
single block-difference statement), with the two `σ = s.re`- and `‖s‖`-dependent bounds replaced
by their `s`-independent box majorants `sigma0` and `M`. -/
theorem coboundary_block_bound_on_box
    {sigma0 M : ℝ} (hsig : 0 < sigma0) {s : ℂ} (hs : s ∈ coboundaryBox sigma0 M)
    {N n : ℕ} (hN : 3 ≤ N) (hNn : N < n) :
    ‖coboundaryPartial n s - coboundaryPartial N s‖
      ≤ coboundaryBoundaryMajorant sigma0 (p (n-1) : ℝ)
        + coboundaryBoundaryMajorant sigma0 (p (N-1) : ℝ)
        + M * ∑ j ∈ Finset.Ico N (n-1), coboundaryInteriorMajorant sigma0 j := by
  obtain ⟨hsigma0_le, hsM⟩ := hs
  set σ : ℝ := s.re with hσdef
  have hσpos : 0 < σ := lt_of_lt_of_le hsig hsigma0_le
  set K : ℝ := Real.log 2 + Real.log 3 with hKdef
  have hKnn : (0 : ℝ) ≤ K := by
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [hKdef]; linarith
  have hn3 : 3 ≤ n := by omega
  have hnpos : (0 : ℝ) < (p (n - 1) : ℝ) := by exact_mod_cast (p_prime (n - 1)).pos
  have hNpos : (0 : ℝ) < (p N : ℝ) := by exact_mod_cast (p_prime N).pos
  have hNm1pos : (0 : ℝ) < (p (N - 1) : ℝ) := by exact_mod_cast (p_prime (N - 1)).pos
  have hFdiff : coboundaryPartial n s - coboundaryPartial N s = ∑ j ∈ Finset.Ico N n,
      ((grammarTransformIndicator Transform6.tau15 j
        - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
        * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
    have hsplit := Finset.sum_Ico_consecutive
      (fun j => ((grammarTransformIndicator Transform6.tau15 j
          - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
          * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s))
      (Nat.zero_le N) hNn.le
    have hFN : coboundaryPartial N s = ∑ j ∈ Finset.Ico 0 N,
        ((grammarTransformIndicator Transform6.tau15 j
          - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
          * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
      unfold coboundaryPartial; simp only [Finset.range_eq_Ico]
    have hFn : coboundaryPartial n s = ∑ j ∈ Finset.Ico 0 n,
        ((grammarTransformIndicator Transform6.tau15 j
          - grammarTransformIndicator Transform6.tau51 j : ℝ) : ℂ)
          * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
      unfold coboundaryPartial; simp only [Finset.range_eq_Ico]
    rw [hFn, hFN, ← hsplit]
    ring
  rw [hFdiff, coboundaryChannel_sum_by_parts N n hNn s]
  -- boundary term at the far index n, uniform bound via `sigma0 ≤ σ`
  have hboundaryFar : ‖(p (n - 1) : ℂ) ^ (-s) * daCumulativeC n‖
      ≤ coboundaryBoundaryMajorant sigma0 (p (n - 1) : ℝ) := by
    have hnpos_nat : 0 < p (n - 1) := (p_prime (n - 1)).pos
    have heq1 : ‖(p (n - 1) : ℂ) ^ (-s) * daCumulativeC n‖
        = (p (n - 1) : ℝ) ^ (-σ) * ‖daCumulativeC n‖ := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos_nat, Complex.neg_re, ← hσdef]
    rw [heq1]
    have hbound := norm_daCumulativeC_le n hn3
    have hmono_sigma : (p (n - 1) : ℝ) ^ (-σ) ≤ (p (n - 1) : ℝ) ^ (-sigma0) :=
      Real.rpow_le_rpow_of_exponent_le
        (by have := two_le_p (n - 1); exact_mod_cast (by omega : 1 ≤ p (n - 1)))
        (by linarith)
    have hlogK_nonneg : (0 : ℝ) ≤ Real.log (p (n - 1) : ℝ) + K := by
      have := log_p_nonneg (n - 1); linarith
    calc (p (n - 1) : ℝ) ^ (-σ) * ‖daCumulativeC n‖
        ≤ (p (n - 1) : ℝ) ^ (-σ) * (Real.log (p (n - 1) : ℝ) + K) :=
          mul_le_mul_of_nonneg_left hbound (Real.rpow_pos_of_pos hnpos _).le
      _ ≤ (p (n - 1) : ℝ) ^ (-sigma0) * (Real.log (p (n - 1) : ℝ) + K) :=
          mul_le_mul_of_nonneg_right hmono_sigma hlogK_nonneg
      _ = coboundaryBoundaryMajorant sigma0 (p (n - 1) : ℝ) := by
          unfold coboundaryBoundaryMajorant; rw [hKdef]
  -- boundary term at the anchor N, uniform bound via `sigma0 ≤ σ`
  have hboundaryNear : ‖(p N : ℂ) ^ (-s) * daCumulativeC N‖
      ≤ coboundaryBoundaryMajorant sigma0 (p (N - 1) : ℝ) := by
    have hNpos_nat : 0 < p N := (p_prime N).pos
    have heq1 : ‖(p N : ℂ) ^ (-s) * daCumulativeC N‖
        = (p N : ℝ) ^ (-σ) * ‖daCumulativeC N‖ := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos_nat, Complex.neg_re, ← hσdef]
    rw [heq1]
    have hboundDA := norm_daCumulativeC_le N hN
    have hmono : (p N : ℝ) ^ (-σ) ≤ (p (N - 1) : ℝ) ^ (-sigma0) := by
      have hstep1 : (p N : ℝ) ^ (-σ) ≤ (p N : ℝ) ^ (-sigma0) :=
        Real.rpow_le_rpow_of_exponent_le
          (by have := two_le_p N; exact_mod_cast (by omega : 1 ≤ p N)) (by linarith)
      have hstep2 : (p N : ℝ) ^ (-sigma0) ≤ (p (N - 1) : ℝ) ^ (-sigma0) :=
        Real.rpow_le_rpow_of_nonpos hNm1pos
          (by exact_mod_cast (p_strictMono.monotone (show N - 1 ≤ N by omega)))
          (by linarith)
      exact le_trans hstep1 hstep2
    have hlogK_nonneg : (0 : ℝ) ≤ Real.log (p (N - 1) : ℝ) + K := by
      have := log_p_nonneg (N - 1); linarith
    calc (p N : ℝ) ^ (-σ) * ‖daCumulativeC N‖
        ≤ (p N : ℝ) ^ (-σ) * (Real.log (p (N - 1) : ℝ) + K) :=
          mul_le_mul_of_nonneg_left hboundDA (Real.rpow_pos_of_pos hNpos _).le
      _ ≤ (p (N - 1) : ℝ) ^ (-sigma0) * (Real.log (p (N - 1) : ℝ) + K) :=
          mul_le_mul_of_nonneg_right hmono hlogK_nonneg
      _ = coboundaryBoundaryMajorant sigma0 (p (N - 1) : ℝ) := by
          unfold coboundaryBoundaryMajorant; rw [hKdef]
  -- interior Abel sum, uniform bound via `‖s‖ ≤ M`
  have hinterior : ‖∑ j ∈ Finset.Ico N (n - 1),
        (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
      ≤ M * ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j := by
    have hsum_nonneg : (0:ℝ) ≤ ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j := by
      apply Finset.sum_nonneg
      intro j _
      have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-sigma0 - 1) :=
        (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime j).pos) _).le
      have h2 : (0 : ℝ) ≤ (p (j + 1) : ℝ) - p j := by
        have : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
          exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
        linarith
      have h3 : (0 : ℝ) ≤ Real.log (p j : ℝ) + K := by
        have hl := log_p_nonneg j; linarith
      unfold coboundaryInteriorMajorant
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hraw : ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j := by
      calc ‖∑ j ∈ Finset.Ico N (n - 1),
            (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
          ≤ ∑ j ∈ Finset.Ico N (n - 1),
              ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico N (n - 1), ‖s‖ * coboundaryInteriorMajorant sigma0 j := by
            apply Finset.sum_le_sum
            intro j hj
            have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
            have hj3 : 3 ≤ j + 1 := by omega
            have hpjpos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (p_prime j).pos
            have hpjle : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
              exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
            have hbound1raw : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              rw [show (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s))
                  = -(((p j : ℂ)) ^ (-s) - ((p (j + 1) : ℂ)) ^ (-s)) by ring, norm_neg]
              exact norm_cpow_neg_sub_le hpjpos hpjle hσpos
            have hmono_sigma : (p j : ℝ) ^ (-σ - 1) ≤ (p j : ℝ) ^ (-sigma0 - 1) :=
              Real.rpow_le_rpow_of_exponent_le
                (by have := two_le_p j; exact_mod_cast (by omega : 1 ≤ p j)) (by linarith)
            have hdiff_nonneg : (0:ℝ) ≤ (p (j + 1) : ℝ) - p j := by linarith
            have hbound1 : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
              calc ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                  ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := hbound1raw
                _ ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
                    apply mul_le_mul_of_nonneg_right _ hdiff_nonneg
                    exact mul_le_mul_of_nonneg_left hmono_sigma (norm_nonneg s)
            have hbound2 : ‖daCumulativeC (j + 1)‖ ≤ Real.log (p j : ℝ) + K := by
              have hnd := norm_daCumulativeC_le (j + 1) hj3
              simpa using hnd
            have hb_nonneg : (0 : ℝ) ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
              have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-sigma0 - 1) := (Real.rpow_pos_of_pos hpjpos _).le
              have := mul_nonneg (mul_nonneg (norm_nonneg s) h1) hdiff_nonneg
              linarith
            calc ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
                = ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖ * ‖daCumulativeC (j + 1)‖ :=
                  norm_mul _ _
              _ ≤ (‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j))
                  * (Real.log (p j : ℝ) + K) :=
                  mul_le_mul hbound1 hbound2 (norm_nonneg _) hb_nonneg
              _ = ‖s‖ * coboundaryInteriorMajorant sigma0 j := by
                  unfold coboundaryInteriorMajorant; rw [hKdef]; ring
        _ = ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j := by
            rw [Finset.mul_sum]
    calc ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j := hraw
      _ ≤ M * ∑ j ∈ Finset.Ico N (n - 1), coboundaryInteriorMajorant sigma0 j :=
          mul_le_mul_of_nonneg_right hsM hsum_nonneg
  have h1 := norm_sub_le ((p (n - 1) : ℂ) ^ (-s) * daCumulativeC n)
    ((p N : ℂ) ^ (-s) * daCumulativeC N)
  have h2 := norm_sub_le
    ((p (n - 1) : ℂ) ^ (-s) * daCumulativeC n - (p N : ℂ) ^ (-s) * daCumulativeC N)
    (∑ j ∈ Finset.Ico N (n - 1),
      (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * daCumulativeC (j + 1))
  linarith [hboundaryFar, hboundaryNear, hinterior]

/-! ## TARGET 2 — Cauchy uniformly on a box -/

set_option maxHeartbeats 4000000 in
/-- **Single-sided uniform closeness to an anchor.** For every `ε > 0` there is an anchor `N`
(depending only on `sigma0`, `M`, `ε`, not on `s`) such that every later partial sum `k ≥ N` stays
within `ε` of the anchor's partial sum, uniformly for `s` ranging over the whole box. -/
theorem coboundaryPartial_dist_anchor_lt
    {sigma0 M : ℝ} (hsig : 0 < sigma0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ k ≥ N, ∀ s ∈ coboundaryBox sigma0 M,
      dist (coboundaryPartial k s) (coboundaryPartial N s) < ε := by
  set K : ℝ := Real.log 2 + Real.log 3 with hKdef
  have hKnn : (0 : ℝ) ≤ K := by
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [hKdef]; linarith
  have hg0 : Tendsto (coboundaryBoundaryMajorant sigma0) atTop (𝓝 0) :=
    tendsto_coboundaryBoundaryMajorant_zero hsig K
  have hpred_tendsto : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b + 1, fun n hn => by omega⟩)
  have hp_pred_tendsto : Tendsto (fun n : ℕ => (p (n - 1) : ℝ)) atTop atTop :=
    tendsto_prime_cast_atTop.comp hpred_tendsto
  have hg_p_pred : Tendsto (fun n : ℕ => coboundaryBoundaryMajorant sigma0 (p (n - 1) : ℝ))
      atTop (𝓝 0) := hg0.comp hp_pred_tendsto
  have hε4 : (0:ℝ) < ε / 4 := by linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hg_p_pred.eventually (gt_mem_nhds hε4))
  have hh_summable : Summable (coboundaryInteriorMajorant sigma0) :=
    summable_coboundary_combined_majorant hsig K
  have htail0 : Tendsto (fun N : ℕ => ∑' k : ℕ, coboundaryInteriorMajorant sigma0 (k + N))
      atTop (𝓝 0) := tendsto_sum_nat_add (coboundaryInteriorMajorant sigma0)
  have hMtail0 : Tendsto (fun N : ℕ => M * ∑' k : ℕ, coboundaryInteriorMajorant sigma0 (k + N))
      atTop (𝓝 0) := by simpa using htail0.const_mul M
  have hε2 : (0:ℝ) < ε / 2 := by linarith
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hMtail0.eventually (gt_mem_nhds hε2))
  set N : ℕ := max (max N0 N1) 3 with hNdef
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) (le_refl N)
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N1 : N1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨N, hN3, fun k hk s hs => ?_⟩
  rcases hk.lt_or_eq with hlt | heq
  · rw [dist_eq_norm]
    have hbound := coboundary_block_bound_on_box hsig hs hN3 hlt
    have hn3 : 3 ≤ k := by omega
    have hfar : coboundaryBoundaryMajorant sigma0 (p (k - 1) : ℝ) < ε / 4 :=
      hN0 k (le_trans hN_ge_N0 hlt.le)
    have hnear : coboundaryBoundaryMajorant sigma0 (p (N - 1) : ℝ) < ε / 4 :=
      hN0 N hN_ge_N0
    have hinterior_sum_le_tail : ∑ j ∈ Finset.Ico N (k - 1), coboundaryInteriorMajorant sigma0 j
        ≤ ∑' i : ℕ, coboundaryInteriorMajorant sigma0 (i + N) := by
      have hnonneg : ∀ j, 0 ≤ coboundaryInteriorMajorant sigma0 j := by
        intro j
        have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-sigma0 - 1) :=
          (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime j).pos) _).le
        have h2 : (0 : ℝ) ≤ (p (j+1) : ℝ) - p j := by
          have : (p j : ℝ) ≤ (p (j+1) : ℝ) := by
            exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
          linarith
        have h3 : (0 : ℝ) ≤ Real.log (p j : ℝ) + K := by
          have := log_p_nonneg j; linarith [hKnn]
        unfold coboundaryInteriorMajorant; exact mul_nonneg (mul_nonneg h1 h2) h3
      rw [Finset.sum_Ico_eq_sum_range]
      have hreindex : ∀ i, coboundaryInteriorMajorant sigma0 (N + i)
          = coboundaryInteriorMajorant sigma0 (i + N) := fun i => by rw [add_comm]
      rw [show (∑ i ∈ Finset.range ((k - 1) - N), coboundaryInteriorMajorant sigma0 (N + i))
          = ∑ i ∈ Finset.range ((k - 1) - N), coboundaryInteriorMajorant sigma0 (i + N) from
            Finset.sum_congr rfl (fun i _ => hreindex i)]
      exact ((summable_nat_add_iff N).2 hh_summable).sum_le_tsum _ (fun i _ => hnonneg (i + N))
    have hM_interior : M * ∑ j ∈ Finset.Ico N (k - 1), coboundaryInteriorMajorant sigma0 j
        ≤ M * ∑' i : ℕ, coboundaryInteriorMajorant sigma0 (i + N) := by
      have hMnn : 0 ≤ M := le_trans (norm_nonneg s) hs.2
      exact mul_le_mul_of_nonneg_left hinterior_sum_le_tail hMnn
    have hinterior_lt : M * ∑ j ∈ Finset.Ico N (k - 1), coboundaryInteriorMajorant sigma0 j
        < ε / 2 := lt_of_le_of_lt hM_interior (hN1 N hN_ge_N1)
    linarith [hbound]
  · rw [heq, dist_self]; exact hε

set_option maxHeartbeats 4000000 in
/-- **The coboundary channel's Dirichlet partial sums are UNIFORMLY Cauchy over any box
`coboundaryBox sigma0 M`.** -/
theorem coboundaryPartial_uniformCauchySeqOn_box
    {sigma0 M : ℝ} (hsig : 0 < sigma0) :
    UniformCauchySeqOn coboundaryPartial Filter.atTop (coboundaryBox sigma0 M) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, _, hN⟩ := coboundaryPartial_dist_anchor_lt (M := M) hsig (by linarith : (0:ℝ) < ε/2)
  refine ⟨N, fun m hm n hn s hs => ?_⟩
  have hm' := hN m hm s hs
  have hn' := hN n hn s hs
  calc dist (coboundaryPartial m s) (coboundaryPartial n s)
      ≤ dist (coboundaryPartial m s) (coboundaryPartial N s)
        + dist (coboundaryPartial N s) (coboundaryPartial n s) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm (coboundaryPartial N s) (coboundaryPartial n s)]
        linarith [hm', hn']
    _ = ε := by ring

/-! ## TARGET 3 — the pointwise limit function -/

/-- **The coboundary channel's limit function, on `coboundaryDomain`.** For `0 < Re s` this is the
(unique) limit of `coboundaryPartial N s` as `N → ∞`, given by `Round26DE`'s
`exists_coboundaryChannel_limit`; elsewhere it is `0` (irrelevant, as everything below is stated
only on `coboundaryDomain`). -/
noncomputable def coboundaryChannelLimit (s : ℂ) : ℂ :=
  if h : 0 < s.re then Classical.choose (exists_coboundaryChannel_limit h) else 0

theorem coboundaryChannelLimit_tendsto {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (fun N => coboundaryPartial N s) Filter.atTop (nhds (coboundaryChannelLimit s)) := by
  unfold coboundaryChannelLimit
  rw [dif_pos hs]
  exact Classical.choose_spec (exists_coboundaryChannel_limit hs)

/-! ## TARGET 4 — locally uniform convergence on `coboundaryDomain` -/

set_option maxHeartbeats 4000000 in
/-- **The coboundary channel's partial sums converge to `coboundaryChannelLimit` LOCALLY
UNIFORMLY on `coboundaryDomain = {s | 0 < Re s}`.** -/
theorem coboundaryPartial_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn coboundaryPartial coboundaryChannelLimit
      Filter.atTop coboundaryDomain := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  set sigma0 : ℝ := x.re / 2 with hsigma0def
  have hsig : 0 < sigma0 := by rw [hsigma0def]; exact half_pos hx
  set r : ℝ := x.re / 2 with hrdef
  have hr : 0 < r := hsig
  set M : ℝ := ‖x‖ + r with hMdef
  refine ⟨Metric.ball x r ∩ coboundaryDomain, ?_, ?_⟩
  · exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
      self_mem_nhdsWithin
  · have hsub : Metric.ball x r ∩ coboundaryDomain ⊆ coboundaryBox sigma0 M := by
      intro y hy
      obtain ⟨hyball, _⟩ := hy
      rw [Metric.mem_ball] at hyball
      have hdist : ‖y - x‖ < r := by rwa [dist_eq_norm] at hyball
      constructor
      · have hre : |(y - x).re| ≤ ‖y - x‖ := abs_re_le_norm (y - x)
        have hre_lt : |(y - x).re| < r := lt_of_le_of_lt hre hdist
        have hlow : -r < (y - x).re := (abs_lt.mp hre_lt).1
        have hsubre : (y - x).re = y.re - x.re := by simp [Complex.sub_re]
        have hyre : x.re - r < y.re := by rw [hsubre] at hlow; linarith
        have hrval : r = x.re / 2 := hrdef
        have hsigmaval : sigma0 = x.re / 2 := hsigma0def
        linarith
      · have hnormy : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          calc ‖y‖ = ‖x + (y - x)‖ := by ring_nf
            _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        rw [hMdef]
        linarith
    have huc := coboundaryPartial_uniformCauchySeqOn_box (M := M) hsig
    have htendsto : ∀ y ∈ coboundaryBox sigma0 M,
        Filter.Tendsto (fun N => coboundaryPartial N y) Filter.atTop
          (nhds (coboundaryChannelLimit y)) := by
      intro y hy
      exact coboundaryChannelLimit_tendsto (lt_of_lt_of_le hsig hy.1)
    have hunif := huc.tendstoUniformlyOn_of_tendsto htendsto
    exact hunif.mono hsub

/-! ## TARGET 5 — holomorphy -/

/-- **Each finite partial sum of the coboundary channel is holomorphic on `coboundaryDomain`.**
Elementary: a finite sum of `s ↦ c * (p n : ℂ) ^ (-s)`, each differentiable since `(p n : ℂ) ≠ 0`
(`p n` is prime, hence positive). -/
theorem coboundaryPartial_differentiableOn (N : ℕ) :
    DifferentiableOn ℂ (coboundaryPartial N) coboundaryDomain := by
  unfold coboundaryPartial
  rw [show (fun s => ∑ n ∈ Finset.range N,
        ((grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = ∑ n ∈ Finset.range N, (fun s : ℂ =>
          ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
            * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)) from by
        funext s; rw [Finset.sum_apply]]
  apply DifferentiableOn.sum
  intro n _
  apply DifferentiableOn.const_mul
  have hpn_ne : (p n : ℂ) ≠ 0 := by
    exact_mod_cast (p_prime n).pos.ne'
  have : DifferentiableOn ℂ (fun s : ℂ => -s) coboundaryDomain :=
    (differentiable_id.neg).differentiableOn
  exact this.const_cpow (Or.inl hpn_ne)

/-- **The coboundary channel's limit function is holomorphic on `coboundaryDomain`.** Immediate
from `TendstoLocallyUniformlyOn.differentiableOn` (a locally uniform limit of holomorphic
functions on an open set is holomorphic) applied to `coboundaryPartial_tendstoLocallyUniformlyOn`
and `coboundaryPartial_differentiableOn`. -/
theorem coboundaryChannelLimit_differentiableOn :
    DifferentiableOn ℂ coboundaryChannelLimit coboundaryDomain :=
  coboundaryPartial_tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall coboundaryPartial_differentiableOn) isOpen_coboundaryDomain

/-! ## TARGET 6 — identification with the sector difference on `Re s > 1` -/

set_option maxHeartbeats 4000000 in
/-- **On `Re s > 1`, the coboundary channel's limit function agrees with the difference of the
two already-compiled sector Dirichlet series.** -/
theorem coboundaryChannelLimit_eq_sector_difference {s : ℂ} (hs : 1 < s.re) :
    coboundaryChannelLimit s
      = grammarSectorPrimeDirichlet Transform6.tau15 s
        - grammarSectorPrimeDirichlet Transform6.tau51 s := by
  have hspos : 0 < s.re := lt_trans one_pos hs
  have hsummable := grammarCoboundaryDirichlet_summable_re_gt_one hs
  have heqsummand : (fun n : ℕ =>
        ((grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = (fun n : ℕ => ((grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * primeDirichletWeight s n) := by
    funext n; unfold primeDirichletWeight; ring
  have htendstoTsum : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N,
      ((grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      Filter.atTop (nhds (grammarCoboundaryDirichlet s)) := by
    unfold grammarCoboundaryDirichlet
    rw [heqsummand]
    exact hsummable.hasSum.tendsto_sum_nat
  have htendstoLimit : Filter.Tendsto (fun N => coboundaryPartial N s)
      Filter.atTop (nhds (coboundaryChannelLimit s)) := coboundaryChannelLimit_tendsto hspos
  have hunfold : (fun N => coboundaryPartial N s) = (fun N => ∑ n ∈ Finset.range N,
      ((grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
        * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)) := rfl
  rw [hunfold] at htendstoLimit
  have hunique := tendsto_nhds_unique htendstoLimit htendstoTsum
  rw [hunique, grammarCoboundaryDirichlet_eq_sector_difference hs]

/-! ## TARGET 7 — the coboundary channel is BLIND to zeros -/

/-- **The coboundary channel's limit is differentiable at every point of the open right
half-plane.** This is the GENERIC statement: it uses nothing about zeta zeros, only membership
in `coboundaryDomain`. -/
theorem coboundaryChannelLimit_differentiableAt_generic
    (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ coboundaryChannelLimit z :=
  coboundaryChannelLimit_differentiableOn.differentiableAt
    (isOpen_coboundaryDomain.mem_nhds hz)

/-- **The coboundary channel's limit is differentiable at every nontrivial zeta zero.** This is
an IMMEDIATE COROLLARY of `coboundaryChannelLimit_differentiableAt_generic`: the zerohood
hypothesis is used ONLY to extract `0 < Re ρ` (via `isNontrivialZetaZero_re_mem_Ioo`), a property
shared by the WHOLE open right half-plane, not anything specific to `ρ` being a zero. This is the
formal statement that the coboundary channel is BLIND to zeros: no consequence about
`meromorphicOrderAt`, poles, or residues at a zero can be drawn from this fact alone. -/
theorem coboundaryChannelLimit_differentiableAt_zeta_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    DifferentiableAt ℂ coboundaryChannelLimit (ρ : ℂ) :=
  coboundaryChannelLimit_differentiableAt_generic (ρ : ℂ)
    (isNontrivialZetaZero_re_mem_Ioo ρ.property).1

/-! ## §Z — audit des conventions de signe

`transformedZeroScaleCocycle rho P Q := exp(-(rho - 1/2) * (log Q - log P))`
(`Round26EPTransformedZeroGrammar.lean:56`) et `crossScaleSignature ρ P Q :=
rawZeroPrimeSignature ρ P / rawZeroPrimeSignature ρ Q`, déjà compilé égal à
`((P/Q:ℝ):ℂ) ^ ((ρ:ℂ) - 1/2)` (`crossScaleSignature_eq_cpow`,
`Round26EPTerminalFidelityComposition.lean:170`), sont LE MÊME objet, sans permutation
d'arguments. -/

/-- **Les deux objets coïncident exactement.** -/
theorem crossScaleSignature_eq_transformedZeroScaleCocycle
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    crossScaleSignature ρ P Q = transformedZeroScaleCocycle (ρ : ℂ) P Q := by
  rw [crossScaleSignature_eq_cpow ρ hP hQ, transformedZeroScaleCocycle,
    cpow_ofReal_pos_eq_exp (div_pos hP hQ), Real.log_div hP.ne' hQ.ne']
  congr 1
  push_cast
  ring

/-- **Le cocycle de relèvement de la grammaire transformée est LITTÉRALEMENT la signature
inter-échelles**, dont `Round26EP`/`Round10DW` a prouvé qu'elle oublie l'amplitude du vrai zéro :
l'amplitude `reflectedRowCoeff` s'annule identiquement dans le quotient. Le cocycle seul ne porte
donc AUCUNE provenance. -/
theorem transformedZeroScaleCocycle_forgets_true_zero_amplitude
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hre : (ρ : ℂ) = (σ : ℂ)) :
    transformedZeroScaleCocycle (ρ : ℂ) P Q = transformedZeroScaleCocycle (σ : ℂ) P Q := by
  rw [← crossScaleSignature_eq_transformedZeroScaleCocycle ρ hP hQ,
    ← crossScaleSignature_eq_transformedZeroScaleCocycle σ hP hQ]
  exact crossScaleSignature_forgets_true_zero_amplitude ρ σ hP hQ hre

end RhGap

#check RhGap.coboundary_block_bound_on_box
#check RhGap.coboundaryPartial_dist_anchor_lt
#check RhGap.coboundaryPartial_uniformCauchySeqOn_box
#check RhGap.coboundaryChannelLimit
#check RhGap.coboundaryChannelLimit_tendsto
#check RhGap.coboundaryPartial_tendstoLocallyUniformlyOn
#check RhGap.coboundaryPartial_differentiableOn
#check RhGap.coboundaryChannelLimit_differentiableOn
#check RhGap.coboundaryChannelLimit_eq_sector_difference
#check RhGap.coboundaryChannelLimit_differentiableAt_generic
#check RhGap.coboundaryChannelLimit_differentiableAt_zeta_zero
#check RhGap.crossScaleSignature_eq_transformedZeroScaleCocycle
#check RhGap.transformedZeroScaleCocycle_forgets_true_zero_amplitude

#print axioms RhGap.coboundary_block_bound_on_box
#print axioms RhGap.coboundaryPartial_dist_anchor_lt
#print axioms RhGap.coboundaryPartial_uniformCauchySeqOn_box
#print axioms RhGap.coboundaryChannelLimit_tendsto
#print axioms RhGap.coboundaryPartial_tendstoLocallyUniformlyOn
#print axioms RhGap.coboundaryPartial_differentiableOn
#print axioms RhGap.coboundaryChannelLimit_differentiableOn
#print axioms RhGap.coboundaryChannelLimit_eq_sector_difference
#print axioms RhGap.coboundaryChannelLimit_differentiableAt_generic
#print axioms RhGap.coboundaryChannelLimit_differentiableAt_zeta_zero
#print axioms RhGap.crossScaleSignature_eq_transformedZeroScaleCocycle
#print axioms RhGap.transformedZeroScaleCocycle_forgets_true_zero_amplitude
