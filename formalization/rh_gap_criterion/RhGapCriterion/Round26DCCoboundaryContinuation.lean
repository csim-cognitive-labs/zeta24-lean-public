/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26DBCoboundaryDirichletAnalytic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tour 26-DC — the cpow mean-value estimate and the coboundary channel's Abel identity

`Round26DAContactDefectWelding.lean` proves the sharp partial-sum bound
`|C N| ≤ Real.log (p (N - 1))` for `C N = ∑ n ∈ Finset.Ico 2 N, c n * a n` with
`c n = grammarTransformIndicator Transform6.tau15 n - grammarTransformIndicator Transform6.tau51 n`
and `a n = Real.log (p n)` (`RhGap.abs_tau15_sub_tau51_weighted_le_log_p`).
`Round26DBCoboundaryDirichletAnalytic.lean` proves the coboundary Dirichlet series
`grammarCoboundaryDirichlet` is summable on `Re(s) > 1` and equals the sector difference there,
but reports (accurately) that no ready-made Mathlib Dirichlet-test/Abel-summation machinery for
CONDITIONALLY convergent complex series was located, so extending convergence past `Re(s) = 1` was
left open.

This module supplies the two missing pieces of the exact discrete Dirichlet-test argument that
DB's docstring identified as needed, using **partial sums only** (the series is genuinely NOT
absolutely convergent for `0 < Re(s) ≤ 1`, so `tsum`/`Summable` — which are unconditional/absolute
in Mathlib over `ℂ` — are never used anywhere below; this file only manipulates
`Finset.Ico`/`Finset.range` finite sums and `CauchySeq` of the resulting sequence of partial
sums).

## TARGET 1 — `norm_cpow_neg_sub_le`

A mean-value bound on `‖(x:ℂ)^(-s) - (y:ℂ)^(-s)‖` for real `0 < x ≤ y` and `0 < Re(s)`, proved by
the exact same technique already used in this repository for
`RhGap.dirichletEtaPairedTermC_le` (`ZetaRealAxisNonvanishing.lean`): the real-variable mean-value
inequality `norm_image_sub_le_of_norm_deriv_le_segment'` applied to `t ↦ (t:ℂ)^(-s)` on `[x,y]`,
whose real derivative is `-s * t^(-s-1)` (`hasDerivAt_ofReal_cpow_const`) with norm
`‖s‖ * t^(-s.re-1)` (`norm_cpow_eq_rpow_re_of_pos`), maximized (since `-s.re - 1 < 0`) at the left
endpoint `x`. This lands the **acceptable alternative form** flagged in the mission
(`‖s‖ * x^(-s.re-1) * (y-x)`, the exact generalization of `dirichletEtaPairedTermC_le` from the
consecutive-integer case `y = x+1` to a general block), not the literal integral form
`‖s‖ * ∫ t in x..y, t^(-s.re-1)`; both bounds coincide on singleton unit steps and the mean-value
form is what the block estimate in TARGET 3 actually consumes.

## TARGET 2 — `coboundaryChannel_sum_by_parts`

The exact (no absolute values) discrete Abel/summation-by-parts identity for the channel's block
sums, obtained by direct instantiation of Mathlib's own `Finset.sum_Ico_by_parts`
(`Mathlib.Algebra.BigOperators.Module`) at `f = (fun n => (p n : ℂ) ^ (-s))`,
`g = (fun n => (c n : ℂ) * (a n : ℂ))` — the same generic engine already used for the real-scalar
case in `Round26B4AdjacentBlockKernelPrototype.lean`'s `sum_Ico_by_parts_real`, here specialized
to the `ℂ`-module instance instead of re-derived.

## TARGET 3 — `coboundaryChannel_cauchySeq`

**Not reached.** Combining TARGET 1 and TARGET 2 into a genuine tail-smallness estimate for the
partial sums `F N s = ∑ n ∈ Ico 2 N, c n * a n * (p n : ℂ)^(-s)` requires bounding, over a block
`[M,N)`, the interior Abel sum
`∑ i ∈ Ico M (N-1), ‖(p (i+1))^(-s) - (p i)^(-s)‖ * ‖daCumulativeC (i+1)‖`
by something summable in `M, N → ∞`. TARGET 1 bounds each factor
`‖(p (i+1) : ℂ)^(-s) - (p i : ℂ)^(-s)‖ ≤ ‖s‖ * (p i : ℝ)^(-s.re-1) * (p (i+1) - p i : ℝ)`, and the
DA bound gives `‖daCumulativeC (i+1)‖ ≤ Real.log (p i)` (after re-indexing the `Ico 2` base of
DA's `C` to the `range`-from-`0` base of `daCumulativeC` used here — an exact but nontrivial
index shift not carried out in this file). What is missing beyond that index-shift bookkeeping
is a summability
statement for `∑ i, (p i : ℝ)^(-s.re-1) * (p(i+1)-p i) * Real.log (p i)` on `0 < Re(s)`: this is a
genuine new analytic estimate (morally an integral comparison `∫ t^(-σ-1) log t dt` against the
prime-gap measure `dπ(t)`, via `integrableOn_Ioi_rpow_of_lt`/`Real.log_le_rpow_div` as suggested),
not a mechanical consequence of TARGETS 1-2 alone, and was not constructed in this pass. No
`CauchySeq` statement is declared in this file. This is reported honestly rather than attempted
with a weakened hypothesis.

## Scope discipline

No hypothesis is assumed anywhere in this file about `RH`, zero-freeness, boundary vanishing,
`W`, `N`, `N'(1/2,T)`, or any energy quantity. Even a hypothetical full closure of TARGET 3 (genuine
analytic continuation of the coboundary channel to all of `Re(s) > 0`) would only eliminate ONE of
the four sector coordinates as a carrier of the Round26CP right-half pole
(`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero`); it says nothing about the cross
channel (`RhGap.cross_not_coboundary`, `Round26CWTowerContactRigidity.lean`) or the global channel
(`Round26CUPrimeChannelCompletion.lean`), and does not close LOCK-H. LOCK-H remains OPEN and
`RIEMANN_HYPOTHESIS_PROVED` remains `false`.
-/

noncomputable section

open Finset Complex

namespace RhGap

/-! ## TARGET 1 — the cpow mean-value difference estimate -/

/-- **Mean-value bound on the cpow difference.** For real `0 < x ≤ y` and complex `s` with
`0 < Re(s)`, `‖(x:ℂ)^(-s) - (y:ℂ)^(-s)‖ ≤ ‖s‖ * x^(-s.re-1) * (y - x)`. This is the exact
generalization, from consecutive integers to a general block `[x,y]`, of the mean-value technique
already used for `dirichletEtaPairedTermC_le` (`ZetaRealAxisNonvanishing.lean`): the real-variable
mean-value inequality applied to `t ↦ (t:ℂ)^(-s)`, whose derivative on `[x,y]` has norm
`‖s‖ * t^(-s.re-1)`, decreasing in `t` since `-s.re - 1 < 0`, hence maximized at the left
endpoint `x`. -/
theorem norm_cpow_neg_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) * (y - x) := by
  have hsnz : s ≠ 0 := fun h => by simp [h] at hs
  have hnsnz : -s ≠ 0 := neg_ne_zero.mpr hsnz
  have hf : ∀ t ∈ Set.Icc x y, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
      ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc x y) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hx ht.1
    have hd := (hasDerivAt_ofReal_cpow_const htpos.ne' hnsnz).hasDerivWithinAt (s := Set.Icc x y)
    simpa using hd
  have hbound : ∀ t ∈ Set.Ico x y,
      ‖((-s) * (t : ℂ) ^ (-s - 1) : ℂ)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hx ht.1
    have htx : x ≤ t := ht.1
    have htrpow : t ^ (-s.re - 1) ≤ x ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hx htx (by linarith)
    have hcpow_norm : ‖(t : ℂ) ^ (-s - 1)‖ = t ^ (-s - 1).re :=
      norm_cpow_eq_rpow_re_of_pos htpos _
    have hre_eq : (-s - 1).re = -s.re - 1 := by simp
    rw [norm_mul, norm_neg, hcpow_norm, hre_eq]
    exact mul_le_mul_of_nonneg_left htrpow (norm_nonneg s)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound y (Set.right_mem_Icc.mpr hxy)
  rw [norm_sub_rev]
  simpa using hmvt

/-! ## TARGET 2 — the Abel identity for the coboundary channel -/

/-- The cumulative primitive of the (complex-cast) DA/DB coboundary coefficient
`c n * a n = (grammarTransformIndicator tau15 n - grammarTransformIndicator tau51 n) * log (p n)`,
from `0`: `daCumulativeC m = ∑_{n < m} c n * a n`. -/
noncomputable def daCumulativeC (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.range m,
    ((grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)

/-- **Abel / summation-by-parts identity for the coboundary channel's block sums.** Exact, no
absolute values: direct instantiation of Mathlib's `Finset.sum_Ico_by_parts` at
`f = (fun n => (p n : ℂ) ^ (-s))` (the Dirichlet weight) and
`g = (fun n => c n * a n)` (the DA/DB coboundary coefficient), matching the real-scalar pattern of
`Round26B4AdjacentBlockKernelPrototype.lean`'s `sum_Ico_by_parts_real` specialized to the `ℂ`
module instance. -/
theorem coboundaryChannel_sum_by_parts (M N : ℕ) (hMN : M < N) (s : ℂ) :
    (∑ n ∈ Finset.Ico M N,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = (p (N - 1) : ℂ) ^ (-s) * daCumulativeC N - (p M : ℂ) ^ (-s) * daCumulativeC M
        - ∑ n ∈ Finset.Ico M (N - 1),
            (((p (n + 1) : ℂ) ^ (-s)) - ((p n : ℂ) ^ (-s))) * daCumulativeC (n + 1) := by
  have hkey := Finset.sum_Ico_by_parts (fun n => (p n : ℂ) ^ (-s))
    (fun n => ((grammarTransformIndicator Transform6.tau15 n
                 - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
                 * (Real.log (p n : ℝ) : ℂ)) hMN
  simp only [smul_eq_mul] at hkey
  have hlhs_eq : (∑ n ∈ Finset.Ico M N,
        ((grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = ∑ n ∈ Finset.Ico M N, (p n : ℂ) ^ (-s)
          * (((grammarTransformIndicator Transform6.tau15 n
                - grammarTransformIndicator Transform6.tau51 n : ℝ) : ℂ)
              * (Real.log (p n : ℝ) : ℂ)) :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [hlhs_eq, hkey]
  rfl

end RhGap

#check RhGap.norm_cpow_neg_sub_le
#check RhGap.daCumulativeC
#check RhGap.coboundaryChannel_sum_by_parts

#print axioms RhGap.norm_cpow_neg_sub_le
#print axioms RhGap.coboundaryChannel_sum_by_parts
