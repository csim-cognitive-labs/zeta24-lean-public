/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26EQCoboundaryLocalUniform

/-!
# Tour 26-EV — a generic partial-sum-bound → local-uniform-holomorphy criterion

`Round26DECoboundaryCauchy.lean` (`Round26DE`) and `Round26EQCoboundaryLocalUniform.lean`
(`Round26EQ`) prove, for the SPECIFIC coefficient sequence
`c n = grammarTransformIndicator Transform6.tau15 n - grammarTransformIndicator Transform6.tau51 n`
(pointwise bounded by `1`), that the weighted Dirichlet series
`∑ n, c n * log (p n) * (p n)^(-s)` converges locally uniformly, and hence is holomorphic, on
`Re s > 0`.

This module extracts and GENERALIZES that argument to an arbitrary real coefficient sequence
`a : ℕ → ℝ` whose PARTIAL SUMS (not the coefficients themselves) satisfy a power bound
`|∑_{n<N} a n| ≤ C * (p N)^theta`. The conclusion is local uniform convergence and holomorphy of
`∑ n, a n * log (p n) * (p n)^(-s)` on the EXPLICIT half-plane `Re s > theta`.

## The exact generalization step

DE/EQ's argument runs on the ONE quantity `daCumulativeC m = ∑_{n<m} c n * log (p n)`, whose norm
they bound (via a DIRECT weighted estimate on the specific `c`, `Round26DA`'s
`abs_tau15_sub_tau51_weighted_le_log_p`) by `log (p (m-1)) + K`.

Here `a` is arbitrary — no pointwise or weighted bound is assumed on it directly, only a bound on
its own PLAIN partial sums `A N = ∑_{n<N} a n`. So the analogous cumulative object
`weightedCumulative a m = ∑_{n<m} a n * log (p n)` needs an EXTRA, INNER application of
summation-by-parts (Abel's lemma again, this time with the roles of the two sequences swapped:
`f n = log (p n)` playing the "slowly varying" role, `g n = a n` the "oscillating" role with
`G n = A n` its known-bounded cumulative), rather than DA's direct weighted estimate. This is
`norm_weightedCumulative_le` below:
`‖weightedCumulative a m‖ ≤ C * (2^theta + 1) * (p (m-1))^theta * Real.log (p (m-1))` for `m ≥ 1`,
using the Bertrand-postulate input `p_succ_le_two_mul` exactly once (to relate `p m` to `p (m-1)`
in the boundary term of the *inner* Abel identity — the extra multiplicative constant `2^theta`
this contributes is the one honest deviation from DE's exact constant shape, see below).

Given that one bound, EVERY subsequent step of DE/EQ (the block estimate via the generic pattern
of `coboundaryChannel_sum_by_parts`, the mean-value bound `norm_cpow_neg_sub_le`, the interior-sum
summability via `summable_coboundary_combined_majorant`, the boundary-term vanishing via
`tendsto_coboundaryBoundaryMajorant_zero`, the box uniformization, and the passage to
`TendstoLocallyUniformlyOn` / `DifferentiableOn`) carries over **mechanically** with the exponent
`sigma` (`= s.re`) replaced throughout by `sigma - theta`, and DE/EQ's `daCumulativeC` replaced by
`weightedCumulative a` (with the constant `K` replaced by the multiplicative constant
`Cst = C * (2^theta + 1)`, folded directly into the majorant `h` and the boundary function `g`).

## Shape chosen

The limit is introduced via `Classical.choose` on a pointwise-convergence statement
(`exists_weightedLimit`), exactly as `Round26EQ` does with `coboundaryChannelLimit`, and the two
headline theorems are stated about that named function `weightedLimit a`.

## Deviations from the literal target statements in the mission

* The mission's `weightedPartial_tendstoLocallyUniformlyOn_of_coeffBound` and
  `weightedLimit_differentiableOn_of_coeffBound` ask for a bare `∃ F`. Delivered exactly as
  stated below, with `F` instantiated at the named, reusable function `weightedLimit a` — this is
  strictly more informative than an opaque existential witness and matches the
  `Classical.choose`-based shape `Round26EQ` uses for `coboundaryChannelLimit`.
* No hypothesis is weakened: `hC : 0 ≤ C` and `htheta : 0 ≤ theta` are exactly the mission's
  hypotheses.
* One EXTRA multiplicative constant `(2^theta + 1)` appears versus DE's original additive `+ K`
  shape, because the generalization from a pointwise-bounded coefficient (DA's route) to a
  partial-sum-bounded coefficient (this file's route) requires the extra INNER Abel step described
  above, which introduces one genuine index mismatch (`p m` vs `p (m-1)`) resolved by Bertrand's
  postulate. This does not weaken any hypothesis or restrict the conclusion; it only affects the
  (unstated, non-sharp) implicit constant.

## Scope discipline

This module is PURELY a generic analytic criterion. It does not mention `RiemannHypothesis`,
zero-freeness, or any specific coefficient sequence; it says nothing new about the coboundary
channel itself (DE/EQ's specific instance is not re-derived here, only shown to be an instance of
the general pattern). `RIEMANN_HYPOTHESIS_PROVED` remains `false`.
-/

noncomputable section

open Finset MeasureTheory Set Filter Topology Complex

namespace RhGap

/-! ## Definitions -/

/-- The weighted Dirichlet-type partial sum `∑_{n<N} a n * log (p n) * (p n)^(-s)`, for a real
coefficient sequence `a`. -/
noncomputable def weightedPartial (a : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ((a n : ℝ) : ℂ) * primeDirichletWeight s n

/-- **The hypothesis this criterion consumes**: a power bound `C * (p N)^theta` on the PLAIN
partial sums of the coefficient sequence `a` (not on `a` itself). -/
def coeffPartialSumBound (a : ℕ → ℝ) (C theta : ℝ) : Prop :=
  ∀ N : ℕ, |∑ n ∈ Finset.range N, a n| ≤ C * ((p N : ℝ) ^ theta)

/-- The cumulative primitive of the weighted coefficient `a n * log (p n)`, from `0`, in `ℂ`.
Exact analogue of `Round26DC`'s `daCumulativeC`, for a generic `a`. -/
noncomputable def weightedCumulative (a : ℕ → ℝ) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.range m, ((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)

/-- The real-valued cumulative primitive, before complex casting. -/
noncomputable def weightedCumulativeReal (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, a n * Real.log (p n : ℝ)

theorem weightedCumulative_eq_ofReal (a : ℕ → ℝ) (m : ℕ) :
    weightedCumulative a m = ((weightedCumulativeReal a m : ℝ) : ℂ) := by
  unfold weightedCumulative weightedCumulativeReal
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun n _ => (Complex.ofReal_mul _ _).symm)

/-! ## TARGET 0 — the inner Abel bound on `weightedCumulative` -/

/-- **The inner Abel/summation-by-parts identity.** `weightedCumulativeReal a m` (the primitive of
`a n * log (p n)`) rewritten via `Finset.sum_range_by_parts` with the roles `f n = log (p n)`
(the "slowly varying" factor) and `g n = a n` (whose cumulative `G n = ∑_{i<n} a i` is exactly the
quantity bounded by `coeffPartialSumBound`). -/
theorem weightedCumulativeReal_eq_by_parts (a : ℕ → ℝ) (m : ℕ) :
    weightedCumulativeReal a m
      = Real.log (p (m - 1) : ℝ) * (∑ n ∈ Finset.range m, a n)
        - ∑ i ∈ Finset.range (m - 1),
            (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
              * (∑ n ∈ Finset.range (i + 1), a n) := by
  have hkey := Finset.sum_range_by_parts (fun n => Real.log (p n : ℝ)) a m
  simp only [smul_eq_mul] at hkey
  unfold weightedCumulativeReal
  rw [show (∑ n ∈ Finset.range m, a n * Real.log (p n : ℝ))
      = ∑ n ∈ Finset.range m, Real.log (p n : ℝ) * a n from
        Finset.sum_congr rfl (fun n _ => mul_comm _ _)]
  exact hkey

private theorem abs_sub_le_abs_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  calc |x - y| = |x + (-y)| := by ring_nf
    _ ≤ |x| + |(-y)| := abs_add_le _ _
    _ = |x| + |y| := by rw [abs_neg]

/-- **The generic Abel bound on the weighted cumulative.** For `C ≥ 0`, `theta ≥ 0`, and a
`coeffPartialSumBound a C theta` hypothesis, `‖weightedCumulative a m‖ ≤
C * (2^theta + 1) * (p (m-1) : ℝ) ^ theta * Real.log (p (m-1) : ℝ)` for every `m ≥ 1`. -/
theorem norm_weightedCumulative_le {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) {m : ℕ} (hm : 1 ≤ m) :
    ‖weightedCumulative a m‖
      ≤ C * ((2 : ℝ) ^ theta + 1) * (p (m - 1) : ℝ) ^ theta * Real.log (p (m - 1) : ℝ) := by
  rw [weightedCumulative_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    weightedCumulativeReal_eq_by_parts]
  set qR : ℝ := (p (m - 1) : ℝ) with hqRdef
  have hqRpos : (0 : ℝ) < qR := by rw [hqRdef]; exact_mod_cast (p_prime (m - 1)).pos
  have hlogqR_nonneg : (0 : ℝ) ≤ Real.log qR := log_p_nonneg (m - 1)
  have hqRtheta_nonneg : (0 : ℝ) ≤ qR ^ theta := (Real.rpow_pos_of_pos hqRpos _).le
  have h2theta_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ theta := (Real.rpow_pos_of_pos (by norm_num) _).le
  -- Term 1: uses Bertrand to relate `p m` to `p (m - 1) = qR`.
  have hpm_le : (p m : ℝ) ≤ 2 * qR := by
    rw [hqRdef]
    have hm1 : m - 1 + 1 = m := by omega
    have hbert := p_succ_le_two_mul (m - 1)
    rw [hm1] at hbert
    exact_mod_cast hbert
  have hpmtheta_le : (p m : ℝ) ^ theta ≤ (2 * qR) ^ theta :=
    Real.rpow_le_rpow (by positivity) hpm_le htheta
  have h2qRtheta_eq : (2 * qR : ℝ) ^ theta = (2 : ℝ) ^ theta * qR ^ theta :=
    Real.mul_rpow (by norm_num) hqRpos.le
  have hAm_le : |∑ n ∈ Finset.range m, a n| ≤ C * ((2 : ℝ) ^ theta * qR ^ theta) := by
    calc |∑ n ∈ Finset.range m, a n| ≤ C * (p m : ℝ) ^ theta := hbound m
      _ ≤ C * (2 * qR) ^ theta := mul_le_mul_of_nonneg_left hpmtheta_le hC
      _ = C * ((2 : ℝ) ^ theta * qR ^ theta) := by rw [h2qRtheta_eq]
  have hterm1 : |Real.log (p (m - 1) : ℝ) * (∑ n ∈ Finset.range m, a n)|
      ≤ C * (2 : ℝ) ^ theta * qR ^ theta * Real.log qR := by
    rw [abs_mul, ← hqRdef, abs_of_nonneg hlogqR_nonneg]
    calc Real.log qR * |∑ n ∈ Finset.range m, a n|
        ≤ Real.log qR * (C * ((2 : ℝ) ^ theta * qR ^ theta)) :=
          mul_le_mul_of_nonneg_left hAm_le hlogqR_nonneg
      _ = C * (2 : ℝ) ^ theta * qR ^ theta * Real.log qR := by ring
  -- Term 2: no index mismatch, indices already match `qR = p (m - 1)`.
  have htelescope : ∀ i ∈ Finset.range (m - 1),
      (0 : ℝ) ≤ Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ) := by
    intro i _
    have := Real.log_le_log (by exact_mod_cast (p_prime i).pos)
      (show (p i : ℝ) ≤ (p (i + 1) : ℝ) by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self i)).le)
    linarith
  have hpow_mono : ∀ i ∈ Finset.range (m - 1), (p (i + 1) : ℝ) ^ theta ≤ qR ^ theta := by
    intro i hi
    have hi' : i + 1 ≤ m - 1 := Finset.mem_range.mp hi
    have hle : (p (i + 1) : ℝ) ≤ qR := by
      rw [hqRdef]; exact_mod_cast (p_strictMono.monotone hi')
    exact Real.rpow_le_rpow (by exact_mod_cast (p_prime (i + 1)).pos.le) hle htheta
  have hcoeff_le : ∀ i ∈ Finset.range (m - 1),
      |(∑ n ∈ Finset.range (i + 1), a n)| ≤ C * qR ^ theta := by
    intro i hi
    calc |∑ n ∈ Finset.range (i + 1), a n| ≤ C * (p (i + 1) : ℝ) ^ theta := hbound (i + 1)
      _ ≤ C * qR ^ theta := mul_le_mul_of_nonneg_left (hpow_mono i hi) hC
  have hterm2 : |∑ i ∈ Finset.range (m - 1),
        (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
          * (∑ n ∈ Finset.range (i + 1), a n)|
      ≤ C * qR ^ theta * Real.log qR := by
    calc |∑ i ∈ Finset.range (m - 1),
          (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
            * (∑ n ∈ Finset.range (i + 1), a n)|
        ≤ ∑ i ∈ Finset.range (m - 1),
            |(Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
              * (∑ n ∈ Finset.range (i + 1), a n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (m - 1),
            (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ)) * (C * qR ^ theta) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_of_nonneg (htelescope i hi)]
          exact mul_le_mul_of_nonneg_left (hcoeff_le i hi) (htelescope i hi)
      _ = (∑ i ∈ Finset.range (m - 1), (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ)))
            * (C * qR ^ theta) := by rw [← Finset.sum_mul]
      _ = (Real.log (p (m - 1) : ℝ) - Real.log (p 0 : ℝ)) * (C * qR ^ theta) := by
          rw [Finset.sum_range_sub (fun i => Real.log (p i : ℝ)) (m - 1)]
      _ ≤ Real.log qR * (C * qR ^ theta) := by
          have hlog0_nonneg : (0 : ℝ) ≤ Real.log (p 0 : ℝ) := log_p_nonneg 0
          have hCq_nonneg : (0 : ℝ) ≤ C * qR ^ theta := mul_nonneg hC hqRtheta_nonneg
          have : Real.log (p (m - 1) : ℝ) = Real.log qR := by rw [hqRdef]
          nlinarith [hlog0_nonneg, hCq_nonneg]
      _ = C * qR ^ theta * Real.log qR := by ring
  calc |Real.log (p (m - 1) : ℝ) * (∑ n ∈ Finset.range m, a n)
        - ∑ i ∈ Finset.range (m - 1),
            (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
              * (∑ n ∈ Finset.range (i + 1), a n)|
      ≤ |Real.log (p (m - 1) : ℝ) * (∑ n ∈ Finset.range m, a n)|
        + |∑ i ∈ Finset.range (m - 1),
            (Real.log (p (i + 1) : ℝ) - Real.log (p i : ℝ))
              * (∑ n ∈ Finset.range (i + 1), a n)| := abs_sub_le_abs_add_abs _ _
    _ ≤ C * (2 : ℝ) ^ theta * qR ^ theta * Real.log qR + C * qR ^ theta * Real.log qR :=
        add_le_add hterm1 hterm2
    _ = C * ((2 : ℝ) ^ theta + 1) * qR ^ theta * Real.log qR := by ring

/-! ## TARGET 1 — the outer Abel identity (block sums) -/

/-- **Abel identity for the weighted channel's block sums**, exact analogue of `Round26DC`'s
`coboundaryChannel_sum_by_parts`, generic in `a`. -/
theorem weightedChannel_sum_by_parts (a : ℕ → ℝ) (M N : ℕ) (hMN : M < N) (s : ℂ) :
    (∑ n ∈ Finset.Ico M N, ((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = (p (N - 1) : ℂ) ^ (-s) * weightedCumulative a N
        - (p M : ℂ) ^ (-s) * weightedCumulative a M
        - ∑ n ∈ Finset.Ico M (N - 1),
            (((p (n + 1) : ℂ) ^ (-s)) - ((p n : ℂ) ^ (-s))) * weightedCumulative a (n + 1) := by
  have hkey := Finset.sum_Ico_by_parts (fun n => (p n : ℂ) ^ (-s))
    (fun n => ((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)) hMN
  simp only [smul_eq_mul] at hkey
  have hlhs_eq : (∑ n ∈ Finset.Ico M N,
        ((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))
      = ∑ n ∈ Finset.Ico M N, (p n : ℂ) ^ (-s) * (((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ)) :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [hlhs_eq, hkey]
  rfl

theorem weightedPartial_eq_sum_Ico (a : ℕ → ℝ) (N : ℕ) (s : ℂ) :
    weightedPartial a N s = ∑ n ∈ Finset.Ico 0 N,
      ((a n : ℝ) : ℂ) * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s) := by
  unfold weightedPartial primeDirichletWeight
  rw [Finset.range_eq_Ico]
  exact Finset.sum_congr rfl (fun n _ => by ring)

/-! ## TARGET 2 — the Cauchy criterion at a fixed `s` -/

set_option maxHeartbeats 4000000 in
/-- **The weighted channel's Dirichlet partial sums form a Cauchy sequence, for every `s` with
`theta < Re s`.** Mechanical re-run of `Round26DE`'s `coboundaryChannel_cauchySeq`, with `σ`
replaced by `σ - theta` throughout, `daCumulativeC` replaced by `weightedCumulative a`, and the
additive constant `K` replaced by the multiplicative constant `C * (2^theta + 1)` folded into `h`
and `g`, using `norm_weightedCumulative_le` in place of `norm_daCumulativeC_le`. -/
theorem weightedPartial_cauchySeq {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) {s : ℂ} (hs : theta < s.re) :
    CauchySeq (fun N : ℕ => weightedPartial a N s) := by
  set σ : ℝ := s.re with hσdef
  set σ' : ℝ := σ - theta with hσ'def
  have hσ' : 0 < σ' := by rw [hσ'def]; linarith
  set Cst : ℝ := C * ((2 : ℝ) ^ theta + 1) with hCstdef
  have hCstnn : (0 : ℝ) ≤ Cst := by
    have h2t : (0 : ℝ) ≤ (2 : ℝ) ^ theta := (Real.rpow_pos_of_pos (by norm_num) _).le
    rw [hCstdef]; positivity
  set h : ℕ → ℝ := fun n => Cst * ((p n : ℝ) ^ (-σ' - 1) * ((p (n + 1) : ℝ) - (p n : ℝ))
      * (Real.log (p n : ℝ) + 0)) with hhdef
  have hh_summable : Summable h := by
    rw [hhdef]; exact (summable_coboundary_combined_majorant hσ' 0).mul_left Cst
  have hh_nonneg : ∀ n, 0 ≤ h n := by
    intro n
    have h1 : (0 : ℝ) ≤ (p n : ℝ) ^ (-σ' - 1) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime n).pos) _).le
    have h2 : (0 : ℝ) ≤ (p (n + 1) : ℝ) - (p n : ℝ) := by
      have : (p n : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast (p_strictMono (Nat.lt_succ_self n)).le
      linarith
    have h3 : (0 : ℝ) ≤ Real.log (p n : ℝ) + 0 := by
      have := log_p_nonneg n; linarith
    rw [hhdef]
    exact mul_nonneg hCstnn (mul_nonneg (mul_nonneg h1 h2) h3)
  set base : ℝ → ℝ := fun t => t ^ (-σ') * (Real.log t + 0) with hbasedef
  have hbase0 : Tendsto base atTop (𝓝 0) := by
    rw [hbasedef]; exact tendsto_coboundaryBoundaryMajorant_zero hσ' 0
  set g : ℝ → ℝ := fun t => Cst * base t with hgdef
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have hmul := hbase0.const_mul Cst
    have heq : (fun t => Cst * base t) = (fun t : ℝ => Cst * base t) := rfl
    rw [hgdef]
    simpa using hmul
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
  set N : ℕ := max (max N0 N1) 1 with hNdef
  refine ⟨N, fun n hn => ?_⟩
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) (le_refl N)
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N1 : N1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hn.lt_or_eq with hlt | heq
  · have hNn : N < n := hlt
    have hn1 : 1 ≤ n := by omega
    rw [dist_eq_norm]
    have hFdiff : weightedPartial a n s - weightedPartial a N s = ∑ j ∈ Finset.Ico N n,
        ((a j : ℝ) : ℂ) * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
      have hsplit := Finset.sum_Ico_consecutive
        (fun j => ((a j : ℝ) : ℂ) * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s))
        (Nat.zero_le N) hNn.le
      rw [weightedPartial_eq_sum_Ico a n s, weightedPartial_eq_sum_Ico a N s, ← hsplit]
      ring
    rw [hFdiff, weightedChannel_sum_by_parts a N n hNn s]
    have hnpos : (0 : ℝ) < (p (n - 1) : ℝ) := by exact_mod_cast (p_prime (n - 1)).pos
    have hNpos : (0 : ℝ) < (p N : ℝ) := by exact_mod_cast (p_prime N).pos
    have hNm1pos : (0 : ℝ) < (p (N - 1) : ℝ) := by exact_mod_cast (p_prime (N - 1)).pos
    -- boundary term at the far index n
    have hboundaryFar : ‖(p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n‖ < ε / 4 := by
      have hnpos_nat : 0 < p (n - 1) := (p_prime (n - 1)).pos
      have heq1 : ‖(p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n‖
          = (p (n - 1) : ℝ) ^ (-σ) * ‖weightedCumulative a n‖ := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos_nat, Complex.neg_re, ← hσdef]
      rw [heq1]
      have hbnd : ‖weightedCumulative a n‖
          ≤ Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ) := by
        rw [hCstdef]; exact norm_weightedCumulative_le hC htheta hbound hn1
      have hle : (p (n - 1) : ℝ) ^ (-σ) * ‖weightedCumulative a n‖
          ≤ (p (n - 1) : ℝ) ^ (-σ) * (Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbnd (Real.rpow_pos_of_pos hnpos (-σ)).le
      have hcombine : (p (n - 1) : ℝ) ^ (-σ) * (p (n - 1) : ℝ) ^ theta
          = (p (n - 1) : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hnpos]
        congr 1
        rw [hσ'def]; ring
      calc (p (n - 1) : ℝ) ^ (-σ) * ‖weightedCumulative a n‖
          ≤ (p (n - 1) : ℝ) ^ (-σ) * (Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ)) :=
            hle
        _ = Cst * ((p (n - 1) : ℝ) ^ (-σ) * (p (n - 1) : ℝ) ^ theta) * Real.log (p (n - 1) : ℝ) := by
            ring
        _ = Cst * (p (n - 1) : ℝ) ^ (-σ') * Real.log (p (n - 1) : ℝ) := by rw [hcombine]
        _ = g (p (n - 1) : ℝ) := by rw [hgdef, hbasedef]; ring
        _ < ε / 4 := hN0 n (le_trans hN_ge_N0 hNn.le)
    -- boundary term at the anchor N
    have hboundaryNear : ‖(p N : ℂ) ^ (-s) * weightedCumulative a N‖ < ε / 4 := by
      have hNpos_nat : 0 < p N := (p_prime N).pos
      have heq1 : ‖(p N : ℂ) ^ (-s) * weightedCumulative a N‖
          = (p N : ℝ) ^ (-σ) * ‖weightedCumulative a N‖ := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos_nat, Complex.neg_re, ← hσdef]
      rw [heq1]
      have hbnd : ‖weightedCumulative a N‖
          ≤ Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ) := by
        rw [hCstdef]; exact norm_weightedCumulative_le hC htheta hbound hN1'
      have hmono : (p N : ℝ) ^ (-σ) ≤ (p (N - 1) : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hNm1pos
          (by exact_mod_cast (p_strictMono.monotone (show N - 1 ≤ N by omega))) (by linarith)
      have hrhs_nonneg : (0 : ℝ) ≤ Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ) := by
        have h1 : (0 : ℝ) ≤ (p (N - 1) : ℝ) ^ theta := (Real.rpow_pos_of_pos hNm1pos _).le
        have h2 : (0 : ℝ) ≤ Real.log (p (N - 1) : ℝ) := log_p_nonneg (N - 1)
        positivity
      have hcombine : (p (N - 1) : ℝ) ^ (-σ) * (p (N - 1) : ℝ) ^ theta
          = (p (N - 1) : ℝ) ^ (-σ') := by
        rw [← Real.rpow_add hNm1pos]
        congr 1
        rw [hσ'def]; ring
      calc (p N : ℝ) ^ (-σ) * ‖weightedCumulative a N‖
          ≤ (p N : ℝ) ^ (-σ) * (Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbnd (Real.rpow_pos_of_pos hNpos (-σ)).le
        _ ≤ (p (N - 1) : ℝ) ^ (-σ) * (Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hmono hrhs_nonneg
        _ = Cst * ((p (N - 1) : ℝ) ^ (-σ) * (p (N - 1) : ℝ) ^ theta) * Real.log (p (N - 1) : ℝ) := by
            ring
        _ = Cst * (p (N - 1) : ℝ) ^ (-σ') * Real.log (p (N - 1) : ℝ) := by rw [hcombine]
        _ = g (p (N - 1) : ℝ) := by rw [hgdef, hbasedef]; ring
        _ < ε / 4 := hN0 N hN_ge_N0
    have hspos : (0 : ℝ) < σ := by rw [hσdef]; exact lt_of_le_of_lt htheta hs
    -- interior Abel sum
    have hinterior_raw : ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), h j := by
      calc ‖∑ j ∈ Finset.Ico N (n - 1),
            (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
          ≤ ∑ j ∈ Finset.Ico N (n - 1),
              ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico N (n - 1), ‖s‖ * h j := by
            apply Finset.sum_le_sum
            intro j hj
            have hpjpos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (p_prime j).pos
            have hpjle : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
              exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
            have hbound1 : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              rw [show (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s))
                  = -(((p j : ℂ)) ^ (-s) - ((p (j + 1) : ℂ)) ^ (-s)) by ring, norm_neg]
              exact norm_cpow_neg_sub_le hpjpos hpjle hspos
            have hbound2 : ‖weightedCumulative a (j + 1)‖
                ≤ Cst * (p j : ℝ) ^ theta * Real.log (p j : ℝ) := by
              have hb := norm_weightedCumulative_le hC htheta hbound
                (m := j + 1) (Nat.le_add_left 1 j)
              simpa using hb
            have hexp : (p j : ℝ) ^ (-σ - 1) * (p j : ℝ) ^ theta = (p j : ℝ) ^ (-σ' - 1) := by
              rw [← Real.rpow_add hpjpos]
              congr 1
              rw [hσ'def]; ring
            have hb_nonneg : (0 : ℝ) ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-σ - 1) := (Real.rpow_pos_of_pos hpjpos _).le
              have h2 : (0 : ℝ) ≤ (p (j + 1) : ℝ) - p j := by linarith
              have := mul_nonneg (mul_nonneg (norm_nonneg s) h1) h2
              linarith
            calc ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
                = ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                  * ‖weightedCumulative a (j + 1)‖ := norm_mul _ _
              _ ≤ (‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j))
                  * (Cst * (p j : ℝ) ^ theta * Real.log (p j : ℝ)) :=
                  mul_le_mul hbound1 hbound2 (norm_nonneg _) hb_nonneg
              _ = ‖s‖ * h j := by simp only [hhdef]; rw [← hexp]; ring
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
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
        ≤ ε / 2 := le_trans hinterior_raw hinterior_le_half
    have h1 := norm_sub_le ((p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n)
      ((p N : ℂ) ^ (-s) * weightedCumulative a N)
    have h2 := norm_sub_le
      ((p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n - (p N : ℂ) ^ (-s) * weightedCumulative a N)
      (∑ j ∈ Finset.Ico N (n - 1),
        (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1))
    linarith [hboundaryFar, hboundaryNear, hinterior]
  · rw [heq, dist_self]; exact hε

/-! ## TARGET 3 — pointwise convergence -/

/-- **The weighted channel's Dirichlet partial sums converge, for every `s` with `theta < Re s`.**
Pointwise convergence in `N` at a fixed `s`, immediate from `CauchySeq` and completeness of `ℂ`. -/
theorem exists_weightedLimit {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) {s : ℂ} (hs : theta < s.re) :
    ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => weightedPartial a N s) Filter.atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (weightedPartial_cauchySeq hC htheta hbound hs)

/-! ## TARGET 4 — the box uniformization -/

/-- The box `{s | sigma0 ≤ Re s ∧ ‖s‖ ≤ M}`, exact analogue of `Round26EQ`'s `coboundaryBox`. -/
def weightedBox (sigma0 M : ℝ) : Set ℂ := {s : ℂ | sigma0 ≤ s.re ∧ ‖s‖ ≤ M}

/-- The open half-plane `{s | theta < Re s}` — the exact half-plane this criterion yields. -/
def weightedDomain (theta : ℝ) : Set ℂ := {s : ℂ | theta < s.re}

theorem isOpen_weightedDomain (theta : ℝ) : IsOpen (weightedDomain theta) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `s`-independent boundary majorant, uniform over `weightedBox sigma0 M`. -/
noncomputable def weightedBoundaryMajorant (C theta sigma0 t : ℝ) : ℝ :=
  C * ((2 : ℝ) ^ theta + 1) * t ^ (-(sigma0 - theta)) * Real.log t

/-- `s`-independent interior majorant term, uniform over `weightedBox sigma0 M`. -/
noncomputable def weightedInteriorMajorant (C theta sigma0 : ℝ) (j : ℕ) : ℝ :=
  C * ((2 : ℝ) ^ theta + 1) * (p j : ℝ) ^ (-(sigma0 - theta) - 1)
    * ((p (j + 1) : ℝ) - (p j : ℝ)) * Real.log (p j : ℝ)

set_option maxHeartbeats 4000000 in
/-- **The block-sum estimate, uniform over `weightedBox sigma0 M`.** Exact analogue of
`Round26EQ`'s `coboundary_block_bound_on_box`. -/
theorem weighted_block_bound_on_box {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta)
    {sigma0 M : ℝ} (hsig : theta < sigma0) {s : ℂ} (hs : s ∈ weightedBox sigma0 M)
    {N n : ℕ} (hN : 1 ≤ N) (hNn : N < n) :
    ‖weightedPartial a n s - weightedPartial a N s‖
      ≤ weightedBoundaryMajorant C theta sigma0 (p (n - 1) : ℝ)
        + weightedBoundaryMajorant C theta sigma0 (p (N - 1) : ℝ)
        + M * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := by
  obtain ⟨hsigma0_le, hsM⟩ := hs
  set σ : ℝ := s.re with hσdef
  set σ' : ℝ := sigma0 - theta with hσ'def
  have hσ' : 0 < σ' := by rw [hσ'def]; linarith
  set Cst : ℝ := C * ((2 : ℝ) ^ theta + 1) with hCstdef
  have h2theta_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ theta := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hCstnn : (0 : ℝ) ≤ Cst := by rw [hCstdef]; nlinarith
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (p (n - 1) : ℝ) := by exact_mod_cast (p_prime (n - 1)).pos
  have hNpos : (0 : ℝ) < (p N : ℝ) := by exact_mod_cast (p_prime N).pos
  have hNm1pos : (0 : ℝ) < (p (N - 1) : ℝ) := by exact_mod_cast (p_prime (N - 1)).pos
  have hFdiff : weightedPartial a n s - weightedPartial a N s = ∑ j ∈ Finset.Ico N n,
      ((a j : ℝ) : ℂ) * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s) := by
    have hsplit := Finset.sum_Ico_consecutive
      (fun j => ((a j : ℝ) : ℂ) * (Real.log (p j : ℝ) : ℂ) * (p j : ℂ) ^ (-s))
      (Nat.zero_le N) hNn.le
    rw [weightedPartial_eq_sum_Ico a n s, weightedPartial_eq_sum_Ico a N s, ← hsplit]
    ring
  rw [hFdiff, weightedChannel_sum_by_parts a N n hNn s]
  -- boundary term at the far index n, uniform bound via `sigma0 ≤ σ`
  have hboundaryFar : ‖(p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n‖
      ≤ weightedBoundaryMajorant C theta sigma0 (p (n - 1) : ℝ) := by
    have hnpos_nat : 0 < p (n - 1) := (p_prime (n - 1)).pos
    have heq1 : ‖(p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n‖
        = (p (n - 1) : ℝ) ^ (-σ) * ‖weightedCumulative a n‖ := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hnpos_nat, Complex.neg_re, ← hσdef]
    rw [heq1]
    have hbnd : ‖weightedCumulative a n‖
        ≤ Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ) := by
      rw [hCstdef]; exact norm_weightedCumulative_le hC htheta hbound hn1
    have hmono_sigma : (p (n - 1) : ℝ) ^ (-σ) ≤ (p (n - 1) : ℝ) ^ (-sigma0) :=
      Real.rpow_le_rpow_of_exponent_le
        (by have := two_le_p (n - 1); exact_mod_cast (by omega : 1 ≤ p (n - 1)))
        (by linarith)
    have hcombine : (p (n - 1) : ℝ) ^ (-sigma0) * (p (n - 1) : ℝ) ^ theta
        = (p (n - 1) : ℝ) ^ (-σ') := by
      rw [← Real.rpow_add hnpos]; congr 1; rw [hσ'def]; ring
    have hrhs_nonneg : (0 : ℝ) ≤ Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ) := by
      have h1 : (0 : ℝ) ≤ (p (n - 1) : ℝ) ^ theta := (Real.rpow_pos_of_pos hnpos _).le
      have h2 : (0 : ℝ) ≤ Real.log (p (n - 1) : ℝ) := log_p_nonneg (n - 1)
      have := mul_nonneg hCstnn h1
      have := mul_nonneg this h2
      linarith
    calc (p (n - 1) : ℝ) ^ (-σ) * ‖weightedCumulative a n‖
        ≤ (p (n - 1) : ℝ) ^ (-σ) * (Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbnd (Real.rpow_pos_of_pos hnpos (-σ)).le
      _ ≤ (p (n - 1) : ℝ) ^ (-sigma0) * (Cst * (p (n - 1) : ℝ) ^ theta * Real.log (p (n - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hmono_sigma hrhs_nonneg
      _ = Cst * ((p (n - 1) : ℝ) ^ (-sigma0) * (p (n - 1) : ℝ) ^ theta) * Real.log (p (n - 1) : ℝ) := by
          ring
      _ = Cst * (p (n - 1) : ℝ) ^ (-σ') * Real.log (p (n - 1) : ℝ) := by rw [hcombine]
      _ = weightedBoundaryMajorant C theta sigma0 (p (n - 1) : ℝ) := by
          unfold weightedBoundaryMajorant; rw [hCstdef, hσ'def]
  -- boundary term at the anchor N, uniform bound via `sigma0 ≤ σ`
  have hboundaryNear : ‖(p N : ℂ) ^ (-s) * weightedCumulative a N‖
      ≤ weightedBoundaryMajorant C theta sigma0 (p (N - 1) : ℝ) := by
    have hNpos_nat : 0 < p N := (p_prime N).pos
    have heq1 : ‖(p N : ℂ) ^ (-s) * weightedCumulative a N‖
        = (p N : ℝ) ^ (-σ) * ‖weightedCumulative a N‖ := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos_nat, Complex.neg_re, ← hσdef]
    rw [heq1]
    have hbnd : ‖weightedCumulative a N‖
        ≤ Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ) := by
      rw [hCstdef]; exact norm_weightedCumulative_le hC htheta hbound hN
    have hmono : (p N : ℝ) ^ (-σ) ≤ (p (N - 1) : ℝ) ^ (-sigma0) := by
      have hstep1 : (p N : ℝ) ^ (-σ) ≤ (p N : ℝ) ^ (-sigma0) :=
        Real.rpow_le_rpow_of_exponent_le
          (by have := two_le_p N; exact_mod_cast (by omega : 1 ≤ p N)) (by linarith)
      have hstep2 : (p N : ℝ) ^ (-sigma0) ≤ (p (N - 1) : ℝ) ^ (-sigma0) :=
        Real.rpow_le_rpow_of_nonpos hNm1pos
          (by exact_mod_cast (p_strictMono.monotone (show N - 1 ≤ N by omega))) (by linarith)
      exact le_trans hstep1 hstep2
    have hcombine : (p (N - 1) : ℝ) ^ (-sigma0) * (p (N - 1) : ℝ) ^ theta
        = (p (N - 1) : ℝ) ^ (-σ') := by
      rw [← Real.rpow_add hNm1pos]; congr 1; rw [hσ'def]; ring
    have hrhs_nonneg : (0 : ℝ) ≤ Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ) := by
      have h1 : (0 : ℝ) ≤ (p (N - 1) : ℝ) ^ theta := (Real.rpow_pos_of_pos hNm1pos _).le
      have h2 : (0 : ℝ) ≤ Real.log (p (N - 1) : ℝ) := log_p_nonneg (N - 1)
      have := mul_nonneg hCstnn h1
      have := mul_nonneg this h2
      linarith
    calc (p N : ℝ) ^ (-σ) * ‖weightedCumulative a N‖
        ≤ (p N : ℝ) ^ (-σ) * (Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbnd (Real.rpow_pos_of_pos hNpos (-σ)).le
      _ ≤ (p (N - 1) : ℝ) ^ (-sigma0) * (Cst * (p (N - 1) : ℝ) ^ theta * Real.log (p (N - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hmono hrhs_nonneg
      _ = Cst * ((p (N - 1) : ℝ) ^ (-sigma0) * (p (N - 1) : ℝ) ^ theta) * Real.log (p (N - 1) : ℝ) := by
          ring
      _ = Cst * (p (N - 1) : ℝ) ^ (-σ') * Real.log (p (N - 1) : ℝ) := by rw [hcombine]
      _ = weightedBoundaryMajorant C theta sigma0 (p (N - 1) : ℝ) := by
          unfold weightedBoundaryMajorant; rw [hCstdef, hσ'def]
  -- interior Abel sum, uniform bound via `‖s‖ ≤ M`
  have hspos : (0 : ℝ) < σ := by linarith
  have hinterior : ‖∑ j ∈ Finset.Ico N (n - 1),
        (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
      ≤ M * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := by
    have hsum_nonneg : (0 : ℝ)
        ≤ ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := by
      apply Finset.sum_nonneg
      intro j _
      have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-σ' - 1) :=
        (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime j).pos) _).le
      have h2 : (0 : ℝ) ≤ (p (j + 1) : ℝ) - p j := by
        have : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
          exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
        linarith
      have h3 : (0 : ℝ) ≤ Real.log (p j : ℝ) := log_p_nonneg j
      unfold weightedInteriorMajorant
      rw [← hσ'def]
      have := mul_nonneg (mul_nonneg (mul_nonneg hCstnn h1) h2) h3
      linarith
    have hraw : ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := by
      calc ‖∑ j ∈ Finset.Ico N (n - 1),
            (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
          ≤ ∑ j ∈ Finset.Ico N (n - 1),
              ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico N (n - 1),
              ‖s‖ * weightedInteriorMajorant C theta sigma0 j := by
            apply Finset.sum_le_sum
            intro j hj
            have hjN : N ≤ j := (Finset.mem_Ico.mp hj).1
            have hpjpos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (p_prime j).pos
            have hpjle : (p j : ℝ) ≤ (p (j + 1) : ℝ) := by
              exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
            have hbound1raw : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := by
              rw [show (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s))
                  = -(((p j : ℂ)) ^ (-s) - ((p (j + 1) : ℂ)) ^ (-s)) by ring, norm_neg]
              exact norm_cpow_neg_sub_le hpjpos hpjle hspos
            have hmono_sigma : (p j : ℝ) ^ (-σ - 1) ≤ (p j : ℝ) ^ (-sigma0 - 1) :=
              Real.rpow_le_rpow_of_exponent_le
                (by have := two_le_p j; exact_mod_cast (by omega : 1 ≤ p j)) (by linarith)
            have hdiff_nonneg : (0 : ℝ) ≤ (p (j + 1) : ℝ) - p j := by linarith
            have hbound1 : ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
              calc ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                  ≤ ‖s‖ * (p j : ℝ) ^ (-σ - 1) * ((p (j + 1) : ℝ) - p j) := hbound1raw
                _ ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
                    apply mul_le_mul_of_nonneg_right _ hdiff_nonneg
                    exact mul_le_mul_of_nonneg_left hmono_sigma (norm_nonneg s)
            have hbound2 : ‖weightedCumulative a (j + 1)‖
                ≤ Cst * (p j : ℝ) ^ theta * Real.log (p j : ℝ) := by
              have hb := norm_weightedCumulative_le hC htheta hbound
                (m := j + 1) (Nat.le_add_left 1 j)
              rw [hCstdef]; simpa using hb
            have hexp : (p j : ℝ) ^ (-sigma0 - 1) * (p j : ℝ) ^ theta
                = (p j : ℝ) ^ (-σ' - 1) := by
              rw [← Real.rpow_add hpjpos]; congr 1; rw [hσ'def]; ring
            have hb_nonneg : (0 : ℝ) ≤ ‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j) := by
              have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-sigma0 - 1) := (Real.rpow_pos_of_pos hpjpos _).le
              have := mul_nonneg (mul_nonneg (norm_nonneg s) h1) hdiff_nonneg
              linarith
            calc ‖(((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
                = ‖((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)‖
                  * ‖weightedCumulative a (j + 1)‖ := norm_mul _ _
              _ ≤ (‖s‖ * (p j : ℝ) ^ (-sigma0 - 1) * ((p (j + 1) : ℝ) - p j))
                  * (Cst * (p j : ℝ) ^ theta * Real.log (p j : ℝ)) :=
                  mul_le_mul hbound1 hbound2 (norm_nonneg _) hb_nonneg
              _ = ‖s‖ * weightedInteriorMajorant C theta sigma0 j := by
                  unfold weightedInteriorMajorant
                  rw [← hσ'def, ← hexp]; ring
        _ = ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := by
            rw [Finset.mul_sum]
    calc ‖∑ j ∈ Finset.Ico N (n - 1),
          (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1)‖
        ≤ ‖s‖ * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j := hraw
      _ ≤ M * ∑ j ∈ Finset.Ico N (n - 1), weightedInteriorMajorant C theta sigma0 j :=
          mul_le_mul_of_nonneg_right hsM hsum_nonneg
  have h1 := norm_sub_le ((p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n)
    ((p N : ℂ) ^ (-s) * weightedCumulative a N)
  have h2 := norm_sub_le
    ((p (n - 1) : ℂ) ^ (-s) * weightedCumulative a n - (p N : ℂ) ^ (-s) * weightedCumulative a N)
    (∑ j ∈ Finset.Ico N (n - 1),
      (((p (j + 1) : ℂ)) ^ (-s) - ((p j : ℂ)) ^ (-s)) * weightedCumulative a (j + 1))
  linarith [hboundaryFar, hboundaryNear, hinterior]

set_option maxHeartbeats 4000000 in
/-- **Single-sided uniform closeness to an anchor.** Exact analogue of `Round26EQ`'s
`coboundaryPartial_dist_anchor_lt`. -/
theorem weightedPartial_dist_anchor_lt
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta)
    {sigma0 M : ℝ} (hsig : theta < sigma0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ k ≥ N, ∀ s ∈ weightedBox sigma0 M,
      dist (weightedPartial a k s) (weightedPartial a N s) < ε := by
  set σ' : ℝ := sigma0 - theta with hσ'def
  have hσ' : 0 < σ' := by rw [hσ'def]; linarith
  set Cst : ℝ := C * ((2 : ℝ) ^ theta + 1) with hCstdef
  have h2theta_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ theta := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hCstnn : (0 : ℝ) ≤ Cst := by rw [hCstdef]; nlinarith
  have hgbase : Tendsto (fun t : ℝ => t ^ (-σ') * (Real.log t + 0)) atTop (𝓝 0) :=
    tendsto_coboundaryBoundaryMajorant_zero hσ' 0
  have hg0 : Tendsto (fun t : ℝ => weightedBoundaryMajorant C theta sigma0 t) atTop (𝓝 0) := by
    have hmul := hgbase.const_mul Cst
    have heq : (fun t : ℝ => Cst * (t ^ (-σ') * (Real.log t + 0)))
        = (fun t : ℝ => weightedBoundaryMajorant C theta sigma0 t) := by
      funext t; unfold weightedBoundaryMajorant; rw [hCstdef, hσ'def]; ring
    rw [heq] at hmul
    simpa using hmul
  have hpred_tendsto : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b + 1, fun n hn => by omega⟩)
  have hp_pred_tendsto : Tendsto (fun n : ℕ => (p (n - 1) : ℝ)) atTop atTop :=
    tendsto_prime_cast_atTop.comp hpred_tendsto
  have hg_p_pred : Tendsto (fun n : ℕ => weightedBoundaryMajorant C theta sigma0 (p (n - 1) : ℝ))
      atTop (𝓝 0) := hg0.comp hp_pred_tendsto
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hg_p_pred.eventually (gt_mem_nhds hε4))
  have hh_summable : Summable (weightedInteriorMajorant C theta sigma0) := by
    have heq : weightedInteriorMajorant C theta sigma0
        = fun j => Cst * ((p j : ℝ) ^ (-σ' - 1) * ((p (j + 1) : ℝ) - (p j : ℝ))
            * (Real.log (p j : ℝ) + 0)) := by
      funext j; unfold weightedInteriorMajorant; rw [hCstdef, hσ'def]; ring
    rw [heq]
    exact (summable_coboundary_combined_majorant hσ' 0).mul_left Cst
  have htail0 : Tendsto (fun N : ℕ => ∑' k : ℕ, weightedInteriorMajorant C theta sigma0 (k + N))
      atTop (𝓝 0) := tendsto_sum_nat_add (weightedInteriorMajorant C theta sigma0)
  have hMtail0 : Tendsto (fun N : ℕ => M * ∑' k : ℕ, weightedInteriorMajorant C theta sigma0 (k + N))
      atTop (𝓝 0) := by simpa using htail0.const_mul M
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (hMtail0.eventually (gt_mem_nhds hε2))
  set N : ℕ := max (max N0 N1) 1 with hNdef
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) (le_refl N)
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N1 : N1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨N, hN1', fun k hk s hs => ?_⟩
  rcases hk.lt_or_eq with hlt | heq
  · rw [dist_eq_norm]
    have hbnd := weighted_block_bound_on_box hC htheta hbound hsig hs hN1' hlt
    have hfar : weightedBoundaryMajorant C theta sigma0 (p (k - 1) : ℝ) < ε / 4 :=
      hN0 k (le_trans hN_ge_N0 hlt.le)
    have hnear : weightedBoundaryMajorant C theta sigma0 (p (N - 1) : ℝ) < ε / 4 :=
      hN0 N hN_ge_N0
    have hinterior_sum_le_tail : ∑ j ∈ Finset.Ico N (k - 1), weightedInteriorMajorant C theta sigma0 j
        ≤ ∑' i : ℕ, weightedInteriorMajorant C theta sigma0 (i + N) := by
      have hnonneg : ∀ j, 0 ≤ weightedInteriorMajorant C theta sigma0 j := by
        intro j
        have h1 : (0 : ℝ) ≤ (p j : ℝ) ^ (-σ' - 1) :=
          (Real.rpow_pos_of_pos (by exact_mod_cast (p_prime j).pos) _).le
        have h2 : (0 : ℝ) ≤ (p (j+1) : ℝ) - p j := by
          have : (p j : ℝ) ≤ (p (j+1) : ℝ) := by
            exact_mod_cast (p_strictMono (Nat.lt_succ_self j)).le
          linarith
        have h3 : (0 : ℝ) ≤ Real.log (p j : ℝ) := log_p_nonneg j
        unfold weightedInteriorMajorant
        rw [← hσ'def]
        have := mul_nonneg (mul_nonneg (mul_nonneg hCstnn h1) h2) h3
        linarith
      rw [Finset.sum_Ico_eq_sum_range]
      have hreindex : ∀ i, weightedInteriorMajorant C theta sigma0 (N + i)
          = weightedInteriorMajorant C theta sigma0 (i + N) := fun i => by rw [add_comm]
      rw [show (∑ i ∈ Finset.range ((k - 1) - N), weightedInteriorMajorant C theta sigma0 (N + i))
          = ∑ i ∈ Finset.range ((k - 1) - N), weightedInteriorMajorant C theta sigma0 (i + N) from
            Finset.sum_congr rfl (fun i _ => hreindex i)]
      exact ((summable_nat_add_iff N).2 hh_summable).sum_le_tsum _ (fun i _ => hnonneg (i + N))
    have hM_interior : M * ∑ j ∈ Finset.Ico N (k - 1), weightedInteriorMajorant C theta sigma0 j
        ≤ M * ∑' i : ℕ, weightedInteriorMajorant C theta sigma0 (i + N) := by
      have hMnn : 0 ≤ M := le_trans (norm_nonneg s) hs.2
      exact mul_le_mul_of_nonneg_left hinterior_sum_le_tail hMnn
    have hinterior_lt : M * ∑ j ∈ Finset.Ico N (k - 1), weightedInteriorMajorant C theta sigma0 j
        < ε / 2 := lt_of_le_of_lt hM_interior (hN1 N hN_ge_N1)
    linarith [hbnd]
  · rw [heq, dist_self]; exact hε

set_option maxHeartbeats 4000000 in
/-- **`weightedPartial` is UNIFORMLY Cauchy over any box `weightedBox sigma0 M`.** -/
theorem weightedPartial_uniformCauchySeqOn_box
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta)
    {sigma0 M : ℝ} (hsig : theta < sigma0) :
    UniformCauchySeqOn (weightedPartial a) Filter.atTop (weightedBox sigma0 M) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, _, hN⟩ := weightedPartial_dist_anchor_lt hC htheta hbound (M := M) hsig
    (by linarith : (0 : ℝ) < ε / 2)
  refine ⟨N, fun m hm n hn s hs => ?_⟩
  have hm' := hN m hm s hs
  have hn' := hN n hn s hs
  calc dist (weightedPartial a m s) (weightedPartial a n s)
      ≤ dist (weightedPartial a m s) (weightedPartial a N s)
        + dist (weightedPartial a N s) (weightedPartial a n s) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm (weightedPartial a N s) (weightedPartial a n s)]
        linarith [hm', hn']
    _ = ε := by ring

/-! ## TARGET 5 — the pointwise limit function -/

/-- **`weightedPartial`'s limit function, on `weightedDomain theta`.** -/
noncomputable def weightedLimit (a : ℕ → ℝ) (C theta : ℝ) (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) (s : ℂ) : ℂ :=
  if h : theta < s.re then Classical.choose (exists_weightedLimit hC htheta hbound h) else 0

theorem weightedLimit_tendsto {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) {s : ℂ} (hs : theta < s.re) :
    Filter.Tendsto (fun N => weightedPartial a N s) Filter.atTop
      (nhds (weightedLimit a C theta hC htheta hbound s)) := by
  unfold weightedLimit
  rw [dif_pos hs]
  exact Classical.choose_spec (exists_weightedLimit hC htheta hbound hs)

/-! ## TARGET 6 — locally uniform convergence, and holomorphy -/

set_option maxHeartbeats 4000000 in
/-- **`weightedPartial` converges to `weightedLimit` LOCALLY UNIFORMLY on
`weightedDomain theta = {s | theta < Re s}`.** This is the mission's TARGET 1. -/
theorem weightedPartial_tendstoLocallyUniformlyOn
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) :
    TendstoLocallyUniformlyOn (weightedPartial a) (weightedLimit a C theta hC htheta hbound)
      Filter.atTop (weightedDomain theta) := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  have hxre : theta < x.re := hx
  set sigma0 : ℝ := (theta + x.re) / 2 with hsigma0def
  have hsig : theta < sigma0 := by rw [hsigma0def]; linarith
  set r : ℝ := (x.re - theta) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  set M : ℝ := ‖x‖ + r with hMdef
  refine ⟨Metric.ball x r ∩ weightedDomain theta, ?_, ?_⟩
  · exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
      self_mem_nhdsWithin
  · have hsub : Metric.ball x r ∩ weightedDomain theta ⊆ weightedBox sigma0 M := by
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
        rw [hrdef] at hyre
        rw [hsigma0def]
        linarith
      · have hnormy : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          calc ‖y‖ = ‖x + (y - x)‖ := by ring_nf
            _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        rw [hMdef]
        linarith
    have huc := weightedPartial_uniformCauchySeqOn_box hC htheta hbound (M := M) hsig
    have htendsto : ∀ y ∈ weightedBox sigma0 M,
        Filter.Tendsto (fun N => weightedPartial a N y) Filter.atTop
          (nhds (weightedLimit a C theta hC htheta hbound y)) := by
      intro y hy
      exact weightedLimit_tendsto hC htheta hbound (lt_of_lt_of_le hsig hy.1)
    have hunif := huc.tendstoUniformlyOn_of_tendsto htendsto
    exact hunif.mono hsub

/-- **Each finite partial sum `weightedPartial a N` is holomorphic on `weightedDomain theta`.** -/
theorem weightedPartial_differentiableOn (a : ℕ → ℝ) (theta : ℝ) (N : ℕ) :
    DifferentiableOn ℂ (weightedPartial a N) (weightedDomain theta) := by
  unfold weightedPartial primeDirichletWeight
  rw [show (fun s => ∑ n ∈ Finset.range N,
        ((a n : ℝ) : ℂ) * ((Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)))
      = ∑ n ∈ Finset.range N, (fun s : ℂ =>
          ((a n : ℝ) : ℂ) * ((Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s))) from by
        funext s; rw [Finset.sum_apply]]
  apply DifferentiableOn.sum
  intro n _
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.const_mul
  have hpn_ne : (p n : ℂ) ≠ 0 := by exact_mod_cast (p_prime n).pos.ne'
  have : DifferentiableOn ℂ (fun s : ℂ => -s) (weightedDomain theta) :=
    (differentiable_id.neg).differentiableOn
  exact this.const_cpow (Or.inl hpn_ne)

/-- **`weightedLimit` is holomorphic on `weightedDomain theta`.** This is the mission's TARGET 2,
immediate from `TendstoLocallyUniformlyOn.differentiableOn` (a locally uniform limit of
holomorphic functions on an open set is holomorphic). -/
theorem weightedLimit_differentiableOn
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) :
    DifferentiableOn ℂ (weightedLimit a C theta hC htheta hbound) (weightedDomain theta) :=
  (weightedPartial_tendstoLocallyUniformlyOn hC htheta hbound).differentiableOn
    (Filter.Eventually.of_forall (weightedPartial_differentiableOn a theta))
    (isOpen_weightedDomain theta)

/-! ## The mission's exact target statements, as corollaries -/

/-- **CRITÈRE, exactly as requested**: a bound `(p N)^theta` on the partial sums of the
coefficients gives locally uniform convergence of `weightedPartial a` on `theta < Re s`. -/
theorem weightedPartial_tendstoLocallyUniformlyOn_of_coeffBound
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) :
    ∃ F : ℂ → ℂ,
      TendstoLocallyUniformlyOn (weightedPartial a) F Filter.atTop
        {s : ℂ | theta < s.re} :=
  ⟨weightedLimit a C theta hC htheta hbound, weightedPartial_tendstoLocallyUniformlyOn hC htheta hbound⟩

/-- **... et donc l'holomorphie de la limite sur ce demi-plan.** -/
theorem weightedLimit_differentiableOn_of_coeffBound
    {a : ℕ → ℝ} {C theta : ℝ} (hC : 0 ≤ C) (htheta : 0 ≤ theta)
    (hbound : coeffPartialSumBound a C theta) :
    ∃ F : ℂ → ℂ,
      (TendstoLocallyUniformlyOn (weightedPartial a) F Filter.atTop {s : ℂ | theta < s.re})
      ∧ DifferentiableOn ℂ F {s : ℂ | theta < s.re} :=
  ⟨weightedLimit a C theta hC htheta hbound,
    weightedPartial_tendstoLocallyUniformlyOn hC htheta hbound,
    weightedLimit_differentiableOn hC htheta hbound⟩

end RhGap

#check RhGap.weightedPartial
#check RhGap.coeffPartialSumBound
#check RhGap.norm_weightedCumulative_le
#check RhGap.weightedChannel_sum_by_parts
#check RhGap.weightedPartial_cauchySeq
#check RhGap.exists_weightedLimit
#check RhGap.weighted_block_bound_on_box
#check RhGap.weightedPartial_uniformCauchySeqOn_box
#check RhGap.weightedLimit
#check RhGap.weightedPartial_tendstoLocallyUniformlyOn
#check RhGap.weightedPartial_differentiableOn
#check RhGap.weightedLimit_differentiableOn
#check RhGap.weightedPartial_tendstoLocallyUniformlyOn_of_coeffBound
#check RhGap.weightedLimit_differentiableOn_of_coeffBound

#print axioms RhGap.weightedPartial_cauchySeq
#print axioms RhGap.exists_weightedLimit
#print axioms RhGap.weighted_block_bound_on_box
#print axioms RhGap.weightedPartial_uniformCauchySeqOn_box
#print axioms RhGap.weightedPartial_tendstoLocallyUniformlyOn
#print axioms RhGap.weightedPartial_differentiableOn
#print axioms RhGap.weightedLimit_differentiableOn
#print axioms RhGap.weightedPartial_tendstoLocallyUniformlyOn_of_coeffBound
#print axioms RhGap.weightedLimit_differentiableOn_of_coeffBound
